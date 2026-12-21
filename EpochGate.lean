import FailoverGate

/-! Phase 62: epoch gate — stale leaders are fenced out forever.

Phase 61 introduced a monotonic promotion `epoch` and named the
gap honestly: the epoch was bookkeeping, but no proposal ever
presented it, so a partitioned-but-alive old leader that still
believed itself primary had nothing checking its writes. Phase 62
closes that gap inside the gate, on top of the Phase 61 failover
core:

* every proposal now carries the epoch its proposer believes is
  current (`proposeAt e p`), and the gate judges it only when
  `e = st.epoch` exactly. A stale proposal (`e < st.epoch`, an
  old leader writing after a promotion) and a future proposal
  (`e > st.epoch`, a proposer ahead of any promotion the gate has
  performed) are both total no-ops (`stepEpoch_proposeAt_stale`,
  `stepEpoch_proposeAt_future`) — the invariant is never even
  consulted for them;
* a current-epoch proposal is exactly the Phase 61 step
  (`stepEpoch_proposeAt_current`): safe work on a live primary
  lands and queues for the replica, unsafe work is refused whole,
  and a down primary accepts nothing even at the current epoch;
* sync, crash and failover delegate to Phase 61 unchanged, so
  promotion still requires a down primary and a caught-up replica,
  and still increments the epoch by exactly one;
* headline fencing: once a proposer's epoch is behind the gate's,
  it is behind forever — for any subsequent event stream,
  `proposeAt e p` at the resulting state is still inert
  (`stale_epoch_inert_forever`), because the epoch never decreases
  (Phase 61 monotonicity, lifted). In particular, immediately
  after a successful failover, proposals stamped with the
  pre-failover epoch — the old leader's epoch — are inert
  (`old_leader_fenced_after_failover`);
* any event stream preserves validity and the invariant on both
  copies, the epoch never decreases, streams compose over
  concatenation, and a stream of current-epoch proposals is
  exactly the Phase 61 propose stream, hence exactly the Phase 29
  gated run with the log growing by the Phase 33 accepted trace:
  fencing costs the legitimate leader nothing.

Honest scope: the epoch stamp is taken at face value — this proves
the gate rejects writes stamped with a non-current epoch, not that
a real network peer stamps honestly, that stamps are authenticated
(a forged current-epoch stamp is indistinguishable here; signing
is a deployment concern, cf. Phase 44/45 approval analogues), or
that failure detection ever declares the old primary down
(Phase 61's scope note stands). One primary, one replica, no
quorum election, and no liveness bound: if nobody proposes at the
current epoch, nothing lands — safety, not liveness.
-/

/-- Events the epoch gate understands: proposals stamped with the
    proposer's believed-current epoch, plus the Phase 61
    sync/crash/failover events unchanged. -/
inductive EpochEvent (P : Type) where
  | proposeAt (epoch : Nat) (p : P)
  | syncOne
  | syncAll
  | crashPrimary
  | failover
deriving Repr, DecidableEq

/-- The epoch gate, one event. A proposal is judged by the
    Phase 61 failover gate only when its stamp equals the gate's
    current epoch exactly; any other stamp is inert. All other
    events delegate to Phase 61. -/
def stepEpoch {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) : EpochEvent P -> FailoverState α P
  | .proposeAt e p =>
      if e = st.epoch then stepFailover sys st (.propose p) else st
  | .syncOne => stepFailover sys st .syncOne
  | .syncAll => stepFailover sys st .syncAll
  | .crashPrimary => stepFailover sys st .crashPrimary
  | .failover => stepFailover sys st .failover

/-- A proposal stamped with the current epoch is exactly the
    Phase 61 proposal step. -/
theorem stepEpoch_proposeAt_current {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P) (p : P) :
    stepEpoch sys st (.proposeAt st.epoch p)
      = stepFailover sys st (.propose p) := by
  simp [stepEpoch]

/-- A proposal stamped with any non-current epoch is a total
    no-op, however safe the proposal itself would be. -/
theorem stepEpoch_proposeAt_stale {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e : Nat) (p : P) (h : e ≠ st.epoch) :
    stepEpoch sys st (.proposeAt e p) = st := by
  simp [stepEpoch, h]

/-- A stale stamp — an old leader writing after a promotion — is
    inert. -/
theorem stepEpoch_proposeAt_of_lt {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e : Nat) (p : P) (h : e < st.epoch) :
    stepEpoch sys st (.proposeAt e p) = st :=
  stepEpoch_proposeAt_stale sys st e p (Nat.ne_of_lt h)

/-- A future stamp — a proposer ahead of any promotion the gate
    has performed — is likewise inert: the gate never accepts
    work from an epoch it has not reached. -/
theorem stepEpoch_proposeAt_future {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e : Nat) (p : P) (h : st.epoch < e) :
    stepEpoch sys st (.proposeAt e p) = st :=
  stepEpoch_proposeAt_stale sys st e p (Nat.ne_of_gt h)

/-- Safe current-epoch work on a live primary lands and is queued
    for the replica in the same step, exactly as in Phases 60/61. -/
theorem stepEpoch_accepts {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (p : P) (hup : st.down = false)
    (hsafe : sys.invariant (sys.step st.core.primary p) = true) :
    (stepEpoch sys st (.proposeAt st.epoch p)).core
      = ⟨st.core.base, sys.step st.core.primary p,
          st.core.log ++ [p], st.core.replica,
          st.core.pending ++ [p]⟩ := by
  rw [stepEpoch_proposeAt_current]
  exact stepFailover_accepts sys st p hup hsafe

/-- Unsafe current-epoch work on a live primary is refused whole:
    fencing is an additional check, never a bypass of the
    invariant. -/
theorem stepEpoch_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P) (p : P)
    (hup : st.down = false)
    (hunsafe : sys.invariant (sys.step st.core.primary p) = false) :
    stepEpoch sys st (.proposeAt st.epoch p) = st := by
  rw [stepEpoch_proposeAt_current]
  exact stepFailover_rejects_unsafe sys st p hup hunsafe

/-- Even a current-epoch proposal at a down primary is inert:
    the legitimate leader must still be up to write. -/
theorem stepEpoch_proposeAt_down {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P) (p : P)
    (h : st.down = true) :
    stepEpoch sys st (.proposeAt st.epoch p) = st := by
  rw [stepEpoch_proposeAt_current]
  exact stepFailover_propose_down sys st p h

/-- One epoch-gate event preserves validity, whatever it is:
    current-epoch proposals and delegated events are Phase 61
    steps, and non-current proposals move nothing. -/
theorem stepEpoch_valid {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (ev : EpochEvent P)
    (hvalid : FailoverValid sys st) :
    FailoverValid sys (stepEpoch sys st ev) := by
  cases ev with
  | proposeAt e p =>
      by_cases h : e = st.epoch
      · subst h
        rw [stepEpoch_proposeAt_current]
        exact stepFailover_valid sys st (.propose p) hvalid
      · rw [stepEpoch_proposeAt_stale sys st e p h]; exact hvalid
  | syncOne => exact stepFailover_valid sys st .syncOne hvalid
  | syncAll => exact stepFailover_valid sys st .syncAll hvalid
  | crashPrimary =>
      exact stepFailover_valid sys st .crashPrimary hvalid
  | failover => exact stepFailover_valid sys st .failover hvalid

/-- The epoch moves by at most one per event, and only a
    successful failover moves it — proposals never advance their
    own epoch. -/
theorem stepEpoch_epoch {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (ev : EpochEvent P) :
    (stepEpoch sys st ev).epoch = st.epoch
      ∨ (stepEpoch sys st ev).epoch = st.epoch + 1 := by
  cases ev with
  | proposeAt e p =>
      by_cases h : e = st.epoch
      · subst h
        rw [stepEpoch_proposeAt_current]
        exact stepFailover_epoch sys st (.propose p)
      · rw [stepEpoch_proposeAt_stale sys st e p h]
        exact Or.inl rfl
  | syncOne => exact stepFailover_epoch sys st .syncOne
  | syncAll => exact stepFailover_epoch sys st .syncAll
  | crashPrimary => exact stepFailover_epoch sys st .crashPrimary
  | failover => exact stepFailover_epoch sys st .failover

/-- Run a whole epoch-gate event list. -/
def runEpoch {α P : Type} (sys : GateSystem α P) :
    FailoverState α P -> List (EpochEvent P) -> FailoverState α P
  | st, [] => st
  | st, ev :: rest => runEpoch sys (stepEpoch sys st ev) rest

/-- Any event stream preserves validity. -/
theorem runEpoch_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (EpochEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    FailoverValid sys (runEpoch sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
      intro st h
      exact ih _ (stepEpoch_valid sys st ev h)

/-- Headline: any event stream keeps the primary safe, whichever
    copy currently leads and whatever stamps proposers present. -/
theorem runEpoch_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (EpochEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    sys.invariant (runEpoch sys st evs).core.primary = true :=
  fun evs st h =>
    replicaValid_primary_invariant sys _
      (runEpoch_valid sys evs st h)

/-- Any event stream keeps the replica safe as well. -/
theorem runEpoch_replica_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (EpochEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    sys.invariant (runEpoch sys st evs).core.replica = true :=
  fun evs st h =>
    replicaValid_replica_invariant sys _
      (runEpoch_valid sys evs st h)

/-- The epoch never decreases over a stream. -/
theorem runEpoch_epoch_mono {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (EpochEvent P)) (st : FailoverState α P),
    st.epoch ≤ (runEpoch sys st evs).epoch := by
  intro evs
  induction evs with
  | nil => intro st; exact Nat.le_refl _
  | cons ev rest ih =>
      intro st
      have hstep := stepEpoch_epoch sys st ev
      have hrest := ih (stepEpoch sys st ev)
      show st.epoch ≤ (runEpoch sys (stepEpoch sys st ev) rest).epoch
      cases hstep with
      | inl h => omega
      | inr h => omega

/-- Headline fencing: once a stamp is behind the gate's epoch, it
    is behind forever. After any further event stream — crashes,
    syncs, further promotions, anything — a proposal stamped with
    the old epoch is still a total no-op at the resulting state.
    A fenced-out leader can never write again, no matter what
    happens next. -/
theorem stale_epoch_inert_forever {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e : Nat) (p : P) (h : e < st.epoch)
    (evs : List (EpochEvent P)) :
    stepEpoch sys (runEpoch sys st evs) (.proposeAt e p)
      = runEpoch sys st evs :=
  stepEpoch_proposeAt_of_lt sys _ e p
    (Nat.lt_of_lt_of_le h (runEpoch_epoch_mono sys evs st))

/-- The concrete split-brain defence: immediately after a
    successful failover, proposals stamped with the pre-failover
    epoch — the old leader's epoch, which a partitioned old
    primary would still be stamping — are inert. Combined with
    `stale_epoch_inert_forever`, they stay inert for good. -/
theorem old_leader_fenced_after_failover {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P) (p : P)
    (hdown : st.down = true) (hpend : st.core.pending = []) :
    stepEpoch sys (stepEpoch sys st .failover)
        (.proposeAt st.epoch p)
      = stepEpoch sys st .failover := by
  have hfail : stepEpoch sys st .failover
      = stepFailover sys st .failover := rfl
  rw [hfail, stepFailover_failover_success sys st hdown hpend]
  exact stepEpoch_proposeAt_of_lt sys _ st.epoch p (Nat.lt_succ_self _)

/-- Streams compose over concatenation (checkpoint shape). -/
theorem runEpoch_append {α P : Type} (sys : GateSystem α P) :
    ∀ (evs₁ evs₂ : List (EpochEvent P)) (st : FailoverState α P),
    runEpoch sys st (evs₁ ++ evs₂)
      = runEpoch sys (runEpoch sys st evs₁) evs₂ := by
  intro evs₁
  induction evs₁ with
  | nil => intro evs₂ st; rfl
  | cons ev rest ih =>
      intro evs₂ st
      show runEpoch sys (stepEpoch sys st ev) (rest ++ evs₂)
        = runEpoch sys (runEpoch sys (stepEpoch sys st ev) rest) evs₂
      exact ih evs₂ (stepEpoch sys st ev)

/-- A stream of proposals all stamped with the starting epoch is
    exactly the Phase 61 propose stream: proposals never move the
    epoch, so the legitimate leader's stamp stays current for the
    whole stream. -/
theorem runEpoch_current_proposes {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (st : FailoverState α P),
    runEpoch sys st (ps.map (EpochEvent.proposeAt st.epoch))
      = runFailover sys st (ps.map FailoverEvent.propose) := by
  intro ps
  induction ps with
  | nil => intro st; rfl
  | cons p rest ih =>
      intro st
      have hstep : runEpoch sys st
            ((p :: rest).map (EpochEvent.proposeAt st.epoch))
          = runEpoch sys (stepFailover sys st (.propose p))
              (rest.map
                (EpochEvent.proposeAt
                  (stepFailover sys st (.propose p)).epoch)) := by
        have hepoch : (stepFailover sys st (.propose p)).epoch
            = st.epoch := by
          cases hdown : st.down with
          | true =>
              rw [stepFailover_propose_down sys st p hdown]
          | false =>
              rw [stepFailover_propose_up sys st p hdown]
        simp only [List.map_cons]
        show runEpoch sys
            (stepEpoch sys st (.proposeAt st.epoch p)) _ = _
        rw [stepEpoch_proposeAt_current, hepoch]
      rw [hstep, ih]
      simp only [List.map_cons]
      rfl

/-- Hence a current-epoch proposal stream on a live primary is
    exactly the Phase 29 gated run on the primary, with the log
    growing by exactly the Phase 33 accepted trace — fencing
    costs the legitimate leader nothing. -/
theorem runEpoch_current_proposes_eq_runGated {α P : Type}
    (sys : GateSystem α P) (ps : List P) (st : FailoverState α P)
    (hup : st.down = false) :
    (runEpoch sys st (ps.map (EpochEvent.proposeAt st.epoch))).core.primary
        = runGated sys st.core.primary ps
      ∧ (runEpoch sys st (ps.map (EpochEvent.proposeAt st.epoch))).core.log
        = st.core.log ++ acceptedTrace sys st.core.primary ps := by
  rw [runEpoch_current_proposes]
  exact runFailover_proposes_eq_runGated sys ps st hup

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    the epoch-0 leader restocks; a future-epoch (1) proposal is
    inert before any promotion; the primary crashes, syncs and
    fails over to epoch 1; the old leader's epoch-0 sale is fenced
    out while the new leader's epoch-1 sale lands; after a second
    failover to epoch 2, epoch-1 stamps are fenced too and only
    epoch-2 work lands, emptying the stock. Checked by `decide`. -/

example :
    runEpoch inventorySystem (failoverInit ⟨10, 0⟩)
      [.proposeAt 0 (.restock 5),  -- epoch 0 leader: primary 15, lag 1
       .proposeAt 1 (.sell 4),     -- future stamp: inert
       .crashPrimary,
       .syncAll,                   -- replica catches up: 15
       .failover,                  -- promote: leader true, epoch 1
       .proposeAt 0 (.sell 11),    -- old leader fenced: inert
       .proposeAt 1 (.sell 11),    -- new leader: primary 4, lag 1
       .syncAll,                   -- replica 4
       .crashPrimary,
       .failover,                  -- fail back: leader false, epoch 2
       .proposeAt 1 (.sell 4),     -- epoch 1 now stale: inert
       .proposeAt 2 (.sell 4)]     -- epoch 2 leader: primary 0, lag 1
      = ⟨⟨⟨10, 0⟩, ⟨0, 0⟩,
          [InvOp.restock 5, InvOp.sell 11, InvOp.sell 4],
          ⟨4, 0⟩, [InvOp.sell 4]⟩, false, false, 2⟩ := by
  decide

/-- A current-epoch proposal at a down primary, and a stale stamp
    that stays inert across a crash/sync/failover stream, checked
    by `decide`. -/
example :
    runEpoch inventorySystem (failoverInit ⟨10, 0⟩)
      [.crashPrimary,
       .proposeAt 0 (.restock 5),  -- current epoch but down: inert
       .failover,                  -- caught up: promote, epoch 1
       .proposeAt 0 (.restock 5)]  -- now stale: still inert
      = ⟨⟨⟨10, 0⟩, ⟨10, 0⟩, [], ⟨10, 0⟩, []⟩, false, true, 1⟩ := by
  decide
