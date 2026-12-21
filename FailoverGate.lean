import ReplicationGate

/-! Phase 61: failover gate — promote only a caught-up replica.

Phase 60 proved a replica can lag but never lead or diverge, and
named primary failover/promotion as unmodelled. Phase 61 puts
failover inside the gate, on top of the Phase 60 replication core:

* the state wraps a `ReplicaState` (base / primary / accepted log /
  replica / pending suffix) with a `down` flag for the current
  primary, a `leader` identity bit naming which copy currently
  leads, and a monotonic `epoch` counting promotions;
* proposals are judged by exactly the Phase 29 invariant check via
  Phase 60 while the primary is up, and are total no-ops while it
  is down (`stepFailover_propose_down`) — a crashed primary accepts
  nothing, so no work can land where the replica cannot see it;
* `crashPrimary` only sets `down`; it moves no state and loses no
  log entry, and is idempotent;
* `failover` promotes the replica — leader bit flips, epoch
  increments by exactly one, `down` clears, the two copies swap
  roles — only when the primary is down AND the replica is caught
  up (`pending = []`). A lagging replica can never be promoted
  (`stepFailover_failover_lagging`): promoting it would silently
  drop accepted work still sitting in `pending`, so the event is
  inert until someone syncs. Failover while the primary is up is
  likewise inert (`stepFailover_failover_up`) — no split-brain
  promotion of a second leader beside a live one;
* headline no-loss: a successful failover on a valid state keeps
  the primary state and the whole accepted log exactly
  (`failover_no_loss`), because a caught-up replica is exactly the
  primary (Phase 60 `replica_eq_primary_of_pending_nil`). Work then
  continues on the new leader under the same gate;
* any event stream preserves validity and the invariant on both
  copies, the epoch never decreases, and streams compose over
  concatenation. A propose-only stream on a live primary is exactly
  the Phase 29 gated run, as in Phase 60.

Honest scope: one primary, one replica, crash is a flag and
promotion is one atomic step. This proves the gate's bookkeeping
given that `down` is known truthfully; it does not model failure
detection (a partitioned-but-alive primary believed down is the
classic split-brain risk — the epoch here is the fencing token a
real deployment would check, cf. Phase 56, but no network peer
checks it in this model), forced promotion of a lagging replica
(deliberately impossible here: availability is sacrificed for
no-loss), more than two copies / quorum election (Phase 44 is the
approval-counting analogue), or any bound on how long the system
stays down if nobody syncs and fails over: safety, not liveness.
-/

/-- Failover gate state: the Phase 60 replication core, whether
    the current primary is down, which copy leads, and the
    promotion epoch. -/
structure FailoverState (α P : Type) where
  core : ReplicaState α P
  down : Bool
  leader : Bool
  epoch : Nat
deriving DecidableEq

/-- Events the failover gate understands. -/
inductive FailoverEvent (P : Type) where
  | propose (p : P)
  | syncOne
  | syncAll
  | crashPrimary
  | failover
deriving Repr, DecidableEq

/-- The failover gate, one event. Proposals and syncs delegate to
    the Phase 60 replication gate (proposals only while the
    primary is up); `crashPrimary` marks the primary down;
    `failover` swaps the copies' roles, flips the leader and bumps
    the epoch, but only from a down primary to a caught-up
    replica — otherwise it is inert. -/
def stepFailover {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) : FailoverEvent P -> FailoverState α P
  | .propose p =>
      if st.down then st
      else { st with core := stepReplica sys st.core (.propose p) }
  | .syncOne =>
      { st with core := stepReplica sys st.core .syncOne }
  | .syncAll =>
      { st with core := stepReplica sys st.core .syncAll }
  | .crashPrimary => { st with down := true }
  | .failover =>
      if st.down && st.core.pending.isEmpty then
        { core := ⟨st.core.base, st.core.replica, st.core.log,
            st.core.primary, st.core.pending⟩,
          down := false, leader := !st.leader,
          epoch := st.epoch + 1 }
      else st

/-- Validity is exactly Phase 60 validity of the core; the
    down/leader/epoch bookkeeping carries no extra invariant. -/
def FailoverValid {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) : Prop :=
  ReplicaValid sys st.core

/-- The initial failover state for a base: both copies at the
    base, primary up, leader `false`, epoch 0. -/
def failoverInit {α P : Type} (base : α) : FailoverState α P :=
  ⟨replicaInit base, false, false, 0⟩

/-- A fresh pair on a safe base is valid. -/
theorem failoverInit_valid {α P : Type} (sys : GateSystem α P)
    (base : α) (h : sys.invariant base = true) :
    FailoverValid sys (failoverInit base : FailoverState α P) :=
  replicaInit_valid sys base h

/-- A proposal at a down primary is a total no-op, however safe:
    nothing lands where the replica cannot see it. -/
theorem stepFailover_propose_down {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P) (p : P)
    (h : st.down = true) :
    stepFailover sys st (.propose p) = st := by
  simp [stepFailover, h]

/-- While the primary is up, a proposal is exactly the Phase 60
    replication step on the core; bookkeeping does not move. -/
theorem stepFailover_propose_up {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P) (p : P)
    (h : st.down = false) :
    stepFailover sys st (.propose p)
      = { st with core := stepReplica sys st.core (.propose p) } := by
  simp [stepFailover, h]

/-- Safe work on a live primary lands and is queued for the
    replica in the same step, exactly as in Phase 60. -/
theorem stepFailover_accepts {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (p : P) (hup : st.down = false)
    (hsafe : sys.invariant (sys.step st.core.primary p) = true) :
    (stepFailover sys st (.propose p)).core
      = ⟨st.core.base, sys.step st.core.primary p,
          st.core.log ++ [p], st.core.replica,
          st.core.pending ++ [p]⟩ := by
  rw [stepFailover_propose_up sys st p hup]
  exact stepReplica_accepts sys st.core p hsafe

/-- Unsafe work on a live primary is refused whole. -/
theorem stepFailover_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P) (p : P)
    (hup : st.down = false)
    (hunsafe : sys.invariant (sys.step st.core.primary p) = false) :
    stepFailover sys st (.propose p) = st := by
  rw [stepFailover_propose_up sys st p hup,
    stepReplica_rejects_unsafe sys st.core p hunsafe]

/-- Crashing the primary only sets the flag: core, leader and
    epoch are untouched, so no accepted work is lost by the crash
    itself. -/
theorem stepFailover_crash {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) :
    stepFailover sys st .crashPrimary = { st with down := true } :=
  rfl

/-- Crashing an already-down primary changes nothing. -/
theorem stepFailover_crash_idempotent {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P) :
    stepFailover sys (stepFailover sys st .crashPrimary)
        .crashPrimary
      = stepFailover sys st .crashPrimary :=
  rfl

/-- Failover beside a live primary is inert: no second leader is
    promoted while the current one is up. -/
theorem stepFailover_failover_up {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (h : st.down = false) :
    stepFailover sys st .failover = st := by
  simp [stepFailover, h]

/-- A lagging replica can never be promoted: with entries still
    pending, failover is inert even when the primary is down, so
    accepted work in `pending` cannot be silently dropped by a
    promotion. Sync first, then fail over. -/
theorem stepFailover_failover_lagging {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (p : P) (rest : List P) (h : st.core.pending = p :: rest) :
    stepFailover sys st .failover = st := by
  simp [stepFailover, h]

/-- Successful failover: from a down primary with a caught-up
    replica, the copies swap roles, the leader flips, the epoch
    increments by exactly one, and the gate is up again. -/
theorem stepFailover_failover_success {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (hdown : st.down = true) (hpend : st.core.pending = []) :
    stepFailover sys st .failover
      = { core := ⟨st.core.base, st.core.replica, st.core.log,
            st.core.primary, st.core.pending⟩,
          down := false, leader := !st.leader,
          epoch := st.epoch + 1 } := by
  simp [stepFailover, hdown, hpend]

/-- Headline no-loss: a successful failover on a valid state
    keeps the primary state and the entire accepted log exactly —
    the promoted replica already was the primary. -/
theorem failover_no_loss {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (hvalid : FailoverValid sys st)
    (hdown : st.down = true) (hpend : st.core.pending = []) :
    (stepFailover sys st .failover).core.primary = st.core.primary
      ∧ (stepFailover sys st .failover).core.log = st.core.log
      ∧ (stepFailover sys st .failover).down = false
      ∧ (stepFailover sys st .failover).epoch = st.epoch + 1 := by
  rw [stepFailover_failover_success sys st hdown hpend]
  exact ⟨replica_eq_primary_of_pending_nil sys st.core hvalid hpend,
    rfl, rfl, rfl⟩

/-- One failover-gate event preserves validity, whatever it is:
    proposals/syncs are Phase 60 steps, crash touches only the
    flag, and a successful promotion swaps two copies that
    validity already forces to be equal. -/
theorem stepFailover_valid {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (ev : FailoverEvent P)
    (hvalid : FailoverValid sys st) :
    FailoverValid sys (stepFailover sys st ev) := by
  cases ev with
  | propose p =>
      by_cases hdown : st.down = true
      · rw [stepFailover_propose_down sys st p hdown]; exact hvalid
      · have hup : st.down = false := by
          simpa [Bool.not_eq_true] using hdown
        rw [stepFailover_propose_up sys st p hup]
        exact stepReplica_valid sys st.core (.propose p) hvalid
  | syncOne =>
      show ReplicaValid sys (stepReplica sys st.core .syncOne)
      exact stepReplica_valid sys st.core .syncOne hvalid
  | syncAll =>
      show ReplicaValid sys (stepReplica sys st.core .syncAll)
      exact stepReplica_valid sys st.core .syncAll hvalid
  | crashPrimary => exact hvalid
  | failover =>
      by_cases hcond : (st.down && st.core.pending.isEmpty) = true
      · have hpend : st.core.pending = [] := by
          simp at hcond; exact hcond.2
        have hdown : st.down = true := by
          simp at hcond; exact hcond.1
        rw [stepFailover_failover_success sys st hdown hpend]
        have heq : st.core.replica = st.core.primary :=
          replica_eq_primary_of_pending_nil sys st.core hvalid hpend
        obtain ⟨hbase, htrace, hprimary, applied, hlog, hreplica⟩ :=
          hvalid
        refine ⟨hbase, htrace, ?_, applied, hlog, ?_⟩
        · rw [heq]; exact hprimary
        · rw [← heq]; exact hreplica
      · have : stepFailover sys st .failover = st := by
          simp [stepFailover, hcond]
        rw [this]; exact hvalid

/-- The epoch moves by at most one per event, and only a
    successful failover moves it. -/
theorem stepFailover_epoch {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (ev : FailoverEvent P) :
    (stepFailover sys st ev).epoch = st.epoch
      ∨ (stepFailover sys st ev).epoch = st.epoch + 1 := by
  cases ev with
  | propose p =>
      by_cases hdown : st.down = true
      · rw [stepFailover_propose_down sys st p hdown]; exact Or.inl rfl
      · have hup : st.down = false := by
          simpa [Bool.not_eq_true] using hdown
        rw [stepFailover_propose_up sys st p hup]; exact Or.inl rfl
  | syncOne => exact Or.inl rfl
  | syncAll => exact Or.inl rfl
  | crashPrimary => exact Or.inl rfl
  | failover =>
      by_cases hcond : (st.down && st.core.pending.isEmpty) = true
      · have hpend : st.core.pending = [] := by
          simp at hcond; exact hcond.2
        have hdown : st.down = true := by
          simp at hcond; exact hcond.1
        rw [stepFailover_failover_success sys st hdown hpend]
        exact Or.inr rfl
      · have : stepFailover sys st .failover = st := by
          simp [stepFailover, hcond]
        rw [this]; exact Or.inl rfl

/-- Run a whole failover-gate event list. -/
def runFailover {α P : Type} (sys : GateSystem α P) :
    FailoverState α P -> List (FailoverEvent P) -> FailoverState α P
  | st, [] => st
  | st, ev :: rest => runFailover sys (stepFailover sys st ev) rest

/-- Any event stream preserves validity: crashes and promotions
    in any order cannot make either copy diverge from the
    accepted log. -/
theorem runFailover_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (FailoverEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    FailoverValid sys (runFailover sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
      intro st h
      exact ih _ (stepFailover_valid sys st ev h)

/-- Headline: any event stream keeps the primary safe, whichever
    copy currently leads. -/
theorem runFailover_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (FailoverEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    sys.invariant (runFailover sys st evs).core.primary = true :=
  fun evs st h =>
    replicaValid_primary_invariant sys _
      (runFailover_valid sys evs st h)

/-- Any event stream keeps the replica safe as well. -/
theorem runFailover_replica_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (FailoverEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    sys.invariant (runFailover sys st evs).core.replica = true :=
  fun evs st h =>
    replicaValid_replica_invariant sys _
      (runFailover_valid sys evs st h)

/-- The epoch never decreases over a stream: promotions are
    fenced by a monotonic counter (cf. Phase 56). -/
theorem runFailover_epoch_mono {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (FailoverEvent P)) (st : FailoverState α P),
    st.epoch ≤ (runFailover sys st evs).epoch := by
  intro evs
  induction evs with
  | nil => intro st; exact Nat.le_refl _
  | cons ev rest ih =>
      intro st
      have hstep := stepFailover_epoch sys st ev
      have hrest := ih (stepFailover sys st ev)
      show st.epoch ≤ (runFailover sys (stepFailover sys st ev) rest).epoch
      cases hstep with
      | inl h => omega
      | inr h => omega

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint must carry core, down flag, leader and epoch. -/
theorem runFailover_append {α P : Type} (sys : GateSystem α P) :
    ∀ (evs₁ evs₂ : List (FailoverEvent P)) (st : FailoverState α P),
    runFailover sys st (evs₁ ++ evs₂)
      = runFailover sys (runFailover sys st evs₁) evs₂ := by
  intro evs₁
  induction evs₁ with
  | nil => intro evs₂ st; rfl
  | cons ev rest ih =>
      intro evs₂ st
      show runFailover sys (stepFailover sys st ev) (rest ++ evs₂)
        = runFailover sys (runFailover sys (stepFailover sys st ev) rest)
            evs₂
      exact ih evs₂ (stepFailover sys st ev)

/-- A propose-only stream on a live primary is exactly the
    Phase 60 replication run on the core, and the primary stays
    up throughout. -/
theorem runFailover_proposes_core {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (st : FailoverState α P), st.down = false ->
    (runFailover sys st (ps.map FailoverEvent.propose)).core
        = runReplica sys st.core (ps.map ReplicaEvent.propose)
      ∧ (runFailover sys st (ps.map FailoverEvent.propose)).down
        = false := by
  intro ps
  induction ps with
  | nil => intro st hup; exact ⟨rfl, hup⟩
  | cons p rest ih =>
      intro st hup
      have hstep : runFailover sys st
            ((p :: rest).map FailoverEvent.propose)
          = runFailover sys
              { st with core := stepReplica sys st.core (.propose p) }
              (rest.map FailoverEvent.propose) := by
        simp only [List.map_cons]
        show runFailover sys (stepFailover sys st (.propose p)) _ = _
        rw [stepFailover_propose_up sys st p hup]
      rw [hstep]
      obtain ⟨ih1, ih2⟩ :=
        ih { st with core := stepReplica sys st.core (.propose p) } hup
      refine ⟨?_, ih2⟩
      rw [ih1]
      simp only [List.map_cons]
      rfl

/-- Hence a propose-only stream on a live primary is exactly the
    Phase 29 gated run on the primary, with the log growing by
    exactly the Phase 33 accepted trace — failover bookkeeping
    costs honest work nothing. -/
theorem runFailover_proposes_eq_runGated {α P : Type}
    (sys : GateSystem α P) (ps : List P) (st : FailoverState α P)
    (hup : st.down = false) :
    (runFailover sys st (ps.map FailoverEvent.propose)).core.primary
        = runGated sys st.core.primary ps
      ∧ (runFailover sys st (ps.map FailoverEvent.propose)).core.log
        = st.core.log ++ acceptedTrace sys st.core.primary ps := by
  obtain ⟨hcore, -⟩ := runFailover_proposes_core sys ps st hup
  obtain ⟨h1, h2, -⟩ := runReplica_proposes_eq_runGated sys ps st.core
  rw [hcore]
  exact ⟨h1, h2⟩

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    a restock lands on the primary (15) with the replica lagging;
    the primary crashes; failover is refused while lagging and a
    proposal at the down primary is inert; `syncAll` catches the
    replica up; failover now promotes it (leader flips, epoch 1)
    with no loss; work continues on the new leader (sell 11),
    syncs, crashes and fails back (epoch 2); a final sale empties
    the stock. Checked by `decide`. -/

example :
    runFailover inventorySystem (failoverInit ⟨10, 0⟩)
      [.propose (.restock 5),  -- primary 15, replica 10, lag 1
       .crashPrimary,          -- primary down, nothing lost
       .failover,              -- lagging replica: promotion refused
       .propose (.sell 4),     -- down primary: inert
       .syncAll,               -- replica catches up: 15
       .failover,              -- promote: leader true, epoch 1
       .propose (.sell 11),    -- new leader: primary 4, lag 1
       .syncAll,               -- replica 4
       .crashPrimary,
       .failover,              -- fail back: leader false, epoch 2
       .propose (.sell 4)]     -- primary 0, lag 1
      = ⟨⟨⟨10, 0⟩, ⟨0, 0⟩,
          [InvOp.restock 5, InvOp.sell 11, InvOp.sell 4],
          ⟨4, 0⟩, [InvOp.sell 4]⟩, false, false, 2⟩ := by
  decide

/-- Failover beside a live primary, and a double crash followed
    by promotion of an already caught-up replica, checked by
    `decide`. -/
example :
    runFailover inventorySystem (failoverInit ⟨10, 0⟩)
      [.failover,              -- primary up: inert
       .crashPrimary, .crashPrimary,
       .failover]              -- caught up from the start: promote
      = ⟨⟨⟨10, 0⟩, ⟨10, 0⟩, [], ⟨10, 0⟩, []⟩, false, true, 1⟩ := by
  decide
