import SnapshotGate

/-! Phase 64: truncation gate — only applied log entries may go.

Phases 60-63 grow the accepted log forever: proposals append,
the replica applies a prefix, snapshots install a prefix, but no
entry is ever removed, so replay cost and storage grow without
bound. Real systems truncate the log once a snapshot covers a
prefix — and the classic failure is truncating past what the
replica has applied, silently destroying accepted work still
sitting in `pending` that the replica (or a future failover)
still needs. Phase 64 puts truncation inside the gate, on top of
the Phase 63 snapshot core:

* a truncation claim is `truncate e n`: "drop the first `n` log
  entries, checkpointed in epoch `e`". The gate honours it only
  when `e` is exactly the current epoch and
  `n ≤ appliedLength st` — every dropped entry is one the
  replica has already applied. A stale-epoch claim
  (`stepTruncate_stale_epoch`) and a claim reaching into the
  pending suffix (`stepTruncate_beyond_applied`) are total
  no-ops, so pending work can never be truncated away;
* on truncation the base advances to the gate's own replay of
  the dropped prefix and the log becomes the exact remaining
  suffix (`stepTruncate_success`): primary, replica, pending,
  down flag, leader and epoch do not move, lag is unchanged
  (`truncate_lag`), and the applied position drops by exactly
  `n` (`truncate_appliedLength`) because those entries are now
  folded into the base. Validity is preserved: the new base is
  a replay of a safe-trace prefix, the remaining log is still a
  safe trace from it, and the replica is still the replay of
  the remaining applied prefix from the new base;
* truncating zero entries is the identity
  (`truncate_zero_eq_self`), and truncating the whole applied
  prefix leaves `log = pending` with the base exactly at the
  replica's state (`truncate_full_applied`) — the log then
  holds only work the replica still owes, nothing it has done;
* headline: install a full snapshot (Phase 63), truncate the
  whole log, then crash + failover still promotes with the
  primary intact, an empty log and the epoch bumped by exactly
  one (`snapshot_truncate_failover_no_loss`) — bounded storage
  costs no accepted work;
* any event stream preserves validity and the invariant on both
  copies, the epoch never decreases, streams compose over
  concatenation, and a stream with no truncation events is
  exactly the Phase 63 snapshot run (`runTruncate_embedSnapshot`).

Honest scope: this proves the truncation bookkeeping — which
prefixes may be dropped, that pending is untouchable, and that
base/log/replica stay consistent after the drop. It does not
model the on-disk deletion itself, a second replica still
needing the dropped prefix (one primary, one replica, as
before), or any policy for when truncation should run: safety,
not liveness.
-/

/-- Replay splits over concatenation at the replay point. -/
theorem replay_append {α P : Type} (sys : GateSystem α P)
    (s : α) (l₁ l₂ : List P) :
    replay sys s (l₁ ++ l₂) = replay sys (replay sys s l₁) l₂ := by
  simp [replay, List.foldl_append]

/-- Events the truncation gate understands: every Phase 63
    snapshot event unchanged, plus a truncation claim carrying
    the epoch it was checkpointed in and how many leading log
    entries to drop. -/
inductive TruncateEvent (P : Type) where
  | snapshot (ev : SnapshotEvent P)
  | truncate (epoch : Nat) (n : Nat)
deriving Repr, DecidableEq

/-- The truncation gate, one event. Snapshot events delegate to
    Phase 63. A truncation drops the first `n` log entries only
    at the current epoch and only up to the replica's applied
    position; the base advances to the gate's own replay of the
    dropped prefix. Every other claim is inert. -/
def stepTruncate {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) : TruncateEvent P -> FailoverState α P
  | .snapshot ev => stepSnapshot sys st ev
  | .truncate e n =>
      if e = st.epoch ∧ n ≤ appliedLength st then
        { st with core := ⟨replay sys st.core.base
              (st.core.log.take n),
            st.core.primary, st.core.log.drop n,
            st.core.replica, st.core.pending⟩ }
      else st

/-- A truncation claim at any non-current epoch — an old
    leader's checkpoint after a promotion, or one from an epoch
    the gate has not reached — is a total no-op. -/
theorem stepTruncate_stale_epoch {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e n : Nat) (h : e ≠ st.epoch) :
    stepTruncate sys st (.truncate e n) = st := by
  simp [stepTruncate, h]

/-- A truncation reaching past the replica's applied position
    would destroy accepted work still pending for the replica;
    it is inert, however current its epoch. Pending entries can
    never be truncated. -/
theorem stepTruncate_beyond_applied {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e n : Nat) (h : appliedLength st < n) :
    stepTruncate sys st (.truncate e n) = st := by
  simp [stepTruncate, Nat.not_le_of_gt h]

/-- A current-epoch truncation within the applied prefix drops
    exactly those entries, advances the base to their replay,
    and touches nothing else. -/
theorem stepTruncate_success {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (n : Nat) (hle : n ≤ appliedLength st) :
    stepTruncate sys st (.truncate st.epoch n)
      = { st with core := ⟨replay sys st.core.base
              (st.core.log.take n),
            st.core.primary, st.core.log.drop n,
            st.core.replica, st.core.pending⟩ } := by
  simp [stepTruncate, hle]

/-- Truncating zero entries is the identity, valid state or
    not: replaying the empty prefix is the base itself. -/
theorem truncate_zero_eq_self {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P) :
    stepTruncate sys st (.truncate st.epoch 0) = st := by
  rw [stepTruncate_success sys st 0 (Nat.zero_le _)]
  simp [replay]

/-- A truncation attempt never moves the primary, the replica,
    the pending suffix or the epoch — honoured or inert, the
    copies and the work still owed are exactly as before. -/
theorem truncate_preserves_copies {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e n : Nat) :
    (stepTruncate sys st (.truncate e n)).core.primary
        = st.core.primary
      ∧ (stepTruncate sys st (.truncate e n)).core.replica
        = st.core.replica
      ∧ (stepTruncate sys st (.truncate e n)).core.pending
        = st.core.pending
      ∧ (stepTruncate sys st (.truncate e n)).epoch
        = st.epoch := by
  by_cases h : e = st.epoch ∧ n ≤ appliedLength st
  · have hstep : stepTruncate sys st (.truncate e n)
        = { st with core := ⟨replay sys st.core.base
              (st.core.log.take n),
            st.core.primary, st.core.log.drop n,
            st.core.replica, st.core.pending⟩ } := by
      simp [stepTruncate, h]
    rw [hstep]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hstep : stepTruncate sys st (.truncate e n) = st := by
      simp [stepTruncate, h]
    rw [hstep]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Lag is unchanged by a successful truncation: the pending
    suffix is not part of what gets dropped. -/
theorem truncate_lag {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (n : Nat)
    (hle : n ≤ appliedLength st) :
    (stepTruncate sys st (.truncate st.epoch n)).core.pending.length
      = st.core.pending.length := by
  rw [stepTruncate_success sys st n hle]

/-- After a successful truncation the log is shorter by exactly
    `n` and the applied position is smaller by exactly `n`:
    those entries now live in the base, not the log. -/
theorem truncate_appliedLength {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (n : Nat) (hle : n ≤ appliedLength st) :
    (stepTruncate sys st (.truncate st.epoch n)).core.log.length
        = st.core.log.length - n
      ∧ appliedLength
          (stepTruncate sys st (.truncate st.epoch n))
        = appliedLength st - n := by
  rw [stepTruncate_success sys st n hle]
  constructor
  · exact List.length_drop
  · show (st.core.log.drop n).length - st.core.pending.length
        = (st.core.log.length - st.core.pending.length) - n
    rw [List.length_drop]
    unfold appliedLength at hle
    omega

/-- Truncating preserves validity: the new base is the replay
    of a safe-trace prefix, the remaining log is a safe trace
    from it reaching the same primary, and the replica is the
    replay of the remaining applied prefix from the new base. -/
theorem stepTruncate_truncate_valid {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e n : Nat) (hvalid : FailoverValid sys st) :
    FailoverValid sys (stepTruncate sys st (.truncate e n)) := by
  by_cases h : e = st.epoch ∧ n ≤ appliedLength st
  · have hle : n ≤ appliedLength st := h.2
    have hstep : stepTruncate sys st (.truncate e n)
        = { st with core := ⟨replay sys st.core.base
              (st.core.log.take n),
            st.core.primary, st.core.log.drop n,
            st.core.replica, st.core.pending⟩ } := by
      simp [stepTruncate, h]
    rw [hstep]
    obtain ⟨hbase, htrace, hprimary, applied, hlog, hreplica⟩ :=
      hvalid
    have happLen : appliedLength st = applied.length := by
      show st.core.log.length - st.core.pending.length
          = applied.length
      rw [hlog]
      simp
    have hnapp : n ≤ applied.length := happLen ▸ hle
    have htake : st.core.log.take n = applied.take n := by
      rw [hlog]
      exact List.take_append_of_le_length hnapp
    have hdrop : st.core.log.drop n
        = applied.drop n ++ st.core.pending := by
      rw [hlog]
      exact List.drop_append_of_le_length hnapp
    have hsplit : traceSafe sys st.core.base
            (st.core.log.take n) = true
        ∧ traceSafe sys
            (replay sys st.core.base (st.core.log.take n))
            (st.core.log.drop n) = true := by
      have htr : traceSafe sys st.core.base
            (st.core.log.take n ++ st.core.log.drop n) = true := by
        rw [List.take_append_drop]
        exact htrace
      rw [traceSafe_append, Bool.and_eq_true] at htr
      exact htr
    refine ⟨replay_safe_of_traceSafe sys _ _ hbase hsplit.1,
      hsplit.2, ?_, applied.drop n, hdrop, ?_⟩
    · show st.core.primary = replay sys
          (replay sys st.core.base (st.core.log.take n))
          (st.core.log.drop n)
      rw [hprimary, ← replay_append, List.take_append_drop]
    · show st.core.replica = replay sys
          (replay sys st.core.base (st.core.log.take n))
          (applied.drop n)
      rw [hreplica, htake, ← replay_append,
        List.take_append_drop]
  · have hstep : stepTruncate sys st (.truncate e n) = st := by
      simp [stepTruncate, h]
    rw [hstep]; exact hvalid

/-- Truncating the whole applied prefix leaves the log holding
    exactly the pending suffix, with the base advanced to
    exactly the replica's state: storage is then proportional
    to work still owed, not work already done. -/
theorem truncate_full_applied {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (hvalid : FailoverValid sys st) :
    let st' := stepTruncate sys st
      (.truncate st.epoch (appliedLength st))
    st'.core.log = st.core.pending
      ∧ st'.core.base = st.core.replica
      ∧ appliedLength st' = 0 := by
  intro st'
  obtain ⟨-, -, -, applied, hlog, hreplica⟩ := hvalid
  have happLen : appliedLength st = applied.length := by
    show st.core.log.length - st.core.pending.length
        = applied.length
    rw [hlog]
    simp
  have hstep : st'
      = { st with core := ⟨replay sys st.core.base
            (st.core.log.take (appliedLength st)),
          st.core.primary,
          st.core.log.drop (appliedLength st),
          st.core.replica, st.core.pending⟩ } :=
    stepTruncate_success sys st _ (Nat.le_refl _)
  have htake : st.core.log.take (appliedLength st) = applied := by
    rw [happLen, hlog]
    exact List.take_left
  have hdrop : st.core.log.drop (appliedLength st)
      = st.core.pending := by
    rw [happLen, hlog]
    exact List.drop_left
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep]; exact hdrop
  · rw [hstep, htake]; exact hreplica.symm
  · have h := (truncate_appliedLength sys st
      (appliedLength st) (Nat.le_refl _)).2
    rw [Nat.sub_self] at h
    exact h

/-- One truncation-gate event preserves validity, whatever it
    is: snapshot events are Phase 63 steps, truncations fold an
    applied prefix into the base or move nothing. -/
theorem stepTruncate_valid {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (ev : TruncateEvent P)
    (hvalid : FailoverValid sys st) :
    FailoverValid sys (stepTruncate sys st ev) := by
  cases ev with
  | snapshot ev => exact stepSnapshot_valid sys st ev hvalid
  | truncate e n =>
      exact stepTruncate_truncate_valid sys st e n hvalid

/-- The epoch moves by at most one per event, and only a
    successful failover moves it — truncating never advances
    the truncator's epoch. -/
theorem stepTruncate_epoch {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (ev : TruncateEvent P) :
    (stepTruncate sys st ev).epoch = st.epoch
      ∨ (stepTruncate sys st ev).epoch = st.epoch + 1 := by
  cases ev with
  | snapshot ev => exact stepSnapshot_epoch sys st ev
  | truncate e n =>
      exact Or.inl (truncate_preserves_copies sys st e n).2.2.2

/-- Run a whole truncation-gate event list. -/
def runTruncate {α P : Type} (sys : GateSystem α P) :
    FailoverState α P -> List (TruncateEvent P) -> FailoverState α P
  | st, [] => st
  | st, ev :: rest => runTruncate sys (stepTruncate sys st ev) rest

/-- Any event stream preserves validity. -/
theorem runTruncate_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (TruncateEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    FailoverValid sys (runTruncate sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
      intro st h
      exact ih _ (stepTruncate_valid sys st ev h)

/-- Headline: any event stream keeps the primary safe, whatever
    truncation claims are interleaved with the work. -/
theorem runTruncate_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (TruncateEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    sys.invariant (runTruncate sys st evs).core.primary = true :=
  fun evs st h =>
    replicaValid_primary_invariant sys _
      (runTruncate_valid sys evs st h)

/-- Any event stream keeps the replica safe as well: truncation
    folds applied history into the base, it never rewrites the
    replica's state. -/
theorem runTruncate_replica_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (TruncateEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    sys.invariant (runTruncate sys st evs).core.replica = true :=
  fun evs st h =>
    replicaValid_replica_invariant sys _
      (runTruncate_valid sys evs st h)

/-- The epoch never decreases over a stream. -/
theorem runTruncate_epoch_mono {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (TruncateEvent P)) (st : FailoverState α P),
    st.epoch ≤ (runTruncate sys st evs).epoch := by
  intro evs
  induction evs with
  | nil => intro st; exact Nat.le_refl _
  | cons ev rest ih =>
      intro st
      have hstep := stepTruncate_epoch sys st ev
      have hrest := ih (stepTruncate sys st ev)
      show st.epoch
          ≤ (runTruncate sys (stepTruncate sys st ev) rest).epoch
      cases hstep with
      | inl h => omega
      | inr h => omega

/-- Streams compose over concatenation (checkpoint shape). -/
theorem runTruncate_append {α P : Type} (sys : GateSystem α P) :
    ∀ (evs₁ evs₂ : List (TruncateEvent P))
      (st : FailoverState α P),
    runTruncate sys st (evs₁ ++ evs₂)
      = runTruncate sys (runTruncate sys st evs₁) evs₂ := by
  intro evs₁
  induction evs₁ with
  | nil => intro evs₂ st; rfl
  | cons ev rest ih =>
      intro evs₂ st
      show runTruncate sys (stepTruncate sys st ev) (rest ++ evs₂)
        = runTruncate sys
            (runTruncate sys (stepTruncate sys st ev) rest) evs₂
      exact ih evs₂ (stepTruncate sys st ev)

/-- A stream with no truncation events is exactly the Phase 63
    snapshot run: adding truncation changes nothing for work
    that never truncates. -/
theorem runTruncate_embedSnapshot {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (SnapshotEvent P)) (st : FailoverState α P),
    runTruncate sys st (evs.map TruncateEvent.snapshot)
      = runSnapshot sys st evs := by
  intro evs
  induction evs with
  | nil => intro st; rfl
  | cons ev rest ih =>
      intro st
      simp only [List.map_cons]
      show runTruncate sys (stepTruncate sys st (.snapshot ev))
          (rest.map TruncateEvent.snapshot)
        = runSnapshot sys (stepSnapshot sys st ev) rest
      exact ih (stepSnapshot sys st ev)

/-- Headline: install a full snapshot, truncate the whole log
    away, then crash + failover still promotes with the primary
    intact, an empty log and pending, and the epoch bumped by
    exactly one. Bounded storage costs no accepted work: the
    history lives in the base, which is the primary itself. -/
theorem snapshot_truncate_failover_no_loss {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (hvalid : FailoverValid sys st) :
    let st₁ := stepTruncate sys st
      (.snapshot (.installSnapshot st.epoch st.core.log.length))
    let st₂ := stepTruncate sys st₁
      (.truncate st₁.epoch (appliedLength st₁))
    let st₃ := stepTruncate sys st₂ (.snapshot (.epoch .crashPrimary))
    let st₄ := stepTruncate sys st₃ (.snapshot (.epoch .failover))
    st₄.core.primary = st.core.primary
      ∧ st₄.core.log = []
      ∧ st₄.core.pending = []
      ∧ st₄.down = false
      ∧ st₄.epoch = st.epoch + 1 := by
  intro st₁ st₂ st₃ st₄
  have hvalid₁ : FailoverValid sys st₁ :=
    stepTruncate_valid sys st _ hvalid
  have hvalid₂ : FailoverValid sys st₂ :=
    stepTruncate_valid sys st₁ _ hvalid₁
  have hpend₁ : st₁.core.pending = [] := by
    show (stepSnapshot sys st
      (.installSnapshot st.epoch st.core.log.length)).core.pending
        = []
    rw [stepSnapshot_install_success sys st _
      (Nat.sub_le _ _) (Nat.le_refl _)]
    exact List.drop_of_length_le (Nat.le_refl _)
  have hprim₁ : st₁.core.primary = st.core.primary := by
    show (stepSnapshot sys st
      (.installSnapshot st.epoch st.core.log.length)).core.primary
        = st.core.primary
    rw [stepSnapshot_install_success sys st _
      (Nat.sub_le _ _) (Nat.le_refl _)]
  have hepoch₁ : st₁.epoch = st.epoch := by
    show (stepSnapshot sys st
      (.installSnapshot st.epoch st.core.log.length)).epoch
        = st.epoch
    rw [stepSnapshot_install_success sys st _
      (Nat.sub_le _ _) (Nat.le_refl _)]
  obtain ⟨hlog₂, -, -⟩ := truncate_full_applied sys st₁ hvalid₁
  have hprim₂ : st₂.core.primary = st.core.primary :=
    (truncate_preserves_copies sys st₁ _ _).1.trans hprim₁
  have hpend₂ : st₂.core.pending = [] :=
    (truncate_preserves_copies sys st₁ _ _).2.2.1.trans hpend₁
  have hepoch₂ : st₂.epoch = st.epoch :=
    (truncate_preserves_copies sys st₁ _ _).2.2.2.trans hepoch₁
  have h₃ : st₃ = { st₂ with down := true } := rfl
  have hvalid₃ : FailoverValid sys st₃ := by
    rw [h₃]; exact hvalid₂
  have h₄ : st₄ = stepFailover sys st₃ .failover := rfl
  obtain ⟨hprim, hlog, hdown, hepoch⟩ :=
    failover_no_loss sys st₃ hvalid₃ (by rw [h₃])
      (by rw [h₃]; exact hpend₂)
  refine ⟨?_, ?_, ?_, hdown, ?_⟩
  · rw [h₄, hprim, h₃]; exact hprim₂
  · rw [h₄, hlog, h₃, hlog₂]; exact hpend₁
  · have hpend₄ : st₄.core.pending = st₃.core.pending := by
      rw [h₄, stepFailover_failover_success sys st₃
        (by rw [h₃]) (by rw [h₃]; exact hpend₂)]
    rw [hpend₄, h₃]; exact hpend₂
  · rw [h₄, hepoch, h₃]
    exact congrArg (· + 1) hepoch₂

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    two epoch-0 proposals land (primary 11, replica 10, lag 2);
    truncating 1 entry is refused — the replica has applied
    nothing, so the whole log is still pending; a snapshot at
    position 1 applies the restock (replica 15), then truncating
    1 folds it into the base (base 15, log [sell 4], lag still
    1); truncating past the applied position and a future-epoch
    truncation are inert; syncAll applies the sale, truncating
    the rest empties the log with base = primary = 11; crash +
    failover promotes (epoch 1) and epoch-1 work empties the
    stock. Checked by `decide`. -/

example :
    runTruncate inventorySystem (failoverInit ⟨10, 0⟩)
      [.snapshot (.epoch (.proposeAt 0 (.restock 5))), -- primary 15
       .snapshot (.epoch (.proposeAt 0 (.sell 4))),    -- primary 11, lag 2
       .truncate 0 1,                -- nothing applied: inert
       .snapshot (.installSnapshot 0 1), -- replica 15, applied 1
       .truncate 0 1,                -- base 15, log [sell 4]
       .truncate 0 1,                -- beyond applied (0): inert
       .truncate 1 0,                -- future epoch: inert
       .snapshot (.epoch .syncAll),  -- replica 11, applied 1
       .truncate 0 1,                -- base 11, log []
       .snapshot (.epoch .crashPrimary),
       .snapshot (.epoch .failover), -- promote: epoch 1, no loss
       .snapshot (.epoch (.proposeAt 1 (.sell 11)))] -- primary 0
      = ⟨⟨⟨11, 0⟩, ⟨0, 0⟩, [InvOp.sell 11],
          ⟨11, 0⟩, [InvOp.sell 11]⟩, false, true, 1⟩ := by
  decide

/-- Truncating zero entries is the identity and a stale-epoch
    truncation after a failover is inert — checked by
    `decide`. -/
example :
    runTruncate inventorySystem (failoverInit ⟨10, 0⟩)
      [.snapshot (.epoch (.proposeAt 0 (.restock 5))), -- primary 15, lag 1
       .snapshot (.epoch .syncAll),  -- replica 15, applied 1
       .truncate 0 0,                -- identity
       .snapshot (.epoch .crashPrimary),
       .snapshot (.epoch .failover), -- epoch 1
       .truncate 0 1]                -- old leader's truncation: inert
      = ⟨⟨⟨10, 0⟩, ⟨15, 0⟩, [InvOp.restock 5],
          ⟨15, 0⟩, []⟩, false, true, 1⟩ := by
  decide
