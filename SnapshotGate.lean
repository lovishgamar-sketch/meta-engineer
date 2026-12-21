import EpochGate

/-! Phase 63: snapshot gate — verified checkpoint install, no rollback.

Phase 60 catch-up is entry-by-entry (`syncOne`) or all-at-once
(`syncAll`), and Phase 61 refuses to promote a lagging replica.
Real replicas also catch up by installing a snapshot taken at some
position in the accepted log — and the classic failure there is a
stale snapshot arriving late and silently rolling the replica
back, dropping work it had already applied, or a snapshot from an
old leader / from beyond the log being installed as if it were
history. Phase 63 puts snapshot install inside the gate, on top of
the Phase 62 epoch core:

* a snapshot proposal is a position claim: `installSnapshot e n`
  says "install the checkpoint at log position `n`, taken in
  epoch `e`". The gate installs it only when `e` is exactly the
  current epoch, `n` is at or ahead of what the replica has
  already applied (`appliedLength st ≤ n` — no rollback), and `n`
  does not overshoot the accepted log (`n ≤ log.length` — no
  invented history). Any other claim is a total no-op
  (`stepSnapshot_install_stale_epoch`,
  `stepSnapshot_install_rollback`, `stepSnapshot_install_future`);
* on install the replica becomes exactly the replay of the first
  `n` log entries and `pending` becomes exactly the remaining
  suffix (`stepSnapshot_install_success`): the installed state is
  derived from the accepted log by the gate itself, never taken
  from the proposer's say-so, so a snapshot cannot smuggle in a
  state the primary never accepted. Primary, log, down flag,
  leader and epoch do not move;
* installing at the replica's current applied position is the
  identity (`install_at_applied_eq_self`), and installing at the
  full log length is exactly Phase 60 `syncAll`
  (`install_full_eq_syncAll`) — snapshot install generalises
  catch-up, it does not fork it. The applied position after an
  install attempt never decreases, and on success it is exactly
  `n` (`install_appliedLength`);
* headline: a lagging replica that Phase 61 would refuse to
  promote can install a full snapshot, after which crash +
  failover promotes it with the primary state and whole log
  intact (`snapshot_then_failover_no_loss`);
* any event stream preserves validity and the invariant on both
  copies, the epoch never decreases, streams compose over
  concatenation, and a stream with no snapshot events is exactly
  the Phase 62 epoch run (`runSnapshot_embedEpoch`).

Honest scope: the snapshot is modelled as a verified position in
the log, and the gate computes the installed state by replaying
that prefix — this proves the bookkeeping (which positions may be
installed, no rollback, no overshoot, epoch fencing), not that
real snapshot bytes transferred over a network match the position
claimed for them. Byte-level integrity (hashing/signing the
snapshot and checking it against the log) is a deployment
concern, as with the Phase 62 epoch stamp. One primary, one
replica, no liveness bound: if nobody installs or syncs, the
replica stays behind — safety, not liveness.
-/

/-- How many accepted log entries the replica has already
    applied: log length minus the pending suffix. On a valid
    state this is the length of the applied prefix in the
    Phase 60 validity decomposition. -/
def appliedLength {α P : Type} (st : FailoverState α P) : Nat :=
  st.core.log.length - st.core.pending.length

/-- Events the snapshot gate understands: every Phase 62 epoch
    event unchanged, plus a snapshot-install claim carrying the
    epoch it was taken in and the log position it checkpoints. -/
inductive SnapshotEvent (P : Type) where
  | epoch (ev : EpochEvent P)
  | installSnapshot (epoch : Nat) (n : Nat)
deriving Repr, DecidableEq

/-- The snapshot gate, one event. Epoch events delegate to
    Phase 62. A snapshot installs only at the current epoch, at
    or ahead of the replica's applied position, and within the
    accepted log; the installed replica state is the gate's own
    replay of that log prefix and `pending` is the exact
    remaining suffix. Every other claim is inert. -/
def stepSnapshot {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) : SnapshotEvent P -> FailoverState α P
  | .epoch ev => stepEpoch sys st ev
  | .installSnapshot e n =>
      if e = st.epoch ∧ appliedLength st ≤ n
          ∧ n ≤ st.core.log.length then
        { st with core := ⟨st.core.base, st.core.primary,
            st.core.log,
            replay sys st.core.base (st.core.log.take n),
            st.core.log.drop n⟩ }
      else st

/-- A snapshot claim at any non-current epoch — an old leader's
    checkpoint after a promotion, or one from an epoch the gate
    has not reached — is a total no-op. -/
theorem stepSnapshot_install_stale_epoch {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e n : Nat) (h : e ≠ st.epoch) :
    stepSnapshot sys st (.installSnapshot e n) = st := by
  simp [stepSnapshot, h]

/-- A snapshot behind the replica's applied position would roll
    the replica back over work it already applied; it is inert,
    however current its epoch. -/
theorem stepSnapshot_install_rollback {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e n : Nat) (h : n < appliedLength st) :
    stepSnapshot sys st (.installSnapshot e n) = st := by
  simp [stepSnapshot, Nat.not_le_of_gt h]

/-- A snapshot beyond the accepted log claims history the
    primary never accepted; it is inert. -/
theorem stepSnapshot_install_future {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e n : Nat) (h : st.core.log.length < n) :
    stepSnapshot sys st (.installSnapshot e n) = st := by
  simp [stepSnapshot, Nat.not_le_of_gt h]

/-- A current-epoch snapshot at an admissible position installs
    exactly the replay of that log prefix, with the exact
    remaining suffix pending; primary, log and all bookkeeping
    are untouched. -/
theorem stepSnapshot_install_success {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (n : Nat) (hge : appliedLength st ≤ n)
    (hle : n ≤ st.core.log.length) :
    stepSnapshot sys st (.installSnapshot st.epoch n)
      = { st with core := ⟨st.core.base, st.core.primary,
            st.core.log,
            replay sys st.core.base (st.core.log.take n),
            st.core.log.drop n⟩ } := by
  simp [stepSnapshot, hge, hle]

/-- Installing preserves validity: the new applied prefix is
    `log.take n`, the new pending suffix is `log.drop n`, and
    they split the same log. -/
theorem stepSnapshot_install_valid {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e n : Nat) (hvalid : FailoverValid sys st) :
    FailoverValid sys (stepSnapshot sys st (.installSnapshot e n)) := by
  by_cases h : e = st.epoch ∧ appliedLength st ≤ n
      ∧ n ≤ st.core.log.length
  · have hstep : stepSnapshot sys st (.installSnapshot e n)
        = { st with core := ⟨st.core.base, st.core.primary,
            st.core.log,
            replay sys st.core.base (st.core.log.take n),
            st.core.log.drop n⟩ } := by
      simp [stepSnapshot, h]
    rw [hstep]
    obtain ⟨hbase, htrace, hprimary, -⟩ := hvalid
    exact ⟨hbase, htrace, hprimary, st.core.log.take n,
      (List.take_append_drop n st.core.log).symm, rfl⟩
  · have hstep : stepSnapshot sys st (.installSnapshot e n) = st := by
      simp [stepSnapshot, h]
    rw [hstep]; exact hvalid

/-- The applied position never rolls back under a snapshot
    attempt, and on a successful install it is exactly the
    claimed position `n`. -/
theorem install_appliedLength {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (e n : Nat) :
    appliedLength st
        ≤ appliedLength (stepSnapshot sys st (.installSnapshot e n))
      ∧ (e = st.epoch -> appliedLength st ≤ n ->
          n ≤ st.core.log.length ->
          appliedLength (stepSnapshot sys st (.installSnapshot e n))
            = n) := by
  by_cases h : e = st.epoch ∧ appliedLength st ≤ n
      ∧ n ≤ st.core.log.length
  · obtain ⟨he, hge, hle⟩ := h
    subst he
    rw [stepSnapshot_install_success sys st n hge hle]
    constructor
    · show appliedLength st
          ≤ st.core.log.length - (st.core.log.drop n).length
      rw [List.length_drop]
      omega
    · intro _ _ _
      show st.core.log.length - (st.core.log.drop n).length = n
      rw [List.length_drop]
      omega
  · have hstep : stepSnapshot sys st (.installSnapshot e n) = st := by
      simp [stepSnapshot, h]
    rw [hstep]
    exact ⟨Nat.le_refl _, fun he hge hle => absurd ⟨he, hge, hle⟩ h⟩

/-- After a successful install the lag is exactly the uninstalled
    suffix: `log.length - n`. -/
theorem install_lag {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (n : Nat)
    (hge : appliedLength st ≤ n) (hle : n ≤ st.core.log.length) :
    (stepSnapshot sys st (.installSnapshot st.epoch n)).core.pending.length
      = st.core.log.length - n := by
  rw [stepSnapshot_install_success sys st n hge hle]
  exact List.length_drop

/-- Installing at the position the replica has already applied
    is the identity on a valid state: the checkpoint it already
    has changes nothing. -/
theorem install_at_applied_eq_self {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (hvalid : FailoverValid sys st) :
    stepSnapshot sys st (.installSnapshot st.epoch (appliedLength st))
      = st := by
  obtain ⟨core, down, leader, epoch⟩ := st
  obtain ⟨base, primary, log, replica, pending⟩ := core
  obtain ⟨-, -, -, applied, hlog, hreplica⟩ := hvalid
  have hlog' : log = applied ++ pending := hlog
  have hreplica' : replica = replay sys base applied := hreplica
  have hlen : appliedLength
        (⟨⟨base, primary, log, replica, pending⟩, down, leader,
          epoch⟩ : FailoverState α P)
      = applied.length := by
    show log.length - pending.length = applied.length
    rw [hlog']
    simp
  have htake : log.take applied.length = applied := by
    rw [hlog']
    exact List.take_left
  have hdrop : log.drop applied.length = pending := by
    rw [hlog']
    exact List.drop_left
  have hge : appliedLength
        (⟨⟨base, primary, log, replica, pending⟩, down, leader,
          epoch⟩ : FailoverState α P)
      ≤ appliedLength
        (⟨⟨base, primary, log, replica, pending⟩, down, leader,
          epoch⟩ : FailoverState α P) :=
    Nat.le_refl _
  have hle : appliedLength
        (⟨⟨base, primary, log, replica, pending⟩, down, leader,
          epoch⟩ : FailoverState α P)
      ≤ log.length := by
    rw [hlen]
    have hlength := congrArg List.length hlog'
    rw [List.length_append] at hlength
    omega
  rw [stepSnapshot_install_success sys _ _ hge hle, hlen, htake,
    hdrop, ← hreplica']

/-- Installing at the full log length is exactly Phase 60
    `syncAll` (via Phase 62): snapshot catch-up generalises
    log-shipping catch-up, it does not fork it. -/
theorem install_full_eq_syncAll {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (hvalid : FailoverValid sys st) :
    stepSnapshot sys st
        (.installSnapshot st.epoch st.core.log.length)
      = stepSnapshot sys st (.epoch .syncAll) := by
  have hge : appliedLength st ≤ st.core.log.length :=
    Nat.sub_le _ _
  rw [stepSnapshot_install_success sys st _ hge (Nat.le_refl _)]
  obtain ⟨-, -, hprimary, -⟩ := hvalid
  have htake : st.core.log.take st.core.log.length = st.core.log :=
    List.take_of_length_le (Nat.le_refl _)
  have hdrop : st.core.log.drop st.core.log.length = [] :=
    List.drop_of_length_le (Nat.le_refl _)
  rw [htake, hdrop, ← hprimary]
  rfl

/-- One snapshot-gate event preserves validity, whatever it is:
    epoch events are Phase 62 steps, installs split the same log
    at a new position or move nothing. -/
theorem stepSnapshot_valid {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (ev : SnapshotEvent P)
    (hvalid : FailoverValid sys st) :
    FailoverValid sys (stepSnapshot sys st ev) := by
  cases ev with
  | epoch ev => exact stepEpoch_valid sys st ev hvalid
  | installSnapshot e n =>
      exact stepSnapshot_install_valid sys st e n hvalid

/-- The epoch moves by at most one per event, and only a
    successful failover moves it — installing a snapshot never
    advances the installer's epoch. -/
theorem stepSnapshot_epoch {α P : Type} (sys : GateSystem α P)
    (st : FailoverState α P) (ev : SnapshotEvent P) :
    (stepSnapshot sys st ev).epoch = st.epoch
      ∨ (stepSnapshot sys st ev).epoch = st.epoch + 1 := by
  cases ev with
  | epoch ev => exact stepEpoch_epoch sys st ev
  | installSnapshot e n =>
      by_cases h : e = st.epoch ∧ appliedLength st ≤ n
          ∧ n ≤ st.core.log.length
      · have hstep : stepSnapshot sys st (.installSnapshot e n)
            = { st with core := ⟨st.core.base, st.core.primary,
                st.core.log,
                replay sys st.core.base (st.core.log.take n),
                st.core.log.drop n⟩ } := by
          simp [stepSnapshot, h]
        rw [hstep]; exact Or.inl rfl
      · have hstep : stepSnapshot sys st (.installSnapshot e n)
            = st := by
          simp [stepSnapshot, h]
        rw [hstep]; exact Or.inl rfl

/-- Run a whole snapshot-gate event list. -/
def runSnapshot {α P : Type} (sys : GateSystem α P) :
    FailoverState α P -> List (SnapshotEvent P) -> FailoverState α P
  | st, [] => st
  | st, ev :: rest => runSnapshot sys (stepSnapshot sys st ev) rest

/-- Any event stream preserves validity. -/
theorem runSnapshot_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (SnapshotEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    FailoverValid sys (runSnapshot sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
      intro st h
      exact ih _ (stepSnapshot_valid sys st ev h)

/-- Headline: any event stream keeps the primary safe, whatever
    snapshot claims are interleaved with the work. -/
theorem runSnapshot_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (SnapshotEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    sys.invariant (runSnapshot sys st evs).core.primary = true :=
  fun evs st h =>
    replicaValid_primary_invariant sys _
      (runSnapshot_valid sys evs st h)

/-- Any event stream keeps the replica safe as well: an installed
    snapshot is a replay of a safe-trace prefix, never an
    arbitrary state. -/
theorem runSnapshot_replica_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (SnapshotEvent P)) (st : FailoverState α P),
    FailoverValid sys st ->
    sys.invariant (runSnapshot sys st evs).core.replica = true :=
  fun evs st h =>
    replicaValid_replica_invariant sys _
      (runSnapshot_valid sys evs st h)

/-- The epoch never decreases over a stream. -/
theorem runSnapshot_epoch_mono {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (SnapshotEvent P)) (st : FailoverState α P),
    st.epoch ≤ (runSnapshot sys st evs).epoch := by
  intro evs
  induction evs with
  | nil => intro st; exact Nat.le_refl _
  | cons ev rest ih =>
      intro st
      have hstep := stepSnapshot_epoch sys st ev
      have hrest := ih (stepSnapshot sys st ev)
      show st.epoch ≤ (runSnapshot sys (stepSnapshot sys st ev) rest).epoch
      cases hstep with
      | inl h => omega
      | inr h => omega

/-- Streams compose over concatenation (checkpoint shape). -/
theorem runSnapshot_append {α P : Type} (sys : GateSystem α P) :
    ∀ (evs₁ evs₂ : List (SnapshotEvent P)) (st : FailoverState α P),
    runSnapshot sys st (evs₁ ++ evs₂)
      = runSnapshot sys (runSnapshot sys st evs₁) evs₂ := by
  intro evs₁
  induction evs₁ with
  | nil => intro evs₂ st; rfl
  | cons ev rest ih =>
      intro evs₂ st
      show runSnapshot sys (stepSnapshot sys st ev) (rest ++ evs₂)
        = runSnapshot sys (runSnapshot sys (stepSnapshot sys st ev) rest) evs₂
      exact ih evs₂ (stepSnapshot sys st ev)

/-- A stream with no snapshot events is exactly the Phase 62
    epoch run: adding snapshot install changes nothing for work
    that never installs. -/
theorem runSnapshot_embedEpoch {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (EpochEvent P)) (st : FailoverState α P),
    runSnapshot sys st (evs.map SnapshotEvent.epoch)
      = runEpoch sys st evs := by
  intro evs
  induction evs with
  | nil => intro st; rfl
  | cons ev rest ih =>
      intro st
      simp only [List.map_cons]
      show runSnapshot sys (stepSnapshot sys st (.epoch ev))
          (rest.map SnapshotEvent.epoch)
        = runEpoch sys (stepEpoch sys st ev) rest
      exact ih (stepEpoch sys st ev)

/-- Headline: a lagging replica installs a full snapshot, then
    crash + failover promotes it with no loss — primary state and
    whole accepted log intact, epoch bumped by exactly one. This
    is the catch-up path Phase 61's promotion rule was waiting
    for, without replaying the pending suffix entry by entry. -/
theorem snapshot_then_failover_no_loss {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (hvalid : FailoverValid sys st) :
    let st₁ := stepSnapshot sys st
      (.installSnapshot st.epoch st.core.log.length)
    let st₂ := stepSnapshot sys st₁ (.epoch .crashPrimary)
    let st₃ := stepSnapshot sys st₂ (.epoch .failover)
    st₃.core.primary = st.core.primary
      ∧ st₃.core.log = st.core.log
      ∧ st₃.down = false
      ∧ st₃.epoch = st.epoch + 1 := by
  intro st₁ st₂ st₃
  have hge : appliedLength st ≤ st.core.log.length :=
    Nat.sub_le _ _
  have h₁ : st₁ = { st with core := ⟨st.core.base, st.core.primary,
        st.core.log,
        replay sys st.core.base
          (st.core.log.take st.core.log.length),
        st.core.log.drop st.core.log.length⟩ } :=
    stepSnapshot_install_success sys st _ hge (Nat.le_refl _)
  have hvalid₁ : FailoverValid sys st₁ :=
    stepSnapshot_install_valid sys st _ _ hvalid
  have hpend₁ : st₁.core.pending = [] := by
    rw [h₁]
    exact List.drop_of_length_le (Nat.le_refl _)
  have hprim₁ : st₁.core.primary = st.core.primary := by rw [h₁]
  have hlog₁ : st₁.core.log = st.core.log := by rw [h₁]
  have hepoch₁ : st₁.epoch = st.epoch := by rw [h₁]
  have h₂ : st₂ = { st₁ with down := true } := rfl
  have hvalid₂ : FailoverValid sys st₂ := by
    rw [h₂]; exact hvalid₁
  have h₃ : st₃ = stepFailover sys st₂ .failover := rfl
  obtain ⟨hprim, hlog, hdown, hepoch⟩ :=
    failover_no_loss sys st₂ hvalid₂ (by rw [h₂])
      (by rw [h₂]; exact hpend₁)
  rw [h₃]
  refine ⟨?_, ?_, hdown, ?_⟩
  · rw [hprim, h₂]; exact hprim₁
  · rw [hlog, h₂]; exact hlog₁
  · rw [hepoch, h₂]; exact congrArg (· + 1) hepoch₁

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    two epoch-0 proposals land (primary 11, replica still 10,
    lag 2); a snapshot at position 1 installs the restock prefix
    (replica 15, lag 1); a rollback snapshot at position 0, a
    future-epoch snapshot and an overshooting snapshot at
    position 99 are all inert; a full snapshot at position 2
    catches the replica up to 11; crash + failover promotes it
    (epoch 1) and epoch-1 work empties the stock. Checked by
    `decide`. -/

example :
    runSnapshot inventorySystem (failoverInit ⟨10, 0⟩)
      [.epoch (.proposeAt 0 (.restock 5)),  -- primary 15, lag 2 after next
       .epoch (.proposeAt 0 (.sell 4)),     -- primary 11, replica 10
       .installSnapshot 0 1,                -- replica 15, pending [sell 4]
       .installSnapshot 0 0,                -- rollback: inert
       .installSnapshot 1 2,                -- future epoch: inert
       .installSnapshot 0 99,               -- overshoot: inert
       .installSnapshot 0 2,                -- full: replica 11, lag 0
       .epoch .crashPrimary,
       .epoch .failover,                    -- promote: epoch 1, no loss
       .epoch (.proposeAt 1 (.sell 11))]    -- new leader: primary 0
      = ⟨⟨⟨10, 0⟩, ⟨0, 0⟩,
          [InvOp.restock 5, InvOp.sell 4, InvOp.sell 11],
          ⟨11, 0⟩, [InvOp.sell 11]⟩, false, true, 1⟩ := by
  decide

/-- Installing at the already-applied position, and a stale-epoch
    snapshot after a failover, are both inert — checked by
    `decide`. -/
example :
    runSnapshot inventorySystem (failoverInit ⟨10, 0⟩)
      [.epoch (.proposeAt 0 (.restock 5)),  -- primary 15, lag 1
       .installSnapshot 0 0,                -- already applied: identity
       .installSnapshot 0 1,                -- catch up: replica 15
       .epoch .crashPrimary,
       .epoch .failover,                    -- epoch 1
       .installSnapshot 0 1]                -- old leader's snapshot: inert
      = ⟨⟨⟨10, 0⟩, ⟨15, 0⟩, [InvOp.restock 5],
          ⟨15, 0⟩, []⟩, false, true, 1⟩ := by
  decide
