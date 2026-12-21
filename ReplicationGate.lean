import CompactionGate

/-! Phase 60: replication gate — a replica that can lag, never lead.

Phases 58/59 made accepted work durable on one gate. The next
failure mode is the machine itself: a second copy (replica) must
follow the primary's accepted log, but it applies entries later
than the primary accepted them. Phase 60 puts that log-shipping
inside the gate:

* the state carries a `base`, the `primary` state, the accepted
  `log` (exactly as in Phase 58), the `replica` state, and
  `pending` — the suffix of the log the replica has not applied
  yet. Validity says the log splits as `applied ++ pending` and
  the replica is exactly the replay of `applied`: the replica is
  always a prefix of the primary's history, never ahead of it
  and never on a history of its own
  (`replica_eq_replay_prefix`);
* proposals are judged by exactly the Phase 29 invariant check
  on the primary. Safe work lands on the primary and is appended
  to both the log and the replica's pending suffix in the same
  step (`stepReplica_accepts`); unsafe work is refused whole and
  reaches neither copy (`stepReplica_rejects_unsafe`). The
  replica does not move when a proposal lands — lag is explicit;
* `syncOne` applies exactly the head of `pending` to the replica
  (`stepReplica_syncOne_cons`), in log order, and is inert when
  caught up (`stepReplica_syncOne_nil`). `syncAll` catches the
  replica up to the primary exactly (`stepReplica_syncAll`) and
  is idempotent. Enough `syncOne`s — at most the current lag —
  reach the same caught-up state
  (`runReplica_syncOne_replicate`);
* lag (`pending.length`) never exceeds the log length
  (`replicaLag_le_log_length`), grows by exactly one per
  accepted proposal, and shrinks by exactly one per productive
  `syncOne`. A caught-up replica (empty `pending`) is exactly
  the primary (`replica_eq_primary_of_pending_nil`);
* a propose-only stream is exactly the Phase 29 gated run on the
  primary, with log and pending both growing by exactly the
  Phase 33 accepted trace and the replica untouched
  (`runReplica_proposes_eq_runGated`): replication bookkeeping
  costs honest work nothing. Any event stream preserves validity
  and the invariant on both copies (`runReplica_valid`,
  `runReplica_preserves`, `runReplica_replica_preserves`), and
  streams compose over concatenation (`runReplica_append`).

Honest scope: this is one primary and one replica with an
in-order, lossless pending suffix modelled as shared state. It
proves the replica can only ever replay a prefix of what the
primary accepted; it does not model a network (loss, reordering,
duplication — Phases 46/47 are the in-gate answers to those),
primary failover/promotion, split-brain with two primaries, or
any bound on how long the lag lasts. If nobody sends `syncOne`
or `syncAll`, the replica stays behind forever: safety, not
liveness.
-/

/-- Replication gate state: shared `base`, `primary` state,
    accepted-proposal `log`, `replica` state, and the `pending`
    suffix of the log the replica has not applied yet. -/
structure ReplicaState (α P : Type) where
  base : α
  primary : α
  log : List P
  replica : α
  pending : List P
deriving DecidableEq

/-- Events the replication gate understands. -/
inductive ReplicaEvent (P : Type) where
  | propose (p : P)
  | syncOne
  | syncAll
deriving Repr, DecidableEq

/-- The replication gate, one event. A proposal lands on the
    primary (and is queued for the replica) iff the result is
    safe; `syncOne` applies the oldest pending entry to the
    replica; `syncAll` catches the replica up to the primary. -/
def stepReplica {α P : Type} (sys : GateSystem α P)
    (st : ReplicaState α P) : ReplicaEvent P -> ReplicaState α P
  | .propose p =>
      if sys.invariant (sys.step st.primary p) then
        ⟨st.base, sys.step st.primary p, st.log ++ [p],
          st.replica, st.pending ++ [p]⟩
      else st
  | .syncOne =>
      match st.pending with
      | [] => st
      | p :: rest =>
          ⟨st.base, st.primary, st.log, sys.step st.replica p, rest⟩
  | .syncAll => ⟨st.base, st.primary, st.log, st.primary, []⟩

/-- Validity of a replication state: the base is safe, the log is
    a step-by-step safe trace from the base, the primary is
    exactly the replay of the whole log, and the replica is
    exactly the replay of the applied prefix — the log splits as
    `applied ++ pending`, so the replica can lag but never lead
    or diverge. -/
def ReplicaValid {α P : Type} (sys : GateSystem α P)
    (st : ReplicaState α P) : Prop :=
  sys.invariant st.base = true
    ∧ traceSafe sys st.base st.log = true
    ∧ st.primary = replay sys st.base st.log
    ∧ ∃ applied : List P, st.log = applied ++ st.pending
        ∧ st.replica = replay sys st.base applied

/-- The initial replication state for a base: both copies at the
    base, empty log, nothing pending. -/
def replicaInit {α P : Type} (base : α) : ReplicaState α P :=
  ⟨base, base, [], base, []⟩

/-- A fresh primary/replica pair on a safe base is valid. -/
theorem replicaInit_valid {α P : Type} (sys : GateSystem α P)
    (base : α) (h : sys.invariant base = true) :
    ReplicaValid sys (replicaInit base : ReplicaState α P) :=
  ⟨h, rfl, rfl, [], rfl, rfl⟩

/-- Safe work lands on the primary and is queued for the replica
    in the same step; the replica itself does not move. -/
theorem stepReplica_accepts {α P : Type} (sys : GateSystem α P)
    (st : ReplicaState α P) (p : P)
    (hsafe : sys.invariant (sys.step st.primary p) = true) :
    stepReplica sys st (.propose p)
      = ⟨st.base, sys.step st.primary p, st.log ++ [p],
          st.replica, st.pending ++ [p]⟩ := by
  simp [stepReplica, hsafe]

/-- Unsafe work is refused whole: neither copy moves and nothing
    is queued for the replica. -/
theorem stepReplica_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P) (p : P)
    (hunsafe : sys.invariant (sys.step st.primary p) = false) :
    stepReplica sys st (.propose p) = st := by
  simp [stepReplica, hunsafe]

/-- `syncOne` on a caught-up replica is a total no-op. -/
theorem stepReplica_syncOne_nil {α P : Type} (sys : GateSystem α P)
    (st : ReplicaState α P) (h : st.pending = []) :
    stepReplica sys st .syncOne = st := by
  simp [stepReplica, h]

/-- `syncOne` applies exactly the oldest pending entry to the
    replica, in log order; primary and log do not move. -/
theorem stepReplica_syncOne_cons {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P)
    (p : P) (rest : List P) (h : st.pending = p :: rest) :
    stepReplica sys st .syncOne
      = ⟨st.base, st.primary, st.log, sys.step st.replica p,
          rest⟩ := by
  simp [stepReplica, h]

/-- `syncAll` catches the replica up to the primary exactly and
    empties the pending suffix. -/
theorem stepReplica_syncAll {α P : Type} (sys : GateSystem α P)
    (st : ReplicaState α P) :
    stepReplica sys st .syncAll
      = ⟨st.base, st.primary, st.log, st.primary, []⟩ :=
  rfl

/-- `syncAll` is idempotent: catching up a caught-up replica
    changes nothing. -/
theorem stepReplica_syncAll_idempotent {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P) :
    stepReplica sys (stepReplica sys st .syncAll) .syncAll
      = stepReplica sys st .syncAll := by
  simp [stepReplica]

/-- The replica is always the replay of a prefix of the log:
    it can lag the primary but can never be ahead of it or on a
    history the primary never accepted. -/
theorem replica_eq_replay_prefix {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P)
    (hvalid : ReplicaValid sys st) :
    ∃ applied : List P, st.log = applied ++ st.pending
      ∧ st.replica = replay sys st.base applied :=
  hvalid.2.2.2

/-- A caught-up replica is exactly the primary. -/
theorem replica_eq_primary_of_pending_nil {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P)
    (hvalid : ReplicaValid sys st) (h : st.pending = []) :
    st.replica = st.primary := by
  obtain ⟨-, -, hprimary, applied, hlog, hreplica⟩ := hvalid
  rw [hreplica, hprimary]
  congr 1
  rw [hlog, h]
  simp

/-- Replication lag: how many accepted entries the replica has
    not applied yet. -/
def replicaLag {α P : Type} (st : ReplicaState α P) : Nat :=
  st.pending.length

/-- Lag never exceeds the log: the replica cannot be behind by
    more than everything the primary ever accepted. -/
theorem replicaLag_le_log_length {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P)
    (hvalid : ReplicaValid sys st) :
    replicaLag st ≤ st.log.length := by
  obtain ⟨applied, hlog, -⟩ := hvalid.2.2.2
  unfold replicaLag
  rw [hlog]
  simp

/-- An accepted proposal grows the lag by exactly one. -/
theorem stepReplica_accepts_lag {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P) (p : P)
    (hsafe : sys.invariant (sys.step st.primary p) = true) :
    replicaLag (stepReplica sys st (.propose p))
      = replicaLag st + 1 := by
  rw [stepReplica_accepts sys st p hsafe]
  simp [replicaLag]

/-- A productive `syncOne` shrinks the lag by exactly one. -/
theorem stepReplica_syncOne_cons_lag {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P)
    (p : P) (rest : List P) (h : st.pending = p :: rest) :
    replicaLag (stepReplica sys st .syncOne) + 1 = replicaLag st := by
  rw [stepReplica_syncOne_cons sys st p rest h]
  simp [replicaLag, h]

/-- `syncAll` zeroes the lag. -/
theorem stepReplica_syncAll_lag {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P) :
    replicaLag (stepReplica sys st .syncAll) = 0 := by
  simp [stepReplica, replicaLag]

/-- One replication-gate event preserves validity, whatever it
    is: proposals extend both the log and the pending suffix,
    `syncOne` moves one entry from pending to applied, and
    `syncAll` marks the whole log applied. -/
theorem stepReplica_valid {α P : Type} (sys : GateSystem α P)
    (st : ReplicaState α P) (ev : ReplicaEvent P)
    (hvalid : ReplicaValid sys st) :
    ReplicaValid sys (stepReplica sys st ev) := by
  obtain ⟨hbase, htrace, hprimary, applied, hlog, hreplica⟩ := hvalid
  cases ev with
  | propose p =>
      by_cases hsafe :
          sys.invariant (sys.step st.primary p) = true
      · rw [stepReplica_accepts sys st p hsafe]
        refine ⟨hbase, ?_, ?_, applied, ?_, hreplica⟩
        · rw [traceSafe_append]
          have hone :
              traceSafe sys (replay sys st.base st.log) [p] = true := by
            rw [← hprimary]
            simp [traceSafe, hsafe]
          simp [htrace, hone]
        · rw [replay_append_singleton, ← hprimary]
        · rw [hlog]
          simp [List.append_assoc]
      · have hunsafe :
            sys.invariant (sys.step st.primary p) = false := by
          simpa [Bool.not_eq_true] using hsafe
        rw [stepReplica_rejects_unsafe sys st p hunsafe]
        exact ⟨hbase, htrace, hprimary, applied, hlog, hreplica⟩
  | syncOne =>
      cases hpend : st.pending with
      | nil =>
          rw [stepReplica_syncOne_nil sys st hpend]
          exact ⟨hbase, htrace, hprimary, applied, hlog, hreplica⟩
      | cons p rest =>
          rw [stepReplica_syncOne_cons sys st p rest hpend]
          refine ⟨hbase, htrace, hprimary, applied ++ [p], ?_, ?_⟩
          · rw [hlog, hpend]
            simp [List.append_assoc]
          · rw [replay_append_singleton, ← hreplica]
  | syncAll =>
      rw [stepReplica_syncAll]
      exact ⟨hbase, htrace, hprimary, st.log, by simp, hprimary⟩

/-- A valid primary satisfies the invariant: it is the replay of
    a step-by-step safe trace. -/
theorem replicaValid_primary_invariant {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P)
    (hvalid : ReplicaValid sys st) :
    sys.invariant st.primary = true := by
  obtain ⟨hbase, htrace, hprimary, -⟩ := hvalid
  rw [hprimary]
  exact replay_safe_of_traceSafe sys st.log st.base hbase htrace

/-- A valid replica satisfies the invariant too: its applied
    prefix is a prefix of a step-by-step safe trace. -/
theorem replicaValid_replica_invariant {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P)
    (hvalid : ReplicaValid sys st) :
    sys.invariant st.replica = true := by
  obtain ⟨hbase, htrace, -, applied, hlog, hreplica⟩ := hvalid
  have hpre : traceSafe sys st.base applied = true := by
    have h := htrace
    rw [hlog, traceSafe_append, Bool.and_eq_true] at h
    exact h.1
  rw [hreplica]
  exact replay_safe_of_traceSafe sys applied st.base hbase hpre

/-- Run a whole replication-gate event list. -/
def runReplica {α P : Type} (sys : GateSystem α P) :
    ReplicaState α P -> List (ReplicaEvent P) -> ReplicaState α P
  | st, [] => st
  | st, ev :: rest => runReplica sys (stepReplica sys st ev) rest

/-- Any event stream preserves validity: proposals, single-step
    syncs and full syncs in any order cannot make the replica
    diverge from a prefix of the primary's log. -/
theorem runReplica_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (ReplicaEvent P)) (st : ReplicaState α P),
    ReplicaValid sys st -> ReplicaValid sys (runReplica sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
      intro st h
      exact ih _ (stepReplica_valid sys st ev h)

/-- Headline: any event stream keeps the primary safe. -/
theorem runReplica_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (ReplicaEvent P)) (st : ReplicaState α P),
    ReplicaValid sys st ->
    sys.invariant (runReplica sys st evs).primary = true :=
  fun evs st h =>
    replicaValid_primary_invariant sys _ (runReplica_valid sys evs st h)

/-- Any event stream keeps the replica safe as well — a lagging
    copy is still a safe copy. -/
theorem runReplica_replica_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (ReplicaEvent P)) (st : ReplicaState α P),
    ReplicaValid sys st ->
    sys.invariant (runReplica sys st evs).replica = true :=
  fun evs st h =>
    replicaValid_replica_invariant sys _ (runReplica_valid sys evs st h)

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint must carry base, log, replica and pending. -/
theorem runReplica_append {α P : Type} (sys : GateSystem α P) :
    ∀ (evs₁ evs₂ : List (ReplicaEvent P)) (st : ReplicaState α P),
    runReplica sys st (evs₁ ++ evs₂)
      = runReplica sys (runReplica sys st evs₁) evs₂ := by
  intro evs₁
  induction evs₁ with
  | nil => intro evs₂ st; rfl
  | cons ev rest ih =>
      intro evs₂ st
      show runReplica sys (stepReplica sys st ev) (rest ++ evs₂)
        = runReplica sys (runReplica sys (stepReplica sys st ev) rest)
            evs₂
      exact ih evs₂ (stepReplica sys st ev)

/-- A propose-only stream is exactly the Phase 29 gated run on
    the primary; log and pending both grow by exactly the
    Phase 33 accepted trace, and the replica does not move until
    someone syncs it. -/
theorem runReplica_proposes_eq_runGated {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (st : ReplicaState α P),
    (runReplica sys st (ps.map ReplicaEvent.propose)).primary
        = runGated sys st.primary ps
      ∧ (runReplica sys st (ps.map ReplicaEvent.propose)).log
        = st.log ++ acceptedTrace sys st.primary ps
      ∧ (runReplica sys st (ps.map ReplicaEvent.propose)).pending
        = st.pending ++ acceptedTrace sys st.primary ps
      ∧ (runReplica sys st (ps.map ReplicaEvent.propose)).replica
        = st.replica
      ∧ (runReplica sys st (ps.map ReplicaEvent.propose)).base
        = st.base := by
  intro ps
  induction ps with
  | nil =>
      intro st
      exact ⟨rfl, by simp [runReplica, acceptedTrace],
        by simp [runReplica, acceptedTrace], rfl, rfl⟩
  | cons p rest ih =>
      intro st
      show (runReplica sys (stepReplica sys st (.propose p))
              (rest.map ReplicaEvent.propose)).primary
            = runGated sys st.primary (p :: rest)
          ∧ (runReplica sys (stepReplica sys st (.propose p))
              (rest.map ReplicaEvent.propose)).log
            = st.log ++ acceptedTrace sys st.primary (p :: rest)
          ∧ (runReplica sys (stepReplica sys st (.propose p))
              (rest.map ReplicaEvent.propose)).pending
            = st.pending ++ acceptedTrace sys st.primary (p :: rest)
          ∧ (runReplica sys (stepReplica sys st (.propose p))
              (rest.map ReplicaEvent.propose)).replica
            = st.replica
          ∧ (runReplica sys (stepReplica sys st (.propose p))
              (rest.map ReplicaEvent.propose)).base
            = st.base
      by_cases hsafe :
          sys.invariant (sys.step st.primary p) = true
      · rw [stepReplica_accepts sys st p hsafe]
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih ⟨st.base,
          sys.step st.primary p, st.log ++ [p], st.replica,
          st.pending ++ [p]⟩
        refine ⟨?_, ?_, ?_, h4, h5⟩
        · rw [h1]
          simp [runGated, stepGated, hsafe]
        · rw [h2]
          simp [acceptedTrace, hsafe, List.append_assoc]
        · rw [h3]
          simp [acceptedTrace, hsafe, List.append_assoc]
      · have hunsafe :
            sys.invariant (sys.step st.primary p) = false := by
          simpa [Bool.not_eq_true] using hsafe
        rw [stepReplica_rejects_unsafe sys st p hunsafe]
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih st
        refine ⟨?_, ?_, ?_, h4, h5⟩
        · rw [h1]
          simp [runGated, stepGated, hunsafe]
        · rw [h2]
          simp [acceptedTrace, hunsafe]
        · rw [h3]
          simp [acceptedTrace, hunsafe]

/-- Enough `syncOne`s catch the replica up: at most the current
    lag many single-step syncs empty the pending suffix and land
    the replica exactly on the primary, without touching base,
    primary or log. Extra syncs are inert. -/
theorem runReplica_syncOne_replicate {α P : Type}
    (sys : GateSystem α P) :
    ∀ (n : Nat) (st : ReplicaState α P),
    ReplicaValid sys st -> st.pending.length ≤ n ->
    (runReplica sys st
        (List.replicate n ReplicaEvent.syncOne)).pending = []
      ∧ (runReplica sys st
          (List.replicate n ReplicaEvent.syncOne)).replica
        = st.primary
      ∧ (runReplica sys st
          (List.replicate n ReplicaEvent.syncOne)).primary
        = st.primary
      ∧ (runReplica sys st
          (List.replicate n ReplicaEvent.syncOne)).log = st.log
      ∧ (runReplica sys st
          (List.replicate n ReplicaEvent.syncOne)).base = st.base := by
  intro n
  induction n with
  | zero =>
      intro st hvalid hlen
      have hpend : st.pending = [] := by
        cases hp : st.pending with
        | nil => rfl
        | cons p rest => simp [hp] at hlen
      exact ⟨hpend,
        replica_eq_primary_of_pending_nil sys st hvalid hpend,
        rfl, rfl, rfl⟩
  | succ n ih =>
      intro st hvalid hlen
      cases hpend : st.pending with
      | nil =>
          have hstep : stepReplica sys st .syncOne = st :=
            stepReplica_syncOne_nil sys st hpend
          show (runReplica sys (stepReplica sys st .syncOne)
                (List.replicate n ReplicaEvent.syncOne)).pending = []
            ∧ (runReplica sys (stepReplica sys st .syncOne)
                (List.replicate n ReplicaEvent.syncOne)).replica
              = st.primary
            ∧ (runReplica sys (stepReplica sys st .syncOne)
                (List.replicate n ReplicaEvent.syncOne)).primary
              = st.primary
            ∧ (runReplica sys (stepReplica sys st .syncOne)
                (List.replicate n ReplicaEvent.syncOne)).log = st.log
            ∧ (runReplica sys (stepReplica sys st .syncOne)
                (List.replicate n ReplicaEvent.syncOne)).base = st.base
          rw [hstep]
          exact ih st hvalid (by simp [hpend])
      | cons p rest =>
          have hstep := stepReplica_syncOne_cons sys st p rest hpend
          show (runReplica sys (stepReplica sys st .syncOne)
                (List.replicate n ReplicaEvent.syncOne)).pending = []
            ∧ (runReplica sys (stepReplica sys st .syncOne)
                (List.replicate n ReplicaEvent.syncOne)).replica
              = st.primary
            ∧ (runReplica sys (stepReplica sys st .syncOne)
                (List.replicate n ReplicaEvent.syncOne)).primary
              = st.primary
            ∧ (runReplica sys (stepReplica sys st .syncOne)
                (List.replicate n ReplicaEvent.syncOne)).log = st.log
            ∧ (runReplica sys (stepReplica sys st .syncOne)
                (List.replicate n ReplicaEvent.syncOne)).base = st.base
          rw [hstep]
          have hvalid' := stepReplica_valid sys st .syncOne hvalid
          rw [hstep] at hvalid'
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih _ hvalid' (by
            simp only []
            have : (p :: rest).length ≤ n + 1 := by
              rw [← hpend]; exact hlen
            simp at this ⊢
            omega)
          exact ⟨h1, h2, h3, h4, h5⟩

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    restock 5 and sell 4 land on the primary (stock 11) while the
    replica still sits at 10 with lag 2; one `syncOne` applies
    the restock (replica 15, lag 1); an oversell is refused by
    the primary and never queued; sell 11 lands (primary 0,
    lag 2); `syncAll` catches the replica up to 0; a further
    `syncOne` is inert. Checked by `decide`. -/

example :
    runReplica inventorySystem (replicaInit ⟨10, 0⟩)
      [.propose (.restock 5),   -- primary 15, replica 10, lag 1
       .propose (.sell 4),      -- primary 11, replica 10, lag 2
       .syncOne,                -- replica applies restock: 15
       .propose (.sell 20),     -- unsafe: refused, never queued
       .propose (.sell 11),     -- primary 0, lag 2
       .syncAll,                -- replica catches up: 0
       .syncOne]                -- caught up: inert
      = ⟨⟨10, 0⟩, ⟨0, 0⟩,
          [InvOp.restock 5, InvOp.sell 4, InvOp.sell 11],
          ⟨0, 0⟩, []⟩ := by
  decide

/-- Syncing only ever replays the log in order: two single-step
    syncs after two accepted sales land the replica on the
    primary, and a third sync changes nothing. -/
example :
    runReplica inventorySystem (replicaInit ⟨10, 0⟩)
      [.propose (.sell 4), .propose (.sell 6),
       .syncOne, .syncOne, .syncOne]
      = ⟨⟨10, 0⟩, ⟨0, 0⟩, [InvOp.sell 4, InvOp.sell 6],
          ⟨0, 0⟩, []⟩ := by
  decide
