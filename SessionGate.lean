import TruncationGate

/-! Phase 65: session gate — read-your-writes over absolute positions.

Phases 60-64 give a replica that lags, fails over, installs
snapshots and truncates its log, but nothing serves a *read*: a
client that just wrote at log position `n` and then reads from
the replica can silently get a state from before its own write.
The classic fix is a session token — the absolute log position
of the client's last write — and refusing reads the replica has
not caught up to. Phase 64 makes this subtle: truncation drops
the *relative* applied position (`appliedLength`) back towards
zero, so a token compared against the relative position would
be refused after truncation even though the replica still holds
the data, folded into the base. Phase 65 therefore tracks
absolute positions inside the gate:

* the state wraps the Phase 64 truncation core with `dropped`
  (how many accepted entries truncation has folded into the
  base), a `sessionToken` (the highest absolute position this
  session has observed), the last served read, and served /
  refused counters. `absApplied = dropped + appliedLength` and
  `absLog = dropped + log.length` are the replica's and the
  log's absolute positions;
* a truncation event updates `dropped` by exactly the number of
  entries it actually dropped (`truncateDelta`), so
  `absApplied` is *unchanged* by truncation
  (`absApplied_truncate_eq`) and never decreases under any
  event (`absApplied_mono`): syncs, snapshot installs and
  failovers can only move the absolute applied position
  forward, proposals and truncation leave it where it was;
* a read `read e token` is served — returning the replica state
  and advancing `sessionToken` to `token` — only when `e` is
  the current epoch, `token` does not go backwards for the
  session (`sessionToken ≤ token`, monotonic reads), and the
  replica has applied at least `token`
  (`token ≤ absApplied`, read-your-writes). A stale-epoch,
  backwards, or not-yet-applied read is refused: core, session
  token and last read do not move, only the refused counter
  does, so a stale read is never silently served
  (`read_stale_epoch`, `read_backwards`,
  `read_beyond_applied`);
* validity additionally requires `sessionToken ≤ absApplied`
  (the session never claims a position the replica has not
  applied) and that any served read satisfied the invariant;
  every event preserves it (`stepSession_valid`), so the
  session token stays honest across syncs, snapshots,
  truncation and failover;
* headline: a read token that was servable before a full
  truncation is still servable after it, returning the same
  replica state (`read_after_truncate`) — bounded storage does
  not break read-your-writes — and after `syncAll` any token
  within the absolute log is servable (`read_after_syncAll`);
* any event stream preserves validity and the invariant on
  both copies, the session token and absolute applied position
  never decrease, streams compose over concatenation, and a
  stream with no reads has exactly the Phase 64 core run
  (`runSession_embedTruncate_core`).

Honest scope: one session, one replica, tokens are
caller-supplied numbers — this proves the serving rule over
those numbers (epoch fencing, monotonicity, applied-position
check, truncation-stable absolute positions), not that a real
client's token honestly names its last write, that reads are
linearisable against concurrent writers (there is one gate,
events are serial), or any bound on how long a refused read
must wait before a sync makes it servable: safety, not
liveness. A served read returns the replica's current state,
which may be ahead of `token`; the guarantee is at-least-token,
not exactly-token.
-/

/-- Session gate state: the Phase 64 core, how many log entries
    truncation has folded into the base, the session's highest
    observed absolute position, the last served read, and
    served/refused counters. -/
structure SessionState (α P : Type) where
  core : FailoverState α P
  dropped : Nat
  sessionToken : Nat
  lastRead : Option α
  served : Nat
  refused : Nat
deriving DecidableEq

/-- Events the session gate understands: every Phase 64
    truncation event unchanged, plus a read carrying the epoch
    it was issued in and the session's absolute-position token. -/
inductive SessionEvent (P : Type) where
  | truncate (ev : TruncateEvent P)
  | read (epoch : Nat) (token : Nat)
deriving Repr, DecidableEq

/-- The replica's absolute applied position: entries folded
    into the base plus entries applied from the current log.
    Truncation moves entries between the two summands and so
    leaves this unchanged. -/
def absApplied {α P : Type} (st : SessionState α P) : Nat :=
  st.dropped + appliedLength st.core

/-- The accepted log's absolute length, dropped prefix included. -/
def absLog {α P : Type} (st : SessionState α P) : Nat :=
  st.dropped + st.core.core.log.length

/-- How many entries a truncation event actually drops from a
    core state: `n` for an honoured `truncate`, zero for every
    other event, refused truncations included. This mirrors
    the Phase 64 gate condition exactly. -/
def truncateDelta {α P : Type} (st : FailoverState α P) :
    TruncateEvent P -> Nat
  | .snapshot _ => 0
  | .truncate e n =>
      if e = st.epoch ∧ n ≤ appliedLength st then n else 0

/-- The session gate, one event. Truncation events delegate to
    Phase 64 and advance `dropped` by what was actually
    dropped. A read is served the replica state only at the
    current epoch, without going backwards for the session,
    and only once the replica has applied the token position;
    otherwise it is refused and only the counter moves. -/
def stepSession {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) : SessionEvent P -> SessionState α P
  | .truncate ev =>
      { st with core := (stepTruncate sys st.core ev),
                dropped := (st.dropped + truncateDelta st.core ev) }
  | .read e token =>
      if e = st.core.epoch ∧ st.sessionToken ≤ token
          ∧ token ≤ absApplied st then
        { st with lastRead := (some st.core.core.replica),
                  sessionToken := token, served := (st.served + 1) }
      else { st with refused := st.refused + 1 }

/-- Validity: the Phase 64 core is valid, the session token
    never claims a position the replica has not applied, and
    any read already served satisfied the invariant. -/
def SessionValid {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) : Prop :=
  FailoverValid sys st.core
    ∧ st.sessionToken ≤ absApplied st
    ∧ ∀ s : α, st.lastRead = some s -> sys.invariant s = true

/-- The initial session state for a base: Phase 61 init core,
    nothing dropped, token zero, no read served yet. -/
def sessionInit {α P : Type} (base : α) : SessionState α P :=
  ⟨failoverInit base, 0, 0, none, 0, 0⟩

/-- A fresh session on a safe base is valid. -/
theorem sessionInit_valid {α P : Type} (sys : GateSystem α P)
    (base : α) (h : sys.invariant base = true) :
    SessionValid sys (sessionInit base : SessionState α P) :=
  ⟨failoverInit_valid sys base h, Nat.zero_le _,
    fun _ hs => by simp [sessionInit] at hs⟩

/-! ### Absolute applied position never goes backwards -/

/-- Phase 60 steps never move the applied position backwards:
    proposals grow log and pending together, syncs shrink
    pending. -/
theorem appliedLength_stepReplica_mono {α P : Type}
    (sys : GateSystem α P) (st : ReplicaState α P)
    (ev : ReplicaEvent P) :
    st.log.length - st.pending.length
      ≤ (stepReplica sys st ev).log.length
        - (stepReplica sys st ev).pending.length := by
  cases ev with
  | propose p =>
      by_cases h : sys.invariant (sys.step st.primary p) = true
      · rw [stepReplica_accepts sys st p h]
        simp
      · have h' : sys.invariant (sys.step st.primary p) = false :=
          Bool.not_eq_true _ |>.mp h
        rw [stepReplica_rejects_unsafe sys st p h']
        exact Nat.le_refl _
  | syncOne =>
      by_cases h : st.pending = []
      · rw [stepReplica_syncOne_nil sys st h]
        exact Nat.le_refl _
      · obtain ⟨p, rest, hcons⟩ := List.exists_cons_of_ne_nil h
        rw [stepReplica_syncOne_cons sys st p rest hcons, hcons]
        simp
        omega
  | syncAll =>
      rw [stepReplica_syncAll]
      simp

/-- Phase 61 steps never move the applied position backwards:
    crash and failover do not touch log or pending. -/
theorem appliedLength_stepFailover_mono {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (ev : FailoverEvent P) :
    appliedLength st ≤ appliedLength (stepFailover sys st ev) := by
  cases ev with
  | propose p =>
      by_cases h : st.down = true
      · rw [stepFailover_propose_down sys st p h]
        exact Nat.le_refl _
      · have h' : st.down = false := Bool.not_eq_true _ |>.mp h
        rw [stepFailover_propose_up sys st p h']
        exact appliedLength_stepReplica_mono sys st.core (.propose p)
  | syncOne =>
      show appliedLength st
        ≤ appliedLength { st with
            core := stepReplica sys st.core .syncOne }
      exact appliedLength_stepReplica_mono sys st.core .syncOne
  | syncAll =>
      show appliedLength st
        ≤ appliedLength { st with
            core := stepReplica sys st.core .syncAll }
      exact appliedLength_stepReplica_mono sys st.core .syncAll
  | crashPrimary =>
      show appliedLength st
        ≤ appliedLength { st with down := true }
      exact Nat.le_refl _
  | failover =>
      by_cases h : st.down && st.core.pending.isEmpty = true
      · have hdown : st.down = true := by
          cases hd : st.down <;> simp [hd] at h ⊢
        have hpend : st.core.pending = [] := by
          cases hp : st.core.pending with
          | nil => rfl
          | cons p rest => simp [hp] at h
        rw [stepFailover_failover_success sys st hdown hpend]
        exact Nat.le_refl _
      · have hstep : stepFailover sys st .failover = st := by
          cases hd : st.down with
          | false => simp [stepFailover, hd]
          | true =>
              cases hp : st.core.pending with
              | nil => simp [hd, hp] at h
              | cons p rest => simp [stepFailover, hd, hp]
        rw [hstep]
        exact Nat.le_refl _

/-- Phase 62 steps never move the applied position backwards. -/
theorem appliedLength_stepEpoch_mono {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (ev : EpochEvent P) :
    appliedLength st ≤ appliedLength (stepEpoch sys st ev) := by
  cases ev with
  | proposeAt e p =>
      by_cases h : e = st.epoch
      · subst h
        rw [stepEpoch_proposeAt_current]
        exact appliedLength_stepFailover_mono sys st (.propose p)
      · have hstep : stepEpoch sys st (.proposeAt e p) = st := by
          simp [stepEpoch, h]
        rw [hstep]
        exact Nat.le_refl _
  | syncOne =>
      exact appliedLength_stepFailover_mono sys st .syncOne
  | syncAll =>
      exact appliedLength_stepFailover_mono sys st .syncAll
  | crashPrimary =>
      exact appliedLength_stepFailover_mono sys st .crashPrimary
  | failover =>
      exact appliedLength_stepFailover_mono sys st .failover

/-- Phase 63 steps never move the applied position backwards:
    snapshot installs refuse rollback (Phase 63). -/
theorem appliedLength_stepSnapshot_mono {α P : Type}
    (sys : GateSystem α P) (st : FailoverState α P)
    (ev : SnapshotEvent P) :
    appliedLength st ≤ appliedLength (stepSnapshot sys st ev) := by
  cases ev with
  | epoch ev => exact appliedLength_stepEpoch_mono sys st ev
  | installSnapshot e n =>
      exact (install_appliedLength sys st e n).1

/-- Truncation leaves the absolute applied position exactly
    where it was: dropped entries move from the log summand
    to the `dropped` summand. A refused truncation moves
    nothing at all. -/
theorem absApplied_truncate_eq {α P : Type}
    (sys : GateSystem α P) (st : SessionState α P)
    (e n : Nat) :
    absApplied (stepSession sys st (.truncate (.truncate e n)))
      = absApplied st := by
  by_cases h : e = st.core.epoch ∧ n ≤ appliedLength st.core
  · obtain ⟨he, hle⟩ := h
    have hcore : stepTruncate sys st.core (.truncate e n)
        = stepTruncate sys st.core (.truncate st.core.epoch n) := by
      rw [he]
    have happ := (truncate_appliedLength sys st.core n hle).2
    show (st.dropped + truncateDelta st.core (.truncate e n))
        + appliedLength (stepTruncate sys st.core (.truncate e n))
      = st.dropped + appliedLength st.core
    rw [hcore, happ]
    simp [truncateDelta, he, hle]
    omega
  · have hcore : stepTruncate sys st.core (.truncate e n)
        = st.core := by
      simp [stepTruncate, h]
    show (st.dropped + truncateDelta st.core (.truncate e n))
        + appliedLength (stepTruncate sys st.core (.truncate e n))
      = st.dropped + appliedLength st.core
    rw [hcore]
    simp [truncateDelta, h]

/-- One session event never moves the absolute applied
    position backwards, whatever it is. -/
theorem absApplied_mono {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) (ev : SessionEvent P) :
    absApplied st ≤ absApplied (stepSession sys st ev) := by
  cases ev with
  | truncate ev =>
      cases ev with
      | snapshot ev =>
          show st.dropped + appliedLength st.core
            ≤ (st.dropped + truncateDelta st.core (.snapshot ev))
              + appliedLength
                  (stepTruncate sys st.core (.snapshot ev))
          simp only [truncateDelta, Nat.add_zero]
          show st.dropped + appliedLength st.core
            ≤ st.dropped + appliedLength (stepSnapshot sys st.core ev)
          have h := appliedLength_stepSnapshot_mono sys st.core ev
          omega
      | truncate e n =>
          exact Nat.le_of_eq (absApplied_truncate_eq sys st e n).symm
  | read e token =>
      by_cases h : e = st.core.epoch ∧ st.sessionToken ≤ token
          ∧ token ≤ absApplied st
      · have hstep : stepSession sys st (.read e token)
            = { st with lastRead := (some st.core.core.replica),
                        sessionToken := token, served := (st.served + 1) } := by
          simp [stepSession, h]
        rw [hstep]
        exact Nat.le_refl _
      · have hstep : stepSession sys st (.read e token)
            = { st with refused := st.refused + 1 } := by
          simp [stepSession, h]
        rw [hstep]
        exact Nat.le_refl _

/-! ### Read outcomes -/

/-- A servable read returns exactly the replica state, advances
    the session token to the read token, counts as served, and
    touches neither the core nor `dropped`. -/
theorem read_success {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) (token : Nat)
    (hsess : st.sessionToken ≤ token)
    (happ : token ≤ absApplied st) :
    stepSession sys st (.read st.core.epoch token)
      = { st with lastRead := (some st.core.core.replica),
                  sessionToken := token, served := (st.served + 1) } := by
  simp [stepSession, hsess, happ]

/-- A read issued in a non-current epoch — an old leader's
    session after a promotion, or one from the future — is
    refused: only the refused counter moves. -/
theorem read_stale_epoch {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) (e token : Nat)
    (h : e ≠ st.core.epoch) :
    stepSession sys st (.read e token)
      = { st with refused := st.refused + 1 } := by
  simp [stepSession, h]

/-- A read whose token goes backwards for the session would
    break monotonic reads; it is refused, however applied the
    position is. -/
theorem read_backwards {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) (e token : Nat)
    (h : token < st.sessionToken) :
    stepSession sys st (.read e token)
      = { st with refused := st.refused + 1 } := by
  have hnot : ¬ (e = st.core.epoch ∧ st.sessionToken ≤ token
      ∧ token ≤ absApplied st) := fun hc => by omega
  simp [stepSession, hnot]

/-- A read ahead of what the replica has applied — the
    read-your-writes violation — is refused, never served
    stale: only the refused counter moves. -/
theorem read_beyond_applied {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) (e token : Nat)
    (h : absApplied st < token) :
    stepSession sys st (.read e token)
      = { st with refused := st.refused + 1 } := by
  have hnot : ¬ (e = st.core.epoch ∧ st.sessionToken ≤ token
      ∧ token ≤ absApplied st) := fun hc => by omega
  simp [stepSession, hnot]

/-- A refused read changes nothing but the refused counter:
    core, dropped count, session token and last read are
    exactly as before. -/
theorem read_refused_preserves {α P : Type}
    (sys : GateSystem α P) (st : SessionState α P)
    (e token : Nat)
    (h : ¬ (e = st.core.epoch ∧ st.sessionToken ≤ token
      ∧ token ≤ absApplied st)) :
    (stepSession sys st (.read e token)).core = st.core
      ∧ (stepSession sys st (.read e token)).dropped = st.dropped
      ∧ (stepSession sys st (.read e token)).sessionToken
          = st.sessionToken
      ∧ (stepSession sys st (.read e token)).lastRead
          = st.lastRead
      ∧ (stepSession sys st (.read e token)).refused
          = st.refused + 1 := by
  have hstep : stepSession sys st (.read e token)
      = { st with refused := st.refused + 1 } := by
    simp [stepSession, h]
  rw [hstep]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A served read is safe: on a valid state the returned
    replica state satisfies the invariant. -/
theorem read_served_safe {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) (token : Nat)
    (hvalid : SessionValid sys st)
    (hsess : st.sessionToken ≤ token)
    (happ : token ≤ absApplied st) :
    (stepSession sys st (.read st.core.epoch token)).lastRead
        = some st.core.core.replica
      ∧ sys.invariant st.core.core.replica = true := by
  rw [read_success sys st token hsess happ]
  exact ⟨rfl, replicaValid_replica_invariant sys _ hvalid.1⟩

/-- The session token never goes backwards in one step:
    truncation events leave it, served reads advance it to a
    token at or ahead of it, refused reads leave it. -/
theorem sessionToken_mono {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) (ev : SessionEvent P) :
    st.sessionToken ≤ (stepSession sys st ev).sessionToken := by
  cases ev with
  | truncate ev => exact Nat.le_refl _
  | read e token =>
      by_cases h : e = st.core.epoch ∧ st.sessionToken ≤ token
          ∧ token ≤ absApplied st
      · have hstep : stepSession sys st (.read e token)
            = { st with lastRead := (some st.core.core.replica),
                        sessionToken := token, served := (st.served + 1) } := by
          simp [stepSession, h]
        rw [hstep]
        exact h.2.1
      · have hstep : stepSession sys st (.read e token)
            = { st with refused := st.refused + 1 } := by
          simp [stepSession, h]
        rw [hstep]
        exact Nat.le_refl _

/-! ### Validity preservation -/

/-- One session event preserves validity, whatever it is:
    core events are Phase 64 steps and the absolute applied
    position only moves forward, so the session token stays
    honest; a served read records a safe replica state. -/
theorem stepSession_valid {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) (ev : SessionEvent P)
    (hvalid : SessionValid sys st) :
    SessionValid sys (stepSession sys st ev) := by
  obtain ⟨hcore, htoken, hread⟩ := hvalid
  cases ev with
  | truncate ev =>
      refine ⟨stepTruncate_valid sys st.core ev hcore, ?_, hread⟩
      show st.sessionToken
        ≤ absApplied (stepSession sys st (.truncate ev))
      exact Nat.le_trans htoken (absApplied_mono sys st (.truncate ev))
  | read e token =>
      by_cases h : e = st.core.epoch ∧ st.sessionToken ≤ token
          ∧ token ≤ absApplied st
      · have hstep : stepSession sys st (.read e token)
            = { st with lastRead := (some st.core.core.replica),
                        sessionToken := token, served := (st.served + 1) } := by
          simp [stepSession, h]
        rw [hstep]
        refine ⟨hcore, h.2.2, ?_⟩
        intro s hs
        simp only [] at hs
        have : s = st.core.core.replica := by
          injection hs with hs'
          exact hs'.symm
        rw [this]
        exact replicaValid_replica_invariant sys _ hcore
      · have hstep : stepSession sys st (.read e token)
            = { st with refused := st.refused + 1 } := by
          simp [stepSession, h]
        rw [hstep]
        exact ⟨hcore, htoken, hread⟩

/-- Run a whole session event list. -/
def runSession {α P : Type} (sys : GateSystem α P) :
    SessionState α P -> List (SessionEvent P) -> SessionState α P
  | st, [] => st
  | st, ev :: rest => runSession sys (stepSession sys st ev) rest

/-- Any event stream preserves validity. -/
theorem runSession_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (SessionEvent P)) (st : SessionState α P),
    SessionValid sys st -> SessionValid sys (runSession sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
      intro st h
      exact ih _ (stepSession_valid sys st ev h)

/-- Headline: any event stream keeps the primary safe, whatever
    reads are interleaved with the work. -/
theorem runSession_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (SessionEvent P)) (st : SessionState α P),
    SessionValid sys st ->
    sys.invariant (runSession sys st evs).core.core.primary = true :=
  fun evs st h =>
    replicaValid_primary_invariant sys _
      (runSession_valid sys evs st h).1

/-- Any event stream keeps the replica — the state reads are
    served from — safe as well. -/
theorem runSession_replica_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (SessionEvent P)) (st : SessionState α P),
    SessionValid sys st ->
    sys.invariant (runSession sys st evs).core.core.replica = true :=
  fun evs st h =>
    replicaValid_replica_invariant sys _
      (runSession_valid sys evs st h).1

/-- The session token never decreases over a stream: monotonic
    reads hold across the whole session, not just one read. -/
theorem runSession_sessionToken_mono {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (SessionEvent P)) (st : SessionState α P),
    st.sessionToken ≤ (runSession sys st evs).sessionToken := by
  intro evs
  induction evs with
  | nil => intro st; exact Nat.le_refl _
  | cons ev rest ih =>
      intro st
      exact Nat.le_trans (sessionToken_mono sys st ev)
        (ih (stepSession sys st ev))

/-- The absolute applied position never decreases over a
    stream, truncation included. -/
theorem runSession_absApplied_mono {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (SessionEvent P)) (st : SessionState α P),
    absApplied st ≤ absApplied (runSession sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st; exact Nat.le_refl _
  | cons ev rest ih =>
      intro st
      exact Nat.le_trans (absApplied_mono sys st ev)
        (ih (stepSession sys st ev))

/-- Streams compose over concatenation (checkpoint shape: the
    checkpoint carries core, dropped count and session token,
    so resuming cannot rewind the session). -/
theorem runSession_append {α P : Type} (sys : GateSystem α P) :
    ∀ (evs₁ evs₂ : List (SessionEvent P)) (st : SessionState α P),
    runSession sys st (evs₁ ++ evs₂)
      = runSession sys (runSession sys st evs₁) evs₂ := by
  intro evs₁
  induction evs₁ with
  | nil => intro evs₂ st; rfl
  | cons ev rest ih =>
      intro evs₂ st
      show runSession sys (stepSession sys st ev) (rest ++ evs₂)
        = runSession sys
            (runSession sys (stepSession sys st ev) rest) evs₂
      exact ih evs₂ (stepSession sys st ev)

/-- A stream with no reads has exactly the Phase 64 core run,
    and leaves the session token, last read and both counters
    untouched: adding reads changes nothing for work that
    never reads. -/
theorem runSession_embedTruncate_core {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (TruncateEvent P)) (st : SessionState α P),
    (runSession sys st (evs.map SessionEvent.truncate)).core
        = runTruncate sys st.core evs
      ∧ (runSession sys st (evs.map SessionEvent.truncate)).sessionToken
          = st.sessionToken
      ∧ (runSession sys st (evs.map SessionEvent.truncate)).lastRead
          = st.lastRead
      ∧ (runSession sys st (evs.map SessionEvent.truncate)).served
          = st.served
      ∧ (runSession sys st (evs.map SessionEvent.truncate)).refused
          = st.refused := by
  intro evs
  induction evs with
  | nil => intro st; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons ev rest ih =>
      intro st
      simp only [List.map_cons]
      have h := ih (stepSession sys st (.truncate ev))
      refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      show (runSession sys (stepSession sys st (.truncate ev))
          (rest.map SessionEvent.truncate)).core
        = runTruncate sys (stepTruncate sys st.core ev) rest
      rw [h.1]
      rfl

/-! ### Headlines -/

/-- Headline: truncating the whole applied prefix does not
    break a servable read. A token within the absolute applied
    position before truncation is still within it afterwards —
    the entries moved into the base, the position did not move
    — and the read serves the same replica state. -/
theorem read_after_truncate {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) (token : Nat)
    (hsess : st.sessionToken ≤ token)
    (happ : token ≤ absApplied st) :
    let st₁ := stepSession sys st
      (.truncate (.truncate st.core.epoch (appliedLength st.core)))
    (stepSession sys st₁ (.read st₁.core.epoch token)).lastRead
        = some st.core.core.replica
      ∧ (stepSession sys st₁ (.read st₁.core.epoch token)).sessionToken
          = token := by
  intro st₁
  have happ₁ : token ≤ absApplied st₁ := by
    show token ≤ absApplied (stepSession sys st
      (.truncate (.truncate st.core.epoch (appliedLength st.core))))
    rw [absApplied_truncate_eq]
    exact happ
  have hsess₁ : st₁.sessionToken ≤ token := hsess
  have hrep₁ : st₁.core.core.replica = st.core.core.replica :=
    (truncate_preserves_copies sys st.core _ _).2.1
  rw [read_success sys st₁ token hsess₁ happ₁, hrep₁]
  exact ⟨rfl, rfl⟩

/-- After `syncAll` the replica has applied the whole absolute
    log, so any token within it — in particular the token of
    the session's own last write — is servable, returning the
    primary's state. -/
theorem read_after_syncAll {α P : Type} (sys : GateSystem α P)
    (st : SessionState α P) (token : Nat)
    (hsess : st.sessionToken ≤ token)
    (hlog : token ≤ absLog st) :
    let st₁ := stepSession sys st
      (.truncate (.snapshot (.epoch .syncAll)))
    (stepSession sys st₁ (.read st₁.core.epoch token)).lastRead
        = some st.core.core.primary
      ∧ (stepSession sys st₁ (.read st₁.core.epoch token)).sessionToken
          = token := by
  intro st₁
  have happ₁ : token ≤ absApplied st₁ := by
    show token ≤ absApplied (stepSession sys st
      (.truncate (.snapshot (.epoch .syncAll))))
    show token ≤ (st.dropped + truncateDelta st.core
        (.snapshot (.epoch .syncAll)))
      + appliedLength (stepTruncate sys st.core
          (.snapshot (.epoch .syncAll)))
    simp only [truncateDelta, Nat.add_zero]
    show token ≤ st.dropped
      + appliedLength (stepSnapshot sys st.core (.epoch .syncAll))
    show token ≤ st.dropped
      + appliedLength (stepEpoch sys st.core .syncAll)
    show token ≤ st.dropped
      + appliedLength (stepFailover sys st.core .syncAll)
    show token ≤ st.dropped
      + appliedLength { st.core with
          core := stepReplica sys st.core.core .syncAll }
    rw [stepReplica_syncAll]
    show token ≤ st.dropped
      + (st.core.core.log.length - [].length)
    simp only [List.length_nil, Nat.sub_zero]
    exact hlog
  have hsess₁ : st₁.sessionToken ≤ token := hsess
  have hrep₁ : st₁.core.core.replica = st.core.core.primary := rfl
  rw [read_success sys st₁ token hsess₁ happ₁, hrep₁]
  exact ⟨rfl, rfl⟩

/-! Concrete instance on the Phase 29 inventory domain, stock
    10: `restock 5` lands at absolute position 1, a read with
    token 1 before any sync is refused (replica still at 10,
    absolute applied 0); after `syncAll` the same read serves
    15; truncating the whole log folds it into the base
    (`dropped` 1, relative applied back to 0) and the token-1
    read *still* serves 15 — the absolute position did not
    move; `sell 4` lands at absolute position 2, token 2 is
    refused until sync, then serves 11; a backwards token-1
    read and a future-epoch read are refused. Final: served 3,
    refused 4, session token 2. Checked by `decide`. -/

example :
    runSession inventorySystem (sessionInit ⟨10, 0⟩)
      [.truncate (.snapshot (.epoch (.proposeAt 0 (.restock 5)))),
       .read 0 1,                    -- not applied yet: refused
       .truncate (.snapshot (.epoch .syncAll)),
       .read 0 1,                    -- served: 15, token 1
       .truncate (.truncate 0 1),    -- base 15, dropped 1, log []
       .read 0 1,                    -- still served: 15
       .truncate (.snapshot (.epoch (.proposeAt 0 (.sell 4)))),
       .read 0 2,                    -- sell not applied: refused
       .truncate (.snapshot (.epoch .syncAll)),
       .read 0 2,                    -- served: 11, token 2
       .read 0 1,                    -- backwards: refused
       .read 9 2]                    -- future epoch: refused
      = ⟨⟨⟨⟨15, 0⟩, ⟨11, 0⟩, [InvOp.sell 4], ⟨11, 0⟩, []⟩,
          false, false, 0⟩, 1, 2, some ⟨11, 0⟩, 3, 4⟩ := by
  decide
