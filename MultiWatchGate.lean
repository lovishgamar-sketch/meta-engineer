import WatchGate

/-! Phase 67: multi-watch gate — many exactly-once watches.

Phase 66 allows one pending watch; registering a second
replaces the first, which then never fires. Real clients are
many, so Phase 67 keeps a *list* of pending watch tokens on
top of the Phase 65 session state (via Phase 66's import):

* `register token` appends a watch — it never replaces or
  drops an existing one, and duplicate tokens are distinct
  watches (two clients may watch the same position; both
  fire). `cancel token` removes exactly one pending watch at
  that token (the first occurrence), leaving duplicates and
  every other watch untouched, and never fires anything;
* after every session event and every registration, the gate
  partitions the pending list: watches at or behind
  `absApplied` move to the `fired` list, in registration
  order, and watches still ahead stay pending, also in order.
  Registering at an already-applied position therefore fires
  on registration, as in Phase 66;
* exactly-once is an accounting identity, not a hope: the
  firing check conserves `pending.length + fired.length`
  (`fireReady_length`), a session event conserves it too
  (`stepMultiWatch_session_length`), registration increases
  it by exactly one (`stepMultiWatch_register_length`), and
  cancelling a pending token decreases it by exactly one
  (`cancel_of_mem_length`). No watch is lost, duplicated, or
  invented by any event;
* validity carries the Phase 66 safety facts for every watch:
  each pending token is strictly ahead of the applied
  position (`multiWatch_pending_not_reached`) and each fired
  token was genuinely reached (`multiWatch_fired_reached` —
  no watch ever fires early). Every event preserves validity
  (`stepMultiWatch_valid`), using Phase 65's `absApplied_mono`
  so a fired token stays reached forever;
* headlines: truncation cannot lose any pending watch — the
  absolute applied position does not move, so the whole
  pending and fired lists survive a truncation untouched
  (`multiWatch_survives_truncate`) — and `syncAll` fires
  every watch within the absolute log, in registration order
  (`multiWatch_fires_after_syncAll`);
* any stream preserves validity and the invariant on both
  copies, total watches grow by at most one per event,
  streams compose, and pure session work with no watches is
  exactly the Phase 65 session run
  (`runMultiWatch_embedSession`).

Honest scope: one session, one replica, caller-supplied
tokens, as in Phases 65/66. This proves the firing and
accounting rules over those numbers (never early, exactly
once each, truncation-stable, cancel removes one), not
delivery of notifications over a network, not telling a
cancelled watch's client, and no bound on when a sync fires
a pending watch: safety, not liveness.
-/

/-- Multi-watch state: the Phase 65 session state, the pending
    watch tokens in registration order, and the fired watch
    tokens in firing order. -/
structure MultiWatchState (α P : Type) where
  session : SessionState α P
  pending : List Nat
  fired : List Nat
deriving DecidableEq

/-- Events: every Phase 65 session event unchanged, plus
    registering a watch and cancelling one pending watch. -/
inductive MultiWatchEvent (P : Type) where
  | session (ev : SessionEvent P)
  | register (token : Nat)
  | cancel (token : Nat)
deriving Repr, DecidableEq

/-- Fire every pending watch the replica has reached: reached
    watches move to `fired` in registration order, watches
    still ahead stay pending in registration order. The
    session state is untouched. -/
def fireReady {α P : Type} (st : MultiWatchState α P) :
    MultiWatchState α P :=
  { st with
    pending := st.pending.filter
      (fun t => decide (absApplied st.session < t)),
    fired := st.fired ++ st.pending.filter
      (fun t => decide (t ≤ absApplied st.session)) }

/-- The multi-watch gate, one event. Session work delegates
    to Phase 65; registration appends (never replaces);
    cancellation removes one pending occurrence and fires
    nothing. Session work and registration are followed by
    the firing check. -/
def stepMultiWatch {α P : Type} (sys : GateSystem α P)
    (st : MultiWatchState α P) :
    MultiWatchEvent P -> MultiWatchState α P
  | .session ev =>
      fireReady { st with
        session := stepSession sys st.session ev }
  | .register token =>
      fireReady { st with pending := st.pending ++ [token] }
  | .cancel token =>
      { st with pending := st.pending.erase token }

/-- Validity: the session is valid, every pending watch is
    still strictly ahead of the applied position, and every
    fired watch's token has genuinely been reached. -/
def MultiWatchValid {α P : Type} (sys : GateSystem α P)
    (st : MultiWatchState α P) : Prop :=
  SessionValid sys st.session
    ∧ (∀ t : Nat, t ∈ st.pending -> absApplied st.session < t)
    ∧ (∀ t : Nat, t ∈ st.fired -> t ≤ absApplied st.session)

/-- The initial multi-watch state for a base. -/
def multiWatchInit {α P : Type} (base : α) :
    MultiWatchState α P :=
  ⟨sessionInit base, [], []⟩

/-- A fresh multi-watch state on a safe base is valid. -/
theorem multiWatchInit_valid {α P : Type}
    (sys : GateSystem α P) (base : α)
    (h : sys.invariant base = true) :
    MultiWatchValid sys (multiWatchInit base : MultiWatchState α P) :=
  ⟨sessionInit_valid sys base h,
    fun _ ht => by simp [multiWatchInit] at ht,
    fun _ ht => by simp [multiWatchInit] at ht⟩

/-! ### Partition lemmas for the firing check -/

/-- The ahead/ready filters partition any token list: their
    lengths add up to the whole list. Nothing is dropped or
    duplicated by the split. -/
theorem watch_partition_length (l : List Nat) (n : Nat) :
    (l.filter (fun t => decide (n < t))).length
      + (l.filter (fun t => decide (t ≤ n))).length
      = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : n < a
      · have h2 : ¬ a ≤ n := by omega
        simp [h, h2]
        omega
      · have h2 : a ≤ n := by omega
        simp [h, h2]
        omega

/-- If every token is ahead, the ahead filter keeps them all. -/
theorem filter_ahead_eq_self_of_all_ahead (l : List Nat)
    (n : Nat) (h : ∀ t ∈ l, n < t) :
    l.filter (fun t => decide (n < t)) = l :=
  List.filter_eq_self.mpr (fun a ha => by simp [h a ha])

/-- If every token is ahead, the ready filter is empty. -/
theorem filter_ready_eq_nil_of_all_ahead (l : List Nat)
    (n : Nat) (h : ∀ t ∈ l, n < t) :
    l.filter (fun t => decide (t ≤ n)) = [] :=
  List.filter_eq_nil_iff.mpr (fun a ha => by
    have hlt := h a ha
    simp [show ¬ a ≤ n by omega])

/-- If every token is reached, the ahead filter is empty. -/
theorem filter_ahead_eq_nil_of_all_ready (l : List Nat)
    (n : Nat) (h : ∀ t ∈ l, t ≤ n) :
    l.filter (fun t => decide (n < t)) = [] :=
  List.filter_eq_nil_iff.mpr (fun a ha => by
    have hle := h a ha
    simp [show ¬ n < a by omega])

/-- If every token is reached, the ready filter keeps them
    all, in order. -/
theorem filter_ready_eq_self_of_all_ready (l : List Nat)
    (n : Nat) (h : ∀ t ∈ l, t ≤ n) :
    l.filter (fun t => decide (t ≤ n)) = l :=
  List.filter_eq_self.mpr (fun a ha => by simp [h a ha])

/-! ### The firing check -/

/-- The firing check never touches the session state. -/
theorem fireReady_session {α P : Type}
    (st : MultiWatchState α P) :
    (fireReady st).session = st.session := rfl

/-- After the firing check, every watch still pending is
    strictly ahead of the applied position. -/
theorem fireReady_pending_ahead {α P : Type}
    (st : MultiWatchState α P) (t : Nat)
    (h : t ∈ (fireReady st).pending) :
    absApplied st.session < t := by
  simp only [fireReady, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

/-- After the firing check, every fired watch was reached,
    provided the previously fired ones were. -/
theorem fireReady_fired_reached {α P : Type}
    (st : MultiWatchState α P)
    (h : ∀ t ∈ st.fired, t ≤ absApplied st.session)
    (t : Nat) (ht : t ∈ (fireReady st).fired) :
    t ≤ absApplied st.session := by
  simp only [fireReady, List.mem_append, List.mem_filter,
    decide_eq_true_eq] at ht
  rcases ht with hold | ⟨_, hnew⟩
  · exact h t hold
  · exact hnew

/-- Exactly-once accounting for the firing check: pending
    plus fired is conserved. A watch moves from one list to
    the other; none is lost, duplicated, or invented. -/
theorem fireReady_length {α P : Type}
    (st : MultiWatchState α P) :
    (fireReady st).pending.length + (fireReady st).fired.length
      = st.pending.length + st.fired.length := by
  have hpart := watch_partition_length st.pending
    (absApplied st.session)
  simp only [fireReady, List.length_append]
  omega

/-- If every pending watch is still ahead, the firing check
    is the identity. -/
theorem fireReady_eq_self_of_all_ahead {α P : Type}
    (st : MultiWatchState α P)
    (h : ∀ t ∈ st.pending, absApplied st.session < t) :
    fireReady st = st := by
  show ({ st with
      pending := st.pending.filter
        (fun t => decide (absApplied st.session < t)),
      fired := st.fired ++ st.pending.filter
        (fun t => decide (t ≤ absApplied st.session)) }
    : MultiWatchState α P) = st
  rw [filter_ahead_eq_self_of_all_ahead _ _ h,
    filter_ready_eq_nil_of_all_ahead _ _ h, List.append_nil]

/-- If every pending watch has been reached, all of them
    fire, in registration order, and none stays pending. -/
theorem fireReady_all_ready {α P : Type}
    (st : MultiWatchState α P)
    (h : ∀ t ∈ st.pending, t ≤ absApplied st.session) :
    (fireReady st).pending = []
      ∧ (fireReady st).fired = st.fired ++ st.pending := by
  show st.pending.filter
        (fun t => decide (absApplied st.session < t)) = []
      ∧ st.fired ++ st.pending.filter
          (fun t => decide (t ≤ absApplied st.session))
        = st.fired ++ st.pending
  rw [filter_ahead_eq_nil_of_all_ready _ _ h,
    filter_ready_eq_self_of_all_ready _ _ h]
  exact ⟨rfl, rfl⟩

/-- The firing check establishes validity from a valid
    session whose fired watches were reached. -/
theorem fireReady_valid {α P : Type} (sys : GateSystem α P)
    (st : MultiWatchState α P)
    (hsess : SessionValid sys st.session)
    (hfired : ∀ t ∈ st.fired, t ≤ absApplied st.session) :
    MultiWatchValid sys (fireReady st) :=
  ⟨hsess, fun t ht => fireReady_pending_ahead st t ht,
    fun t ht => fireReady_fired_reached st hfired t ht⟩

/-! ### Validity and the two safety facts -/

/-- A pending watch has not been reached: it must not have
    fired yet, and on a valid state it has not. -/
theorem multiWatch_pending_not_reached {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (hvalid : MultiWatchValid sys st) (t : Nat)
    (ht : t ∈ st.pending) : absApplied st.session < t :=
  hvalid.2.1 t ht

/-- A fired watch was reached: no watch ever fires early. -/
theorem multiWatch_fired_reached {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (hvalid : MultiWatchValid sys st) (t : Nat)
    (ht : t ∈ st.fired) : t ≤ absApplied st.session :=
  hvalid.2.2 t ht

/-- One multi-watch event preserves validity, whatever it
    is: session work is a Phase 65 step and `absApplied`
    only moves forward, so fired tokens stay reached;
    registration and cancellation are checked by the firing
    partition and by erasure keeping a sublist. -/
theorem stepMultiWatch_valid {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (ev : MultiWatchEvent P)
    (hvalid : MultiWatchValid sys st) :
    MultiWatchValid sys (stepMultiWatch sys st ev) := by
  obtain ⟨hsess, hpend, hfired⟩ := hvalid
  cases ev with
  | session ev =>
      show MultiWatchValid sys (fireReady { st with
        session := stepSession sys st.session ev })
      apply fireReady_valid
      · exact stepSession_valid sys st.session ev hsess
      · intro t ht
        exact Nat.le_trans (hfired t ht)
          (absApplied_mono sys st.session ev)
  | register token =>
      show MultiWatchValid sys (fireReady { st with
        pending := st.pending ++ [token] })
      exact fireReady_valid sys _ hsess hfired
  | cancel token =>
      show MultiWatchValid sys
        { st with pending := st.pending.erase token }
      refine ⟨hsess, fun t ht => hpend t ?_, hfired⟩
      exact List.mem_of_mem_erase ht

/-! ### Exactly-once accounting per event -/

/-- A session event conserves the total number of watches:
    it may fire some, it creates and destroys none. -/
theorem stepMultiWatch_session_length {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (ev : SessionEvent P) :
    (stepMultiWatch sys st (.session ev)).pending.length
        + (stepMultiWatch sys st (.session ev)).fired.length
      = st.pending.length + st.fired.length :=
  fireReady_length { st with
    session := stepSession sys st.session ev }

/-- Registration increases the total number of watches by
    exactly one, whether the new watch fires on the spot or
    stays pending. -/
theorem stepMultiWatch_register_length {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (token : Nat) :
    (stepMultiWatch sys st (.register token)).pending.length
        + (stepMultiWatch sys st (.register token)).fired.length
      = st.pending.length + st.fired.length + 1 := by
  have h := fireReady_length
    { st with pending := st.pending ++ [token] }
  simp only [List.length_append, List.length_cons,
    List.length_nil] at h
  show (fireReady { st with
        pending := st.pending ++ [token] }).pending.length
      + (fireReady { st with
          pending := st.pending ++ [token] }).fired.length
    = st.pending.length + st.fired.length + 1
  omega

/-- Cancellation touches only the pending list: session and
    fired watches are exactly as they were, and exactly one
    occurrence of the token is erased. -/
theorem stepMultiWatch_cancel {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (token : Nat) :
    (stepMultiWatch sys st (.cancel token)).session = st.session
      ∧ (stepMultiWatch sys st (.cancel token)).fired = st.fired
      ∧ (stepMultiWatch sys st (.cancel token)).pending
          = st.pending.erase token :=
  ⟨rfl, rfl, rfl⟩

/-- Cancelling a token that is pending decreases the total
    number of watches by exactly one — one watch removed,
    duplicates and all other watches untouched. -/
theorem cancel_of_mem_length {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (token : Nat) (h : token ∈ st.pending) :
    (stepMultiWatch sys st (.cancel token)).pending.length
        + (stepMultiWatch sys st (.cancel token)).fired.length
        + 1
      = st.pending.length + st.fired.length := by
  show (st.pending.erase token).length + st.fired.length + 1
    = st.pending.length + st.fired.length
  rw [List.length_erase_of_mem h]
  have hpos : 0 < st.pending.length :=
    List.length_pos_of_mem h
  omega

/-- Cancelling a token that is not pending is the identity:
    no watch is disturbed. -/
theorem cancel_of_not_mem {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (token : Nat) (h : token ∉ st.pending) :
    stepMultiWatch sys st (.cancel token) = st := by
  show ({ st with pending := st.pending.erase token }
    : MultiWatchState α P) = st
  rw [List.erase_of_not_mem h]

/-- No event increases the total number of watches by more
    than one. -/
theorem stepMultiWatch_length_le {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (ev : MultiWatchEvent P) :
    (stepMultiWatch sys st ev).pending.length
        + (stepMultiWatch sys st ev).fired.length
      ≤ st.pending.length + st.fired.length + 1 := by
  cases ev with
  | session ev =>
      rw [stepMultiWatch_session_length]
      omega
  | register token =>
      rw [stepMultiWatch_register_length]
      omega
  | cancel token =>
      have h := stepMultiWatch_cancel sys st token
      rw [h.2.1, h.2.2]
      have herase : (st.pending.erase token).length
          ≤ st.pending.length :=
        List.length_erase_le
      omega

/-! ### Registration outcomes -/

/-- Registering at an already-applied position fires on the
    spot: the token is in the fired list immediately. -/
theorem multiRegister_ready_fires {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (token : Nat) (h : token ≤ absApplied st.session) :
    token ∈ (stepMultiWatch sys st (.register token)).fired := by
  show token ∈ (fireReady { st with
    pending := st.pending ++ [token] }).fired
  simp only [fireReady, List.mem_append, List.mem_filter,
    decide_eq_true_eq]
  exact Or.inr ⟨by simp, h⟩

/-- Registering ahead of the applied position on a valid
    state appends the watch to the pending list and fires
    nothing: existing watches are never replaced. -/
theorem multiRegister_pending {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (token : Nat) (hvalid : MultiWatchValid sys st)
    (h : absApplied st.session < token) :
    stepMultiWatch sys st (.register token)
      = { st with pending := st.pending ++ [token] } := by
  show fireReady { st with pending := st.pending ++ [token] }
    = { st with pending := st.pending ++ [token] }
  apply fireReady_eq_self_of_all_ahead
  intro t ht
  simp only [List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact hvalid.2.1 t ht
  · exact h

/-! ### Headlines -/

/-- Headline: truncation cannot lose any pending watch. The
    absolute applied position does not move under truncation
    (Phase 65), so on a valid state the whole pending and
    fired lists survive a truncation untouched. -/
theorem multiWatch_survives_truncate {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (e n : Nat) (hvalid : MultiWatchValid sys st) :
    (stepMultiWatch sys st
        (.session (.truncate (.truncate e n)))).pending
        = st.pending
      ∧ (stepMultiWatch sys st
          (.session (.truncate (.truncate e n)))).fired
          = st.fired := by
  have happ : absApplied (stepSession sys st.session
        (.truncate (.truncate e n))) = absApplied st.session :=
    absApplied_truncate_eq sys st.session e n
  have hstep : stepMultiWatch sys st
        (.session (.truncate (.truncate e n)))
      = { st with session := (stepSession sys st.session
            (.truncate (.truncate e n))) } := by
    show fireReady { st with session := (stepSession sys st.session
          (.truncate (.truncate e n))) } = _
    apply fireReady_eq_self_of_all_ahead
    intro t ht
    rw [happ]
    exact hvalid.2.1 t ht
  rw [hstep]
  exact ⟨rfl, rfl⟩

/-- Headline: `syncAll` fires every pending watch within the
    absolute log, in registration order, leaving none
    pending. -/
theorem multiWatch_fires_after_syncAll {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (hlog : ∀ t ∈ st.pending, t ≤ absLog st.session) :
    (stepMultiWatch sys st
        (.session (.truncate (.snapshot (.epoch .syncAll))))).pending
        = []
      ∧ (stepMultiWatch sys st
          (.session (.truncate (.snapshot (.epoch .syncAll))))).fired
          = st.fired ++ st.pending := by
  have happ : ∀ t ∈ st.pending,
      t ≤ absApplied (stepSession sys st.session
        (.truncate (.snapshot (.epoch .syncAll)))) := by
    intro t ht
    show t ≤ (st.session.dropped + truncateDelta st.session.core
        (.snapshot (.epoch .syncAll)))
      + appliedLength (stepTruncate sys st.session.core
          (.snapshot (.epoch .syncAll)))
    simp only [truncateDelta, Nat.add_zero]
    show t ≤ st.session.dropped
      + appliedLength (stepSnapshot sys st.session.core
          (.epoch .syncAll))
    show t ≤ st.session.dropped
      + appliedLength (stepEpoch sys st.session.core .syncAll)
    show t ≤ st.session.dropped
      + appliedLength (stepFailover sys st.session.core .syncAll)
    show t ≤ st.session.dropped
      + appliedLength { st.session.core with
          core := stepReplica sys st.session.core.core .syncAll }
    rw [stepReplica_syncAll]
    show t ≤ st.session.dropped
      + (st.session.core.core.log.length - [].length)
    simp only [List.length_nil, Nat.sub_zero]
    exact hlog t ht
  show (fireReady { st with session := (stepSession sys st.session
        (.truncate (.snapshot (.epoch .syncAll)))) }).pending = []
      ∧ (fireReady { st with session := (stepSession sys st.session
          (.truncate (.snapshot (.epoch .syncAll)))) }).fired
          = st.fired ++ st.pending
  exact fireReady_all_ready _ happ

/-! ### Streams -/

/-- Run a whole multi-watch event list. -/
def runMultiWatch {α P : Type} (sys : GateSystem α P) :
    MultiWatchState α P -> List (MultiWatchEvent P)
      -> MultiWatchState α P
  | st, [] => st
  | st, ev :: rest => runMultiWatch sys (stepMultiWatch sys st ev) rest

/-- Any event stream preserves validity. -/
theorem runMultiWatch_valid {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (MultiWatchEvent P))
      (st : MultiWatchState α P),
    MultiWatchValid sys st ->
    MultiWatchValid sys (runMultiWatch sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
      intro st h
      exact ih _ (stepMultiWatch_valid sys st ev h)

/-- Headline: any stream keeps the primary safe, watches,
    cancels and reads interleaved with the work. -/
theorem runMultiWatch_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (MultiWatchEvent P))
      (st : MultiWatchState α P),
    MultiWatchValid sys st ->
    sys.invariant
      (runMultiWatch sys st evs).session.core.core.primary
        = true :=
  fun evs st h =>
    replicaValid_primary_invariant sys _
      (runMultiWatch_valid sys evs st h).1.1

/-- Any stream keeps the replica — the state watches track
    and reads serve — safe as well. -/
theorem runMultiWatch_replica_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (MultiWatchEvent P))
      (st : MultiWatchState α P),
    MultiWatchValid sys st ->
    sys.invariant
      (runMultiWatch sys st evs).session.core.core.replica
        = true :=
  fun evs st h =>
    replicaValid_replica_invariant sys _
      (runMultiWatch_valid sys evs st h).1.1

/-- Total watches grow by at most one per event over a
    stream: only registrations create watches. -/
theorem runMultiWatch_length_le {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (MultiWatchEvent P))
      (st : MultiWatchState α P),
    (runMultiWatch sys st evs).pending.length
        + (runMultiWatch sys st evs).fired.length
      ≤ st.pending.length + st.fired.length + evs.length := by
  intro evs
  induction evs with
  | nil =>
      intro st
      show st.pending.length + st.fired.length
        ≤ st.pending.length + st.fired.length + [].length
      simp
  | cons ev rest ih =>
      intro st
      have h1 := stepMultiWatch_length_le sys st ev
      have h2 := ih (stepMultiWatch sys st ev)
      show (runMultiWatch sys (stepMultiWatch sys st ev)
            rest).pending.length
          + (runMultiWatch sys (stepMultiWatch sys st ev)
              rest).fired.length
        ≤ st.pending.length + st.fired.length
            + (ev :: rest).length
      simp only [List.length_cons]
      omega

/-- Streams compose over concatenation. -/
theorem runMultiWatch_append {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs₁ evs₂ : List (MultiWatchEvent P))
      (st : MultiWatchState α P),
    runMultiWatch sys st (evs₁ ++ evs₂)
      = runMultiWatch sys (runMultiWatch sys st evs₁) evs₂ := by
  intro evs₁
  induction evs₁ with
  | nil => intro evs₂ st; rfl
  | cons ev rest ih =>
      intro evs₂ st
      show runMultiWatch sys (stepMultiWatch sys st ev)
          (rest ++ evs₂)
        = runMultiWatch sys
            (runMultiWatch sys (stepMultiWatch sys st ev) rest)
            evs₂
      exact ih evs₂ (stepMultiWatch sys st ev)

/-- With no watches pending, a session event is exactly the
    Phase 65 session step, fired list untouched. -/
theorem stepMultiWatch_session_of_pending_nil {α P : Type}
    (sys : GateSystem α P) (st : MultiWatchState α P)
    (ev : SessionEvent P) (h : st.pending = []) :
    stepMultiWatch sys st (.session ev)
      = { st with session := stepSession sys st.session ev } := by
  show fireReady { st with
      session := stepSession sys st.session ev } = _
  apply fireReady_eq_self_of_all_ahead
  intro t ht
  rw [h] at ht
  simp at ht

/-- Pure session work with no watches registered is exactly
    the Phase 65 session run, pending and fired untouched:
    adding multi-watches changes nothing for work that never
    registers one. -/
theorem runMultiWatch_embedSession {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (SessionEvent P))
      (st : MultiWatchState α P),
    st.pending = [] ->
    (runMultiWatch sys st (evs.map MultiWatchEvent.session)).session
        = runSession sys st.session evs
      ∧ (runMultiWatch sys st
            (evs.map MultiWatchEvent.session)).pending = []
      ∧ (runMultiWatch sys st
            (evs.map MultiWatchEvent.session)).fired
          = st.fired := by
  intro evs
  induction evs with
  | nil => intro st h; exact ⟨rfl, h, rfl⟩
  | cons ev rest ih =>
      intro st h
      simp only [List.map_cons]
      have hstep := stepMultiWatch_session_of_pending_nil
        sys st ev h
      have hpend : (stepMultiWatch sys st (.session ev)).pending
          = [] := by rw [hstep]; exact h
      have hfired : (stepMultiWatch sys st (.session ev)).fired
          = st.fired := by rw [hstep]
      have h' := ih (stepMultiWatch sys st (.session ev)) hpend
      refine ⟨?_, h'.2.1, h'.2.2.trans hfired⟩
      show (runMultiWatch sys (stepMultiWatch sys st (.session ev))
            (rest.map MultiWatchEvent.session)).session
        = runSession sys (stepSession sys st.session ev) rest
      rw [h'.1]
      rw [hstep]

/-! Concrete instance on inventory, stock 10: watches at 1, 2
    and 2 are registered (duplicates are distinct watches),
    then one watch at 2 is cancelled, leaving pending `[1, 2]`
    — registration never replaced anything. `restock 5` lands
    at absolute position 1; `syncOne` applies it (replica 15)
    and fires only the watch at 1. `sell 4` lands (primary
    11), truncation folds the restock into the base
    (`dropped` 1) and the watch at 2 survives pending.
    Registering at the already-applied position 1 fires
    immediately (second firing, ahead of the older pending
    watch at 2, which is not yet reached). `syncAll` applies
    the sale and fires the watch at 2. A session read at
    token 2 then serves 11. Final: pending `[]`, fired
    `[1, 1, 2]`, session token 2, served 1, refused 0.
    Checked by `decide`. -/

example :
    runMultiWatch inventorySystem (multiWatchInit ⟨10, 0⟩)
      [.register 1, .register 2, .register 2,
       .cancel 2,                    -- pending [1, 2]
       .session (.truncate (.snapshot
           (.epoch (.proposeAt 0 (.restock 5))))),
       .session (.truncate (.snapshot (.epoch .syncOne))),
       -- watch 1 fires here, replica 15, pending [2]
       .session (.truncate (.snapshot
           (.epoch (.proposeAt 0 (.sell 4))))),
       .session (.truncate (.truncate 0 1)),
       -- base 15, dropped 1, watch 2 still pending
       .register 1,                  -- already applied: fires now
       .session (.truncate (.snapshot (.epoch .syncAll))),
       -- watch 2 fires here, replica 11
       .session (.read 0 2)]         -- served: 11
      = ⟨⟨⟨⟨⟨15, 0⟩, ⟨11, 0⟩, [InvOp.sell 4], ⟨11, 0⟩, []⟩,
            false, false, 0⟩, 1, 2, some ⟨11, 0⟩, 1, 0⟩,
          [], [1, 1, 2]⟩ := by
  decide
