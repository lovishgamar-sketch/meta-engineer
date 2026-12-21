import SessionGate

/-! Phase 66: watch gate — exactly-once notification at an
absolute log position.

Phase 65 lets a session *poll*: a read ahead of the replica's
applied position is refused, and the client must retry until a
sync makes it servable. Phase 66 adds the dual primitive, a
*watch*: the client registers an absolute-position token once
and the gate fires it exactly once when the replica's absolute
applied position reaches it. Because positions are absolute
(Phase 65), truncation cannot lose a pending watch — it moves
entries into the base and leaves `absApplied` unchanged, so a
watch that was pending before truncation is pending after it,
at the same token (`watch_survives_truncate`).

* one pending watch at a time; registering replaces any
  pending watch (the replaced watch never fires — registering
  is the client's explicit choice, counted nowhere);
* after every event — session work or registration itself —
  the gate checks the pending watch: if the token is at or
  behind `absApplied` it fires immediately (watch cleared,
  `fired` incremented, `lastFired` recorded), otherwise it
  stays pending. A watch registered at an already-applied
  position therefore fires on registration
  (`register_ready_fires`), never waits for a future event
  that might not come;
* validity carries the two safety facts: a pending watch is
  strictly ahead of the applied position
  (`watch_pending_not_reached` — it has not been reached, so
  it must not have fired), and a fired watch's token is at or
  behind the applied position (`watch_fired_reached` — it
  never fired early). Every event preserves validity
  (`stepWatch_valid`), using Phase 65's `absApplied_mono` so a
  fired token stays reached forever;
* firing is exactly-once per registration: a step increments
  `fired` by at most one (`stepWatch_fired_le`), a step with
  no pending watch increments it by zero
  (`stepWatch_no_watch_no_fire`), and once fired the watch is
  cleared, so later syncs cannot re-fire it;
* headline: a watch at any token within the absolute log
  fires on `syncAll` (`watch_fires_after_syncAll`), and a
  pending watch survives a truncation untouched, then fires
  when the remaining suffix syncs;
* any stream preserves validity and the invariant on both
  copies, streams compose, and a stream of pure session
  events with no watch registered is exactly the Phase 65
  session run with `fired` untouched
  (`runWatch_embedSession`).

Honest scope: one watch, one session, one replica; tokens are
caller-supplied numbers, as in Phase 65. This proves the
firing rule over those numbers (never early, exactly once,
truncation-stable), not delivery of a notification over a
network, not that a replaced watch's client is told, and no
bound on when a sync will make a pending watch fire: safety,
not liveness.
-/

/-- Watch gate state: the Phase 65 session state, the pending
    watch token if any, how many watches have fired, and the
    token of the most recent firing. -/
structure WatchState (α P : Type) where
  session : SessionState α P
  watch : Option Nat
  fired : Nat
  lastFired : Option Nat
deriving DecidableEq

/-- Events: every Phase 65 session event unchanged, plus
    registering a watch at an absolute position. -/
inductive WatchEvent (P : Type) where
  | session (ev : SessionEvent P)
  | register (token : Nat)
deriving Repr, DecidableEq

/-- Fire the pending watch if the replica has applied its
    token: clear it, count it, record it. Otherwise leave the
    state exactly as it is. -/
def maybeFire {α P : Type} (st : WatchState α P) : WatchState α P :=
  match st.watch with
  | some t =>
      if t ≤ absApplied st.session then
        { st with watch := none, fired := st.fired + 1,
                  lastFired := some t }
      else st
  | none => st

/-- The watch gate, one event. Session work delegates to
    Phase 65; registration replaces any pending watch. Either
    way the pending watch is then checked against the applied
    position and fires if reached. -/
def stepWatch {α P : Type} (sys : GateSystem α P)
    (st : WatchState α P) : WatchEvent P -> WatchState α P
  | .session ev =>
      maybeFire { st with session := stepSession sys st.session ev }
  | .register token =>
      maybeFire { st with watch := some token }

/-- Validity: the session is valid, a pending watch is still
    strictly ahead of the applied position, and a fired
    watch's token has genuinely been reached. -/
def WatchValid {α P : Type} (sys : GateSystem α P)
    (st : WatchState α P) : Prop :=
  SessionValid sys st.session
    ∧ (∀ t : Nat, st.watch = some t -> absApplied st.session < t)
    ∧ (∀ t : Nat, st.lastFired = some t -> t ≤ absApplied st.session)

/-- The initial watch state for a base. -/
def watchInit {α P : Type} (base : α) : WatchState α P :=
  ⟨sessionInit base, none, 0, none⟩

/-- A fresh watch state on a safe base is valid. -/
theorem watchInit_valid {α P : Type} (sys : GateSystem α P)
    (base : α) (h : sys.invariant base = true) :
    WatchValid sys (watchInit base : WatchState α P) :=
  ⟨sessionInit_valid sys base h,
    fun _ ht => by simp [watchInit] at ht,
    fun _ ht => by simp [watchInit] at ht⟩

/-! ### The firing check -/

/-- No pending watch: the check is the identity. -/
theorem maybeFire_none {α P : Type} (st : WatchState α P)
    (h : st.watch = none) : maybeFire st = st := by
  simp [maybeFire, h]

/-- A pending watch ahead of the applied position stays
    pending, untouched. -/
theorem maybeFire_pending {α P : Type} (st : WatchState α P)
    (t : Nat) (hw : st.watch = some t)
    (h : absApplied st.session < t) : maybeFire st = st := by
  have hnot : ¬ t ≤ absApplied st.session := by omega
  simp [maybeFire, hw, hnot]

/-- A pending watch at or behind the applied position fires:
    cleared, counted, recorded, session untouched. -/
theorem maybeFire_ready {α P : Type} (st : WatchState α P)
    (t : Nat) (hw : st.watch = some t)
    (h : t ≤ absApplied st.session) :
    maybeFire st = { st with watch := none, fired := st.fired + 1,
                             lastFired := some t } := by
  simp [maybeFire, hw, h]

/-- The firing check never touches the session state. -/
theorem maybeFire_session {α P : Type} (st : WatchState α P) :
    (maybeFire st).session = st.session := by
  cases hw : st.watch with
  | none => rw [maybeFire_none st hw]
  | some t =>
      by_cases h : t ≤ absApplied st.session
      · rw [maybeFire_ready st t hw h]
      · have hlt : absApplied st.session < t := by omega
        rw [maybeFire_pending st t hw hlt]

/-- The firing check increments `fired` by at most one. -/
theorem maybeFire_fired_le {α P : Type} (st : WatchState α P) :
    st.fired ≤ (maybeFire st).fired
      ∧ (maybeFire st).fired ≤ st.fired + 1 := by
  cases hw : st.watch with
  | none => rw [maybeFire_none st hw]; exact ⟨Nat.le_refl _, by omega⟩
  | some t =>
      by_cases h : t ≤ absApplied st.session
      · rw [maybeFire_ready st t hw h]
        show st.fired ≤ st.fired + 1 ∧ st.fired + 1 ≤ st.fired + 1
        omega
      · have hlt : absApplied st.session < t := by omega
        rw [maybeFire_pending st t hw hlt]
        exact ⟨Nat.le_refl _, by omega⟩

/-- After the firing check, any watch still pending is
    strictly ahead of the applied position. -/
theorem maybeFire_pending_ahead {α P : Type}
    (st : WatchState α P) (t : Nat)
    (h : (maybeFire st).watch = some t) :
    absApplied st.session < t := by
  cases hw : st.watch with
  | none => rw [maybeFire_none st hw, hw] at h; simp at h
  | some t₀ =>
      by_cases hle : t₀ ≤ absApplied st.session
      · rw [maybeFire_ready st t₀ hw hle] at h; simp at h
      · have hlt : absApplied st.session < t₀ := by omega
        rw [maybeFire_pending st t₀ hw hlt, hw] at h
        injection h with h'
        omega

/-- After the firing check, a recorded firing was either
    already recorded or has genuinely been reached. -/
theorem maybeFire_lastFired {α P : Type} (st : WatchState α P)
    (t : Nat) (h : (maybeFire st).lastFired = some t) :
    st.lastFired = some t ∨ t ≤ absApplied st.session := by
  cases hw : st.watch with
  | none => rw [maybeFire_none st hw] at h; exact Or.inl h
  | some t₀ =>
      by_cases hle : t₀ ≤ absApplied st.session
      · rw [maybeFire_ready st t₀ hw hle] at h
        simp only [] at h
        injection h with h'
        exact Or.inr (h' ▸ hle)
      · have hlt : absApplied st.session < t₀ := by omega
        rw [maybeFire_pending st t₀ hw hlt] at h
        exact Or.inl h

/-! ### Validity and the two safety facts -/

/-- A pending watch has not been reached: it must not have
    fired yet, and on a valid state it has not. -/
theorem watch_pending_not_reached {α P : Type}
    (sys : GateSystem α P) (st : WatchState α P)
    (hvalid : WatchValid sys st) (t : Nat)
    (hw : st.watch = some t) : absApplied st.session < t :=
  hvalid.2.1 t hw

/-- A fired watch was reached: watches never fire early. -/
theorem watch_fired_reached {α P : Type}
    (sys : GateSystem α P) (st : WatchState α P)
    (hvalid : WatchValid sys st) (t : Nat)
    (hf : st.lastFired = some t) : t ≤ absApplied st.session :=
  hvalid.2.2 t hf

/-- One watch event preserves validity, whatever it is:
    session work is a Phase 65 step and `absApplied` only
    moves forward, so a fired token stays reached; the firing
    check re-establishes the pending-ahead fact. -/
theorem stepWatch_valid {α P : Type} (sys : GateSystem α P)
    (st : WatchState α P) (ev : WatchEvent P)
    (hvalid : WatchValid sys st) :
    WatchValid sys (stepWatch sys st ev) := by
  obtain ⟨hsess, _hpend, hfired⟩ := hvalid
  cases ev with
  | session ev =>
      have hstep : stepWatch sys st (.session ev)
          = maybeFire { st with
              session := stepSession sys st.session ev } := rfl
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · rw [maybeFire_session]
        exact stepSession_valid sys st.session ev hsess
      · intro t ht
        rw [maybeFire_session]
        exact maybeFire_pending_ahead _ t ht
      · intro t ht
        rw [maybeFire_session]
        rcases maybeFire_lastFired _ t ht with hold | hnew
        · exact Nat.le_trans (hfired t hold)
            (absApplied_mono sys st.session ev)
        · exact hnew
  | register token =>
      have hstep : stepWatch sys st (.register token)
          = maybeFire { st with watch := some token } := rfl
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · rw [maybeFire_session]; exact hsess
      · intro t ht
        rw [maybeFire_session]
        exact maybeFire_pending_ahead _ t ht
      · intro t ht
        rw [maybeFire_session]
        rcases maybeFire_lastFired _ t ht with hold | hnew
        · exact hfired t hold
        · exact hnew

/-- A step increments `fired` by at most one: exactly-once
    per registration starts here. -/
theorem stepWatch_fired_le {α P : Type} (sys : GateSystem α P)
    (st : WatchState α P) (ev : WatchEvent P) :
    st.fired ≤ (stepWatch sys st ev).fired
      ∧ (stepWatch sys st ev).fired ≤ st.fired + 1 := by
  cases ev with
  | session ev =>
      show st.fired ≤ (maybeFire { st with
            session := stepSession sys st.session ev }).fired
        ∧ (maybeFire { st with
            session := stepSession sys st.session ev }).fired
          ≤ st.fired + 1
      exact maybeFire_fired_le
        { st with session := stepSession sys st.session ev }
  | register token =>
      show st.fired ≤ (maybeFire { st with
            watch := some token }).fired
        ∧ (maybeFire { st with watch := some token }).fired
          ≤ st.fired + 1
      exact maybeFire_fired_le { st with watch := some token }

/-- With no watch pending, session work fires nothing. -/
theorem stepWatch_no_watch_no_fire {α P : Type}
    (sys : GateSystem α P) (st : WatchState α P)
    (ev : SessionEvent P) (h : st.watch = none) :
    (stepWatch sys st (.session ev)).fired = st.fired
      ∧ (stepWatch sys st (.session ev)).watch = none
      ∧ (stepWatch sys st (.session ev)).session
          = stepSession sys st.session ev := by
  have hstep : stepWatch sys st (.session ev)
      = { st with session := stepSession sys st.session ev } :=
    maybeFire_none _ h
  rw [hstep]
  exact ⟨rfl, h, rfl⟩

/-! ### Registration outcomes -/

/-- Registering at an already-applied position fires on the
    spot: the client never waits for a future event. -/
theorem register_ready_fires {α P : Type} (sys : GateSystem α P)
    (st : WatchState α P) (token : Nat)
    (h : token ≤ absApplied st.session) :
    stepWatch sys st (.register token)
      = { st with watch := none, fired := st.fired + 1,
                  lastFired := some token } := by
  show maybeFire { st with watch := some token } = _
  rw [maybeFire_ready { st with watch := some token } token rfl h]

/-- Registering ahead of the applied position leaves the
    watch pending and counts nothing. -/
theorem register_pending {α P : Type} (sys : GateSystem α P)
    (st : WatchState α P) (token : Nat)
    (h : absApplied st.session < token) :
    stepWatch sys st (.register token)
      = { st with watch := some token } := by
  show maybeFire { st with watch := some token } = _
  rw [maybeFire_pending { st with watch := some token } token rfl h]

/-! ### Headlines -/

/-- Headline: truncation cannot lose a pending watch. The
    absolute applied position does not move under truncation
    (Phase 65), so a watch pending before it is pending after
    it, at the same token, with nothing fired. -/
theorem watch_survives_truncate {α P : Type}
    (sys : GateSystem α P) (st : WatchState α P)
    (t e n : Nat) (hw : st.watch = some t)
    (h : absApplied st.session < t) :
    (stepWatch sys st
        (.session (.truncate (.truncate e n)))).watch = some t
      ∧ (stepWatch sys st
          (.session (.truncate (.truncate e n)))).fired
          = st.fired := by
  have happ : absApplied (stepSession sys st.session
        (.truncate (.truncate e n))) = absApplied st.session :=
    absApplied_truncate_eq sys st.session e n
  have hstep : stepWatch sys st
        (.session (.truncate (.truncate e n)))
      = { st with session := (stepSession sys st.session
            (.truncate (.truncate e n))) } :=
    maybeFire_pending _ t hw (happ ▸ h)
  rw [hstep]
  exact ⟨hw, rfl⟩

/-- Headline: a watch at any token within the absolute log
    fires on `syncAll` — cleared, counted once, recorded. -/
theorem watch_fires_after_syncAll {α P : Type}
    (sys : GateSystem α P) (st : WatchState α P) (t : Nat)
    (hw : st.watch = some t) (hlog : t ≤ absLog st.session) :
    (stepWatch sys st
        (.session (.truncate (.snapshot (.epoch .syncAll))))).watch
        = none
      ∧ (stepWatch sys st
          (.session (.truncate (.snapshot (.epoch .syncAll))))).fired
          = st.fired + 1
      ∧ (stepWatch sys st
          (.session (.truncate (.snapshot (.epoch .syncAll))))).lastFired
          = some t := by
  have happ : t ≤ absApplied (stepSession sys st.session
        (.truncate (.snapshot (.epoch .syncAll)))) := by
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
    exact hlog
  have hstep := maybeFire_ready
    { st with session := (stepSession sys st.session
        (.truncate (.snapshot (.epoch .syncAll)))) } t hw happ
  show (maybeFire { st with session := (stepSession sys st.session
        (.truncate (.snapshot (.epoch .syncAll)))) }).watch = none
    ∧ (maybeFire { st with session := (stepSession sys st.session
        (.truncate (.snapshot (.epoch .syncAll)))) }).fired
        = st.fired + 1
    ∧ (maybeFire { st with session := (stepSession sys st.session
        (.truncate (.snapshot (.epoch .syncAll)))) }).lastFired
        = some t
  rw [hstep]
  exact ⟨rfl, rfl, rfl⟩

/-! ### Streams -/

/-- Run a whole watch event list. -/
def runWatch {α P : Type} (sys : GateSystem α P) :
    WatchState α P -> List (WatchEvent P) -> WatchState α P
  | st, [] => st
  | st, ev :: rest => runWatch sys (stepWatch sys st ev) rest

/-- Any event stream preserves validity. -/
theorem runWatch_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (WatchEvent P)) (st : WatchState α P),
    WatchValid sys st -> WatchValid sys (runWatch sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
      intro st h
      exact ih _ (stepWatch_valid sys st ev h)

/-- Headline: any stream keeps the primary safe, watches and
    reads interleaved with the work. -/
theorem runWatch_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (WatchEvent P)) (st : WatchState α P),
    WatchValid sys st ->
    sys.invariant
      (runWatch sys st evs).session.core.core.primary = true :=
  fun evs st h =>
    replicaValid_primary_invariant sys _
      (runWatch_valid sys evs st h).1.1

/-- Any stream keeps the replica — the state watches track
    and reads serve — safe as well. -/
theorem runWatch_replica_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (WatchEvent P)) (st : WatchState α P),
    WatchValid sys st ->
    sys.invariant
      (runWatch sys st evs).session.core.core.replica = true :=
  fun evs st h =>
    replicaValid_replica_invariant sys _
      (runWatch_valid sys evs st h).1.1

/-- `fired` never decreases over a stream, and grows by at
    most one per event. -/
theorem runWatch_fired_le {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (WatchEvent P)) (st : WatchState α P),
    st.fired ≤ (runWatch sys st evs).fired
      ∧ (runWatch sys st evs).fired ≤ st.fired + evs.length := by
  intro evs
  induction evs with
  | nil => intro st; exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  | cons ev rest ih =>
      intro st
      have h1 := stepWatch_fired_le sys st ev
      have h2 := ih (stepWatch sys st ev)
      show st.fired ≤ (runWatch sys (stepWatch sys st ev) rest).fired
          ∧ (runWatch sys (stepWatch sys st ev) rest).fired
            ≤ st.fired + (ev :: rest).length
      simp only [List.length_cons]
      omega

/-- Streams compose over concatenation. -/
theorem runWatch_append {α P : Type} (sys : GateSystem α P) :
    ∀ (evs₁ evs₂ : List (WatchEvent P)) (st : WatchState α P),
    runWatch sys st (evs₁ ++ evs₂)
      = runWatch sys (runWatch sys st evs₁) evs₂ := by
  intro evs₁
  induction evs₁ with
  | nil => intro evs₂ st; rfl
  | cons ev rest ih =>
      intro evs₂ st
      show runWatch sys (stepWatch sys st ev) (rest ++ evs₂)
        = runWatch sys (runWatch sys (stepWatch sys st ev) rest) evs₂
      exact ih evs₂ (stepWatch sys st ev)

/-- Pure session work with no watch registered is exactly the
    Phase 65 session run, `fired` and `lastFired` untouched:
    adding watches changes nothing for work that never
    registers one. -/
theorem runWatch_embedSession {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (SessionEvent P)) (st : WatchState α P),
    st.watch = none ->
    (runWatch sys st (evs.map WatchEvent.session)).session
        = runSession sys st.session evs
      ∧ (runWatch sys st (evs.map WatchEvent.session)).watch = none
      ∧ (runWatch sys st (evs.map WatchEvent.session)).fired
          = st.fired
      ∧ (runWatch sys st (evs.map WatchEvent.session)).lastFired
          = st.lastFired := by
  intro evs
  induction evs with
  | nil => intro st h; exact ⟨rfl, h, rfl, rfl⟩
  | cons ev rest ih =>
      intro st h
      simp only [List.map_cons]
      have hstep := stepWatch_no_watch_no_fire sys st ev h
      have h' := ih (stepWatch sys st (.session ev)) hstep.2.1
      have hlast : (stepWatch sys st (.session ev)).lastFired
          = st.lastFired := by
        have := stepWatch_no_watch_no_fire sys st ev h
        show (maybeFire { st with
            session := stepSession sys st.session ev }).lastFired
          = st.lastFired
        rw [maybeFire_none _
          (show ({ st with session := stepSession sys st.session ev }
            : WatchState α P).watch = none from h)]
      refine ⟨?_, h'.2.1, ?_, h'.2.2.2.trans hlast⟩
      · show (runWatch sys (stepWatch sys st (.session ev))
            (rest.map WatchEvent.session)).session
          = runSession sys (stepSession sys st.session ev) rest
        rw [h'.1, hstep.2.2]
      · show (runWatch sys (stepWatch sys st (.session ev))
            (rest.map WatchEvent.session)).fired = st.fired
        rw [h'.2.2.1, hstep.1]

/-! Concrete instance on inventory, stock 10: `restock 5`
    lands at absolute position 1; a watch at 1 registered
    before any sync stays pending, then fires on `syncOne`
    (replica 15). A watch at 2 is registered, `sell 4` lands
    (primary 11, not yet applied), truncation folds the
    restock into the base (`dropped` 1) and the watch at 2
    survives pending; `syncAll` applies the sale and fires
    it. Registering at the already-applied position 1 fires
    immediately (third firing). A session read at token 2
    then serves 11. Final: no pending watch, fired 3,
    lastFired 1, session token 2, served 1, refused 0.
    Checked by `decide`. -/

example :
    runWatch inventorySystem (watchInit ⟨10, 0⟩)
      [.session (.truncate (.snapshot
          (.epoch (.proposeAt 0 (.restock 5))))),
       .register 1,                  -- pending: applied 0
       .session (.truncate (.snapshot (.epoch .syncOne))),
       -- watch 1 fires here, replica 15
       .register 2,                  -- pending: applied 1
       .session (.truncate (.snapshot
          (.epoch (.proposeAt 0 (.sell 4))))),
       .session (.truncate (.truncate 0 1)),
       -- base 15, dropped 1, watch 2 still pending
       .session (.truncate (.snapshot (.epoch .syncAll))),
       -- watch 2 fires here, replica 11
       .register 1,                  -- already applied: fires now
       .session (.read 0 2)]         -- served: 11
      = ⟨⟨⟨⟨⟨15, 0⟩, ⟨11, 0⟩, [InvOp.sell 4], ⟨11, 0⟩, []⟩,
            false, false, 0⟩, 1, 2, some ⟨11, 0⟩, 1, 0⟩,
          none, 3, some 1⟩ := by
  decide
