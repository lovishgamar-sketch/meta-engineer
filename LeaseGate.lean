import RollbackGate

/-! Phase 54: lease gate — one writer at a time, with expiry.

The ensemble phases let many proposers submit work and prove the
gate keeps every interleaving safe, but safety is not the only
coordination problem: two agents editing the same state in
alternation can each pass the invariant while undoing each
other's intent. Real multi-agent workflows therefore take a
lease — one holder writes, everyone else waits — and the lease
must expire, or a crashed holder blocks the state forever.

This phase puts that lease inside the gate:

* the holder is a single `Option Nat`, so two holders at once
  is unrepresentable, not merely checked for;
* acquiring a held lease is a total no-op
  (`stepLease_acquire_held`), a zero-duration acquire grants
  nothing (`stepLease_acquire_zero`), and the current holder
  may renew (`stepLease_acquire_renew`);
* only the holder's proposals are even considered — a
  non-holder's proposal is inert however safe
  (`stepLease_nonholder`), for a whole stream
  (`runLease_nonholder_stream`), and an expired lease
  (`ttl = 0`) admits nothing (`stepLease_expired`);
* holding the lease does not override the invariant
  (`stepLease_rejects_unsafe`), and a rejection does not cost
  the holder its lease — the whole state, lease included, is
  unchanged, so one bad proposal cannot be used to steal or
  drop someone else's lease;
* `tick` is the logical clock: it decrements the remaining
  time and clears the holder at expiry, so ticking `ttl` times
  always frees the lease (`runLease_ticks_expire`) and another
  agent can then acquire it (`stepLease_expire_then_acquire`)
  — expiry is a theorem about the tick stream, not a hope
  about wall-clock timers;
* a holder's proposal stream is exactly the plain Phase 29
  gate on state (`runLease_holder_eq_runGated`), any event
  stream preserves the invariant (`runLease_preserves`) and
  the lease-validity property "a held lease has time left"
  (`runLease_valid`), and streams compose over concatenation
  (`runLease_append` — a checkpoint must carry holder and ttl,
  or resume would silently hand the state to a second writer).

Honest scope: holder ids are caller-supplied numbers, as in
Phases 43/44/49 — this proves the lease rule over those
numbers, not that a proposer really is the agent it names (no
unforgeable tokens or identity binding), and who may send
`acquire`/`release`/`tick` is the caller's authorisation
problem. `tick` is a logical step in the event stream, not
wall-clock time: if nobody sends ticks, a lease never expires
in this model, and no liveness or fairness claim is made — a
holder that keeps renewing can starve the others, which the
gate permits by design. Exclusivity is over modelled state
writes only; side effects outside the model are not leased.
-/

/-- Lease state: the current state, the single holder (if any),
    and the ticks remaining before the lease expires. -/
structure LeaseState (α : Type) where
  current : α
  holder : Option Nat
  ttl : Nat
deriving DecidableEq

/-- Events of the lease gate: acquire (or renew) a lease for a
    duration, release it, propose a change as some agent, or
    advance the logical clock by one tick. -/
inductive LeaseEvent (P : Type) where
  | acquire (id : Nat) (duration : Nat)
  | release (id : Nat)
  | propose (id : Nat) (proposal : P)
  | tick
deriving DecidableEq

/-- A lease state is valid when a held lease still has time
    left. Acquire refuses zero durations and tick clears the
    holder at expiry, so validity is preserved by every event
    (`stepLease_valid`); an initially invalid state (holder
    with `ttl = 0`) admits no proposals and is cleared by the
    first tick. -/
def LeaseValid {α : Type} (st : LeaseState α) : Prop :=
  ∀ id, st.holder = some id -> 0 < st.ttl

/-- The lease gate, one step. Acquire succeeds only when the
    lease is free or already held by the acquirer (renewal),
    and only for a positive duration. Only the holder's
    proposals are considered, and they still must pass the
    invariant. Tick decrements the remaining time, clearing
    the holder when it runs out. -/
def stepLease {α P : Type} (sys : GateSystem α P)
    (st : LeaseState α) : LeaseEvent P -> LeaseState α
  | .acquire id duration =>
      if duration = 0 then st
      else if st.holder = none ∨ st.holder = some id then
        ⟨st.current, some id, duration⟩
      else st
  | .release id =>
      if st.holder = some id then ⟨st.current, none, 0⟩ else st
  | .propose id p =>
      if st.holder = some id ∧ 0 < st.ttl then
        if sys.invariant (sys.step st.current p) then
          ⟨sys.step st.current p, st.holder, st.ttl⟩
        else st
      else st
  | .tick =>
      if st.ttl ≤ 1 then ⟨st.current, none, 0⟩
      else ⟨st.current, st.holder, st.ttl - 1⟩

/-- Acquiring a free lease for a positive duration grants it. -/
theorem stepLease_acquire_free {α P : Type}
    (sys : GateSystem α P) (s : α) (ttl id duration : Nat)
    (hdur : duration ≠ 0) :
    stepLease sys ⟨s, none, ttl⟩ (.acquire id duration)
      = ⟨s, some id, duration⟩ := by
  simp [stepLease, hdur]

/-- The current holder may renew: acquiring its own lease
    resets the remaining time. -/
theorem stepLease_acquire_renew {α P : Type}
    (sys : GateSystem α P) (s : α) (ttl id duration : Nat)
    (hdur : duration ≠ 0) :
    stepLease sys ⟨s, some id, ttl⟩ (.acquire id duration)
      = ⟨s, some id, duration⟩ := by
  simp [stepLease, hdur]

/-- Acquiring someone else's lease changes nothing: the holder
    cannot be displaced before expiry or release, however long
    a duration the contender asks for. -/
theorem stepLease_acquire_held {α P : Type}
    (sys : GateSystem α P) (s : α) (ttl holderId id duration : Nat)
    (hne : holderId ≠ id) :
    stepLease sys ⟨s, some holderId, ttl⟩ (.acquire id duration)
      = ⟨s, some holderId, ttl⟩ := by
  by_cases hdur : duration = 0
  · simp [stepLease, hdur]
  · simp [stepLease, hdur, hne]

/-- A zero-duration acquire grants nothing, even on a free
    lease: there is no instant in which the acquirer holds it. -/
theorem stepLease_acquire_zero {α P : Type}
    (sys : GateSystem α P) (st : LeaseState α) (id : Nat) :
    stepLease sys st (.acquire id 0) = st := by
  simp [stepLease]

/-- The holder releasing clears the lease immediately. -/
theorem stepLease_release_holder {α P : Type}
    (sys : GateSystem α P) (s : α) (ttl id : Nat) :
    stepLease sys ⟨s, some id, ttl⟩ (.release id)
      = ⟨s, none, 0⟩ := by
  simp [stepLease]

/-- A non-holder cannot release someone else's lease. -/
theorem stepLease_release_nonholder {α P : Type}
    (sys : GateSystem α P) (st : LeaseState α) (id : Nat)
    (h : st.holder ≠ some id) :
    stepLease sys st (.release id) = st := by
  simp [stepLease, h]

/-- A non-holder's proposal is a total no-op, however safe it
    would have been: exclusivity is checked before safety. -/
theorem stepLease_nonholder {α P : Type}
    (sys : GateSystem α P) (st : LeaseState α) (id : Nat)
    (p : P) (h : st.holder ≠ some id) :
    stepLease sys st (.propose id p) = st := by
  simp [stepLease, h]

/-- While agent `holderId` holds the lease, every other agent's
    proposal is inert — at most one writer, by construction. -/
theorem stepLease_other_holder_inert {α P : Type}
    (sys : GateSystem α P) (s : α) (ttl holderId id : Nat)
    (p : P) (hne : holderId ≠ id) :
    stepLease sys ⟨s, some holderId, ttl⟩ (.propose id p)
      = ⟨s, some holderId, ttl⟩ :=
  stepLease_nonholder sys _ id p (by simp [hne])

/-- An expired lease admits nothing, not even from its former
    holder: `ttl = 0` means the writing window has closed. -/
theorem stepLease_expired {α P : Type}
    (sys : GateSystem α P) (s : α) (holder : Option Nat)
    (id : Nat) (p : P) :
    stepLease sys ⟨s, holder, 0⟩ (.propose id p)
      = ⟨s, holder, 0⟩ := by
  simp [stepLease]

/-- The holder's safe proposal lands verbatim; proposing does
    not consume the lease or its remaining time — only ticks
    do. -/
theorem stepLease_accepts {α P : Type}
    (sys : GateSystem α P) (s : α) (ttl id : Nat) (p : P)
    (httl : 0 < ttl)
    (hsafe : sys.invariant (sys.step s p) = true) :
    stepLease sys ⟨s, some id, ttl⟩ (.propose id p)
      = ⟨sys.step s p, some id, ttl⟩ := by
  simp [stepLease, httl, hsafe]

/-- The holder's unsafe proposal is refused whole, and the
    refusal costs it nothing: state, holder and ttl are all
    unchanged, so a bad proposal neither breaks safety nor
    drops the lease for a contender to grab. -/
theorem stepLease_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (s : α) (ttl id : Nat) (p : P)
    (httl : 0 < ttl)
    (hunsafe : sys.invariant (sys.step s p) = false) :
    stepLease sys ⟨s, some id, ttl⟩ (.propose id p)
      = ⟨s, some id, ttl⟩ := by
  simp [stepLease, httl, hunsafe]

/-- A tick with at most one unit left expires the lease: the
    holder is cleared, not left holding an empty window. -/
theorem stepLease_tick_expires {α P : Type}
    (sys : GateSystem α P) (s : α) (holder : Option Nat)
    (ttl : Nat) (h : ttl ≤ 1) :
    stepLease sys ⟨s, holder, ttl⟩ .tick = ⟨s, none, 0⟩ := by
  simp [stepLease, h]

/-- A tick with time to spare decrements the remaining time by
    exactly one and keeps the holder. -/
theorem stepLease_tick_decrements {α P : Type}
    (sys : GateSystem α P) (s : α) (holder : Option Nat)
    (ttl : Nat) (h : 1 < ttl) :
    stepLease sys ⟨s, holder, ttl⟩ .tick
      = ⟨s, holder, ttl - 1⟩ := by
  simp [stepLease, Nat.not_le.mpr h]

/-- Expiry really does free the state: after the final tick,
    another agent's acquire succeeds. A crashed holder blocks
    writers for at most its remaining ticks, never forever —
    provided ticks keep arriving (see the honest scope). -/
theorem stepLease_expire_then_acquire {α P : Type}
    (sys : GateSystem α P) (s : α) (holderId id duration : Nat)
    (hdur : duration ≠ 0) :
    stepLease sys
        (stepLease sys ⟨s, some holderId, 1⟩ .tick)
        (.acquire id duration)
      = ⟨s, some id, duration⟩ := by
  rw [stepLease_tick_expires sys s (some holderId) 1 (by omega)]
  exact stepLease_acquire_free sys s 0 id duration hdur

/-- One lease step preserves validity: acquire only grants
    positive durations, tick either clears the holder or
    leaves at least one unit, and proposals/release never
    create a holder. -/
theorem stepLease_valid {α P : Type}
    (sys : GateSystem α P) (st : LeaseState α)
    (e : LeaseEvent P) (hv : LeaseValid st) :
    LeaseValid (stepLease sys st e) := by
  obtain ⟨s, holder, ttl⟩ := st
  cases e with
  | acquire id duration =>
      by_cases hdur : duration = 0
      · subst hdur; rw [stepLease_acquire_zero]; exact hv
      · by_cases hfree : holder = none ∨ holder = some id
        · have : stepLease sys ⟨s, holder, ttl⟩
              (.acquire id duration)
              = ⟨s, some id, duration⟩ := by
            simp [stepLease, hdur, hfree]
          rw [this]
          intro j hj
          exact Nat.pos_of_ne_zero hdur
        · have : stepLease sys ⟨s, holder, ttl⟩
              (.acquire id duration) = ⟨s, holder, ttl⟩ := by
            simp [stepLease, hdur, hfree]
          rw [this]; exact hv
  | release id =>
      by_cases h : holder = some id
      · have : stepLease sys ⟨s, holder, ttl⟩ (.release id)
            = ⟨s, none, 0⟩ := by simp [stepLease, h]
        rw [this]; intro j hj; simp at hj
      · rw [stepLease_release_nonholder sys ⟨s, holder, ttl⟩ id h]
        exact hv
  | propose id p =>
      by_cases h : holder = some id ∧ 0 < ttl
      · by_cases hsafe : sys.invariant (sys.step s p) = true
        · have : stepLease sys ⟨s, holder, ttl⟩ (.propose id p)
              = ⟨sys.step s p, holder, ttl⟩ := by
            simp [stepLease, h, hsafe]
          rw [this]; exact hv
        · have : stepLease sys ⟨s, holder, ttl⟩ (.propose id p)
              = ⟨s, holder, ttl⟩ := by
            simp [stepLease, h, hsafe]
          rw [this]; exact hv
      · have : stepLease sys ⟨s, holder, ttl⟩ (.propose id p)
            = ⟨s, holder, ttl⟩ := by
          simp [stepLease, h]
        rw [this]; exact hv
  | tick =>
      by_cases h : ttl ≤ 1
      · rw [stepLease_tick_expires sys s holder ttl h]
        intro j hj; simp at hj
      · rw [stepLease_tick_decrements sys s holder ttl
            (Nat.lt_of_not_le h)]
        intro j hj
        show 0 < ttl - 1
        omega

/-- One lease step never breaks the invariant: only the
    holder's invariant-safe proposals change the state. -/
theorem stepLease_preserves {α P : Type}
    (sys : GateSystem α P) (st : LeaseState α)
    (e : LeaseEvent P) (h : sys.invariant st.current = true) :
    sys.invariant (stepLease sys st e).current = true := by
  obtain ⟨s, holder, ttl⟩ := st
  cases e with
  | acquire id duration =>
      by_cases hdur : duration = 0
      · subst hdur; rw [stepLease_acquire_zero]; exact h
      · by_cases hfree : holder = none ∨ holder = some id
        · have : stepLease sys ⟨s, holder, ttl⟩
              (.acquire id duration)
              = ⟨s, some id, duration⟩ := by
            simp [stepLease, hdur, hfree]
          rw [this]; exact h
        · have : stepLease sys ⟨s, holder, ttl⟩
              (.acquire id duration) = ⟨s, holder, ttl⟩ := by
            simp [stepLease, hdur, hfree]
          rw [this]; exact h
  | release id =>
      by_cases hr : holder = some id
      · have : stepLease sys ⟨s, holder, ttl⟩ (.release id)
            = ⟨s, none, 0⟩ := by simp [stepLease, hr]
        rw [this]; exact h
      · rw [stepLease_release_nonholder sys ⟨s, holder, ttl⟩ id hr]
        exact h
  | propose id p =>
      by_cases hp : holder = some id ∧ 0 < ttl
      · by_cases hsafe : sys.invariant (sys.step s p) = true
        · have : stepLease sys ⟨s, holder, ttl⟩ (.propose id p)
              = ⟨sys.step s p, holder, ttl⟩ := by
            simp [stepLease, hp, hsafe]
          rw [this]; exact hsafe
        · have : stepLease sys ⟨s, holder, ttl⟩ (.propose id p)
              = ⟨s, holder, ttl⟩ := by
            simp [stepLease, hp, hsafe]
          rw [this]; exact h
      · have : stepLease sys ⟨s, holder, ttl⟩ (.propose id p)
            = ⟨s, holder, ttl⟩ := by
          simp [stepLease, hp]
        rw [this]; exact h
  | tick =>
      by_cases ht : ttl ≤ 1
      · rw [stepLease_tick_expires sys s holder ttl ht]; exact h
      · rw [stepLease_tick_decrements sys s holder ttl
            (Nat.lt_of_not_le ht)]
        exact h

/-- Run a whole event list through the lease gate, threading
    the lease state. -/
def runLease {α P : Type} (sys : GateSystem α P) :
    LeaseState α -> List (LeaseEvent P) -> LeaseState α
  | st, [] => st
  | st, e :: rest => runLease sys (stepLease sys st e) rest

/-- Headline: ANY event stream — acquires, releases, proposals
    from any agents, ticks in any order — preserves the
    invariant. -/
theorem runLease_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (es : List (LeaseEvent P)) (st : LeaseState α),
    sys.invariant st.current = true ->
    sys.invariant (runLease sys st es).current = true := by
  intro es
  induction es with
  | nil => intro st h; exact h
  | cons e rest ih =>
      intro st h
      show sys.invariant
        (runLease sys (stepLease sys st e) rest).current = true
      exact ih _ (stepLease_preserves sys st e h)

/-- Validity is preserved by any stream: a lease that starts
    valid never reaches a state where a holder has no time
    left yet still counts as holding. -/
theorem runLease_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (es : List (LeaseEvent P)) (st : LeaseState α),
    LeaseValid st -> LeaseValid (runLease sys st es) := by
  intro es
  induction es with
  | nil => intro st hv; exact hv
  | cons e rest ih =>
      intro st hv
      show LeaseValid (runLease sys (stepLease sys st e) rest)
      exact ih _ (stepLease_valid sys st e hv)

/-- Ticking a lease's whole remaining time frees it: after
    `ttl` ticks the holder is cleared, the clock is at zero,
    and the state itself is untouched. Expiry needs no
    cooperation from the holder. -/
theorem runLease_ticks_expire {α P : Type}
    (sys : GateSystem α P) :
    ∀ (n : Nat) (s : α) (holder : Option Nat),
    runLease sys ⟨s, holder, n + 1⟩
        (List.replicate (n + 1) LeaseEvent.tick)
      = ⟨s, none, 0⟩ := by
  intro n
  induction n with
  | zero =>
      intro s holder
      show stepLease sys ⟨s, holder, 1⟩ .tick = ⟨s, none, 0⟩
      exact stepLease_tick_expires sys s holder 1 (by omega)
  | succ n ih =>
      intro s holder
      show runLease sys
          (stepLease sys ⟨s, holder, n + 2⟩ .tick)
          (List.replicate (n + 1) LeaseEvent.tick)
        = ⟨s, none, 0⟩
      rw [stepLease_tick_decrements sys s holder (n + 2)
            (by omega)]
      have httl : n + 2 - 1 = n + 1 := by omega
      rw [httl]
      exact ih s holder

/-- A non-holder's whole proposal stream changes nothing at
    any length: waiting agents cannot wear the state down by
    volume, and their proposals do not tick the lease either. -/
theorem runLease_nonholder_stream {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (st : LeaseState α) (id : Nat),
    st.holder ≠ some id ->
    runLease sys st (ps.map (LeaseEvent.propose id)) = st := by
  intro ps
  induction ps with
  | nil => intro st id _; rfl
  | cons p rest ih =>
      intro st id h
      show runLease sys (stepLease sys st (.propose id p))
          (rest.map (LeaseEvent.propose id)) = st
      rw [stepLease_nonholder sys st id p h]
      exact ih st id h

/-- The plain Phase 29 gate is the special case of a holder
    writing under a live lease: its proposal stream lands on
    exactly the gated run's state. The lease costs the holder
    nothing and adds exclusivity around it. -/
theorem runLease_holder_eq_runGated {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α) (id ttl : Nat), 0 < ttl ->
    (runLease sys ⟨s, some id, ttl⟩
      (ps.map (LeaseEvent.propose id))).current
      = runGated sys s ps := by
  intro ps
  induction ps with
  | nil => intro s id ttl _; rfl
  | cons p rest ih =>
      intro s id ttl httl
      show (runLease sys
          (stepLease sys ⟨s, some id, ttl⟩ (.propose id p))
          (rest.map (LeaseEvent.propose id))).current
        = runGated sys (stepGated sys s p) rest
      by_cases hsafe : sys.invariant (sys.step s p) = true
      · rw [stepLease_accepts sys s ttl id p httl hsafe,
          stepGated_accepts_safe sys s p hsafe]
        exact ih (sys.step s p) id ttl httl
      · have hfalse : sys.invariant (sys.step s p) = false := by
          simpa [Bool.not_eq_true] using hsafe
        rw [stepLease_rejects_unsafe sys s ttl id p httl hfalse,
          stepGated_rejects_unsafe sys s p hfalse]
        exact ih s id ttl httl

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint carries holder and ttl, so resuming cannot
    silently hand the state to a second writer or revive an
    expired lease. -/
theorem runLease_append {α P : Type} (sys : GateSystem α P) :
    ∀ (es₁ es₂ : List (LeaseEvent P)) (st : LeaseState α),
    runLease sys st (es₁ ++ es₂)
      = runLease sys (runLease sys st es₁) es₂ := by
  intro es₁
  induction es₁ with
  | nil => intro es₂ st; rfl
  | cons e rest ih =>
      intro es₂ st
      show runLease sys (stepLease sys st e) (rest ++ es₂)
        = runLease sys (runLease sys (stepLease sys st e) rest) es₂
      exact ih es₂ (stepLease sys st e)

/-! Concrete instance on the Phase 29 inventory domain, stock
    10: agent 1 leases for 2 ticks; agent 2's sale is inert
    while 1 holds, 1's sale of 4 lands, 1's oversell is
    refused without dropping the lease, two ticks expire it
    (2's sale in between is still inert), agent 2 then
    acquires, 1's sale is now the inert one, 2 sells the
    remaining 6, 1 cannot release 2's lease, and 2 releases.
    Ends at stock 0 with no holder, checked by `decide`. -/

example :
    runLease inventorySystem ⟨⟨10, 0⟩, none, 0⟩
      [.acquire 1 2,                    -- agent 1 holds, ttl 2
       .propose 2 (InvOp.sell 4),       -- non-holder: inert
       .propose 1 (InvOp.sell 4),       -- lands, stock 6
       .propose 1 (InvOp.sell 999),     -- refused, lease kept
       .tick,                           -- ttl 1
       .propose 2 (InvOp.sell 1),       -- still non-holder
       .tick,                           -- expired, holder cleared
       .acquire 2 1,                    -- agent 2 holds now
       .propose 1 (InvOp.sell 1),       -- former holder: inert
       .propose 2 (InvOp.sell 6),       -- lands, stock 0
       .release 1,                      -- cannot release 2's lease
       .release 2]                      -- holder releases
      = ⟨⟨0, 0⟩, none, 0⟩ := by decide

/-- A zero-duration acquire grants nothing, and a contender
    cannot displace a live holder: agent 1's empty lease lets
    no sale through, then its real lease blocks agent 2's
    acquire and sale while its own sale of 10 lands. -/
example :
    runLease inventorySystem ⟨⟨10, 0⟩, none, 0⟩
      [.acquire 1 0,                    -- grants nothing
       .propose 1 (InvOp.sell 4),       -- inert, stock 10
       .acquire 1 1,                    -- agent 1 holds, ttl 1
       .acquire 2 5,                    -- held: contender refused
       .propose 2 (InvOp.sell 4),       -- non-holder: inert
       .propose 1 (InvOp.sell 10)]      -- lands, stock 0
      = ⟨⟨0, 0⟩, some 1, 1⟩ := by decide
