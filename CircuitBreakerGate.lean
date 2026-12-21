import RateLimitGate

/-! Phase 51: circuit-breaker gate — failure-count trip and cooldown
inside the gate.

Every earlier gate judges each proposal in isolation (or against a
budget, clock, nonce set, ...). None reacts to a *pattern* of
failure: a proposer that keeps submitting invariant-breaking work
is evaluated, and rejected, one proposal at a time forever, and
safe work interleaved with the failures still lands. This phase
adds the classic circuit breaker:

* while closed, safe work lands and resets the consecutive-failure
  count to zero (`stepBreaker_accepts`);
* unsafe work is refused and increments the count
  (`stepBreaker_counts_failure`); when the count reaches
  `threshold` the breaker trips open for `cooldownPeriod` steps
  (`stepBreaker_trips`);
* while open, every proposal is inert — safe or not — and the
  cooldown counts down by exactly one per step
  (`stepBreaker_open`); a stream no longer than the remaining
  cooldown changes nothing at all (`runBreaker_open_stream_inert`);
* after the cooldown expires the next proposal is a trial: success
  closes the breaker and resets the count, but a single failure
  re-trips it immediately, because the failure count is left at
  the threshold while open (`stepBreaker_trial_failure_retrips`);
* with `cooldownPeriod = 0` the breaker never actually opens, so
  on state this is exactly the Phase 29 gate
  (`runBreaker_zero_cooldown_eq_runGated`) — the breaker only ever
  *delays* work after repeated failure, it never changes what
  closed-gate work does;
* any stream preserves the invariant (`runBreaker_preserves`), the
  failure count never exceeds the threshold
  (`runBreaker_failures_le`), and streams compose over
  concatenation (`runBreaker_append` — the checkpoint carries the
  breaker state, so resuming cannot reset a tripped breaker).

Honest scope: "failure" here means exactly "the proposal would
break the invariant" — the only failure signal the frozen root of
trust can see. Slow-but-safe work, semantically wrong-but-safe
work, and failures of external dependencies are invisible to this
breaker. `threshold` and `cooldownPeriod` are caller-supplied
numbers and the cooldown counts proposals, a logical tick, not
wall-clock time. Work refused while open is refused, not queued,
so no eventual-service (liveness) claim is made, and one breaker's
state says nothing about other proposers sharing the gate — a
per-proposer breaker would need the Phase 43/44 identity discipline
composed in, which this phase does not claim.
-/

/-- Breaker state: consecutive invariant-breaking proposals seen
    while closed, and cooldown steps remaining while open. On a
    trip the failure count is left at the threshold, so the first
    post-cooldown trial failure re-trips immediately. -/
structure BreakerState where
  failures : Nat
  cooldown : Nat
deriving Repr, DecidableEq

/-- The circuit-breaker gate, one step. Open (cooldown remaining):
    the proposal is inert and the cooldown decrements. Closed:
    safe work lands and resets the failure count; unsafe work is
    refused, increments the count, and trips the breaker when the
    count reaches `threshold`. -/
def stepBreaker {α P : Type} (sys : GateSystem α P)
    (threshold cooldownPeriod : Nat) (bs : BreakerState)
    (s : α) (p : P) : BreakerState × α :=
  if 0 < bs.cooldown then
    (⟨bs.failures, bs.cooldown - 1⟩, s)
  else if sys.invariant (sys.step s p) then
    (⟨0, 0⟩, sys.step s p)
  else if threshold <= bs.failures + 1 then
    (⟨threshold, cooldownPeriod⟩, s)
  else
    (⟨bs.failures + 1, 0⟩, s)

/-- While open, every proposal is inert however safe it would have
    been, and the cooldown counts down by exactly one: waiting
    work cannot sneak through, and the cooldown cannot be frozen
    by submitting proposals. -/
theorem stepBreaker_open {α P : Type} (sys : GateSystem α P)
    (threshold cooldownPeriod : Nat) (bs : BreakerState)
    (s : α) (p : P) (hopen : 0 < bs.cooldown) :
    stepBreaker sys threshold cooldownPeriod bs s p
      = (⟨bs.failures, bs.cooldown - 1⟩, s) := by
  simp [stepBreaker, hopen]

/-- Closed and safe: the proposal lands verbatim and the
    consecutive-failure count resets to zero, so isolated failures
    separated by successes never accumulate into a trip. -/
theorem stepBreaker_accepts {α P : Type} (sys : GateSystem α P)
    (threshold cooldownPeriod : Nat) (bs : BreakerState)
    (s : α) (p : P) (hclosed : bs.cooldown = 0)
    (hsafe : sys.invariant (sys.step s p) = true) :
    stepBreaker sys threshold cooldownPeriod bs s p
      = (⟨0, 0⟩, sys.step s p) := by
  simp [stepBreaker, hclosed, hsafe]

/-- Closed, unsafe, and the failure count reaches the threshold:
    the proposal is refused and the breaker trips open for
    `cooldownPeriod` steps, failure count left at the threshold. -/
theorem stepBreaker_trips {α P : Type} (sys : GateSystem α P)
    (threshold cooldownPeriod : Nat) (bs : BreakerState)
    (s : α) (p : P) (hclosed : bs.cooldown = 0)
    (hunsafe : sys.invariant (sys.step s p) = false)
    (htrip : threshold <= bs.failures + 1) :
    stepBreaker sys threshold cooldownPeriod bs s p
      = (⟨threshold, cooldownPeriod⟩, s) := by
  simp [stepBreaker, hclosed, hunsafe, htrip]

/-- Closed, unsafe, but below the threshold: the proposal is
    refused, the count increments by exactly one, and the breaker
    stays closed — the gate does not trip early. -/
theorem stepBreaker_counts_failure {α P : Type}
    (sys : GateSystem α P) (threshold cooldownPeriod : Nat)
    (bs : BreakerState) (s : α) (p : P)
    (hclosed : bs.cooldown = 0)
    (hunsafe : sys.invariant (sys.step s p) = false)
    (hbelow : bs.failures + 1 < threshold) :
    stepBreaker sys threshold cooldownPeriod bs s p
      = (⟨bs.failures + 1, 0⟩, s) := by
  simp [stepBreaker, hclosed, hunsafe,
    Nat.not_le.mpr hbelow]

/-- The post-cooldown trial: a breaker whose cooldown has just
    expired still carries a failure count at the threshold, so one
    unsafe trial proposal re-trips it immediately — recovery must
    be demonstrated by a success, not assumed from elapsed time. -/
theorem stepBreaker_trial_failure_retrips {α P : Type}
    (sys : GateSystem α P) (threshold cooldownPeriod : Nat)
    (bs : BreakerState) (s : α) (p : P)
    (hclosed : bs.cooldown = 0)
    (hat : threshold <= bs.failures)
    (hunsafe : sys.invariant (sys.step s p) = false) :
    stepBreaker sys threshold cooldownPeriod bs s p
      = (⟨threshold, cooldownPeriod⟩, s) :=
  stepBreaker_trips sys threshold cooldownPeriod bs s p hclosed
    hunsafe (by omega)

/-- One breaker step never breaks the invariant, open or closed. -/
theorem stepBreaker_preserves {α P : Type} (sys : GateSystem α P)
    (threshold cooldownPeriod : Nat) (bs : BreakerState)
    (s : α) (p : P) (h : sys.invariant s = true) :
    sys.invariant
      (stepBreaker sys threshold cooldownPeriod bs s p).2 = true := by
  by_cases hopen : 0 < bs.cooldown
  · rw [stepBreaker_open sys threshold cooldownPeriod bs s p hopen]
    exact h
  · have hclosed : bs.cooldown = 0 := by omega
    by_cases hsafe : sys.invariant (sys.step s p) = true
    · rw [stepBreaker_accepts sys threshold cooldownPeriod bs s p
        hclosed hsafe]
      exact hsafe
    · have hfalse : sys.invariant (sys.step s p) = false := by
        simpa [Bool.not_eq_true] using hsafe
      by_cases htrip : threshold <= bs.failures + 1
      · rw [stepBreaker_trips sys threshold cooldownPeriod bs s p
          hclosed hfalse htrip]
        exact h
      · rw [stepBreaker_counts_failure sys threshold cooldownPeriod
          bs s p hclosed hfalse (Nat.lt_of_not_le htrip)]
        exact h

/-- The failure count never exceeds the threshold (given it starts
    within it): the count is a bounded signal, not an unbounded
    accumulator. -/
theorem stepBreaker_failures_le {α P : Type} (sys : GateSystem α P)
    (threshold cooldownPeriod : Nat) (bs : BreakerState)
    (s : α) (p : P) (h : bs.failures <= threshold) :
    (stepBreaker sys threshold cooldownPeriod bs s p).1.failures
      <= threshold := by
  by_cases hopen : 0 < bs.cooldown
  · rw [stepBreaker_open sys threshold cooldownPeriod bs s p hopen]
    exact h
  · have hclosed : bs.cooldown = 0 := by omega
    by_cases hsafe : sys.invariant (sys.step s p) = true
    · rw [stepBreaker_accepts sys threshold cooldownPeriod bs s p
        hclosed hsafe]
      exact Nat.zero_le _
    · have hfalse : sys.invariant (sys.step s p) = false := by
        simpa [Bool.not_eq_true] using hsafe
      by_cases htrip : threshold <= bs.failures + 1
      · rw [stepBreaker_trips sys threshold cooldownPeriod bs s p
          hclosed hfalse htrip]
        exact Nat.le_refl _
      · rw [stepBreaker_counts_failure sys threshold cooldownPeriod
          bs s p hclosed hfalse (Nat.lt_of_not_le htrip)]
        show bs.failures + 1 <= threshold
        omega

/-- Run a whole proposal list through the circuit-breaker gate,
    threading the breaker state. -/
def runBreaker {α P : Type} (sys : GateSystem α P)
    (threshold cooldownPeriod : Nat) :
    BreakerState -> α -> List P -> BreakerState × α
  | bs, s, [] => (bs, s)
  | bs, s, p :: rest =>
      runBreaker sys threshold cooldownPeriod
        (stepBreaker sys threshold cooldownPeriod bs s p).1
        (stepBreaker sys threshold cooldownPeriod bs s p).2 rest

/-- Headline: ANY proposal stream — however failure-dense or
    adversarial — preserves the invariant under the breaker. -/
theorem runBreaker_preserves {α P : Type} (sys : GateSystem α P)
    (threshold cooldownPeriod : Nat) :
    ∀ (ps : List P) (bs : BreakerState) (s : α),
    sys.invariant s = true ->
    sys.invariant
      (runBreaker sys threshold cooldownPeriod bs s ps).2 = true := by
  intro ps
  induction ps with
  | nil => intro bs s h; exact h
  | cons p rest ih =>
      intro bs s h
      show sys.invariant
        (runBreaker sys threshold cooldownPeriod
          (stepBreaker sys threshold cooldownPeriod bs s p).1
          (stepBreaker sys threshold cooldownPeriod bs s p).2
          rest).2 = true
      exact ih _ _ (stepBreaker_preserves sys threshold
        cooldownPeriod bs s p h)

/-- The failure count stays within the threshold over any stream,
    so the bound holds at every checkpoint, not just at the end. -/
theorem runBreaker_failures_le {α P : Type} (sys : GateSystem α P)
    (threshold cooldownPeriod : Nat) :
    ∀ (ps : List P) (bs : BreakerState) (s : α),
    bs.failures <= threshold ->
    (runBreaker sys threshold cooldownPeriod bs s ps).1.failures
      <= threshold := by
  intro ps
  induction ps with
  | nil => intro bs s h; exact h
  | cons p rest ih =>
      intro bs s h
      show (runBreaker sys threshold cooldownPeriod
          (stepBreaker sys threshold cooldownPeriod bs s p).1
          (stepBreaker sys threshold cooldownPeriod bs s p).2
          rest).1.failures <= threshold
      exact ih _ _ (stepBreaker_failures_le sys threshold
        cooldownPeriod bs s p h)

/-- A stream no longer than the remaining cooldown is entirely
    inert: the state is untouched, the failure count is untouched,
    and the cooldown decreases by exactly the stream length.
    Nothing submitted while open can land, count as a failure, or
    extend the cooldown. -/
theorem runBreaker_open_stream_inert {α P : Type}
    (sys : GateSystem α P) (threshold cooldownPeriod : Nat) :
    ∀ (ps : List P) (bs : BreakerState) (s : α),
    ps.length <= bs.cooldown ->
    runBreaker sys threshold cooldownPeriod bs s ps
      = (⟨bs.failures, bs.cooldown - ps.length⟩, s) := by
  intro ps
  induction ps with
  | nil =>
      intro bs s _
      show (bs, s) = (⟨bs.failures, bs.cooldown - 0⟩, s)
      cases bs
      simp
  | cons p rest ih =>
      intro bs s hlen
      have hopen : 0 < bs.cooldown := by
        simp at hlen
        omega
      show runBreaker sys threshold cooldownPeriod
            (stepBreaker sys threshold cooldownPeriod bs s p).1
            (stepBreaker sys threshold cooldownPeriod bs s p).2
            rest
          = (⟨bs.failures, bs.cooldown - (rest.length + 1)⟩, s)
      rw [stepBreaker_open sys threshold cooldownPeriod bs s p hopen]
      have hrest : rest.length <= bs.cooldown - 1 := by
        simp at hlen
        omega
      rw [ih ⟨bs.failures, bs.cooldown - 1⟩ s hrest]
      have hcd : bs.cooldown - 1 - rest.length
          = bs.cooldown - (rest.length + 1) := by omega
      rw [hcd]

/-- With a zero cooldown period the breaker never actually opens,
    so on state this is exactly the Phase 29 gate, whatever the
    threshold: failure counting alone never changes what safe work
    does or lets unsafe work through. -/
theorem runBreaker_zero_cooldown_eq_runGated {α P : Type}
    (sys : GateSystem α P) (threshold : Nat) :
    ∀ (ps : List P) (bs : BreakerState) (s : α),
    bs.cooldown = 0 ->
    (runBreaker sys threshold 0 bs s ps).2 = runGated sys s ps := by
  intro ps
  induction ps with
  | nil => intro bs s _; rfl
  | cons p rest ih =>
      intro bs s hclosed
      show (runBreaker sys threshold 0
            (stepBreaker sys threshold 0 bs s p).1
            (stepBreaker sys threshold 0 bs s p).2 rest).2
          = runGated sys (stepGated sys s p) rest
      by_cases hsafe : sys.invariant (sys.step s p) = true
      · rw [stepBreaker_accepts sys threshold 0 bs s p hclosed hsafe,
          stepGated_accepts_safe sys s p hsafe]
        exact ih ⟨0, 0⟩ (sys.step s p) rfl
      · have hfalse : sys.invariant (sys.step s p) = false := by
          simpa [Bool.not_eq_true] using hsafe
        rw [stepGated_rejects_unsafe sys s p hfalse]
        by_cases htrip : threshold <= bs.failures + 1
        · rw [stepBreaker_trips sys threshold 0 bs s p hclosed
            hfalse htrip]
          exact ih ⟨threshold, 0⟩ s rfl
        · rw [stepBreaker_counts_failure sys threshold 0 bs s p
            hclosed hfalse (Nat.lt_of_not_le htrip)]
          exact ih ⟨bs.failures + 1, 0⟩ s rfl

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint carries the breaker state, so resuming a stream
    cannot reset a tripped breaker or revive a spent cooldown. -/
theorem runBreaker_append {α P : Type} (sys : GateSystem α P)
    (threshold cooldownPeriod : Nat) :
    ∀ (ps₁ ps₂ : List P) (bs : BreakerState) (s : α),
    runBreaker sys threshold cooldownPeriod bs s (ps₁ ++ ps₂)
      = runBreaker sys threshold cooldownPeriod
          (runBreaker sys threshold cooldownPeriod bs s ps₁).1
          (runBreaker sys threshold cooldownPeriod bs s ps₁).2 ps₂ := by
  intro ps₁
  induction ps₁ with
  | nil => intro ps₂ bs s; rfl
  | cons p rest ih =>
      intro ps₂ bs s
      show runBreaker sys threshold cooldownPeriod
            (stepBreaker sys threshold cooldownPeriod bs s p).1
            (stepBreaker sys threshold cooldownPeriod bs s p).2
            (rest ++ ps₂)
          = runBreaker sys threshold cooldownPeriod
              (runBreaker sys threshold cooldownPeriod
                (stepBreaker sys threshold cooldownPeriod bs s p).1
                (stepBreaker sys threshold cooldownPeriod bs s p).2
                rest).1
              (runBreaker sys threshold cooldownPeriod
                (stepBreaker sys threshold cooldownPeriod bs s p).1
                (stepBreaker sys threshold cooldownPeriod bs s p).2
                rest).2 ps₂
      exact ih ps₂ (stepBreaker sys threshold cooldownPeriod bs s p).1
        (stepBreaker sys threshold cooldownPeriod bs s p).2

/-! Concrete instance on the Phase 29 inventory domain, stock 10,
    threshold 2, cooldown 2: two oversells trip the breaker, two
    perfectly safe sales are refused while it is open, the trial
    sale after cooldown lands and closes it, one more oversell
    counts as a single failure, and a final sale lands and resets
    the count. Ends closed with zero failures, stock 4, checked by
    `decide`. A failed trial re-trips immediately. -/

example :
    runBreaker inventorySystem 2 2 ⟨0, 0⟩ ⟨10, 0⟩
      [InvOp.sell 999,      -- failure 1, refused, stock 10
       InvOp.sell 999,      -- failure 2: trips, cooldown 2
       InvOp.sell 5,        -- open: safe but inert, cooldown 1
       InvOp.sell 5,        -- open: safe but inert, cooldown 0
       InvOp.sell 5,        -- trial lands, closes, stock 5
       InvOp.sell 999,      -- failure 1, refused
       InvOp.sell 1]        -- lands, count resets, stock 4
      = (⟨0, 0⟩, ⟨4, 0⟩) := by decide

example :
    runBreaker inventorySystem 2 2 ⟨2, 1⟩ ⟨10, 0⟩
      [InvOp.sell 5,        -- open: inert, cooldown 0
       InvOp.sell 999,      -- trial fails: re-trips, cooldown 2
       InvOp.sell 5]        -- open: inert, cooldown 1
      = (⟨2, 1⟩, ⟨10, 0⟩) := by decide
