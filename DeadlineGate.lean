import QuorumGate

/-! Phase 45: deadline gate — expired proposals never land.

Every gate so far is timeless: a proposal approved yesterday is
judged exactly like one approved a second ago, so a stale,
replayed, or long-queued proposal can land in a world that has
moved on. This phase puts a clock inside the gate:

* each proposal carries a `deadline`; it is live iff
  `clock ≤ deadline` (the deadline tick itself is still live);
* the clock advances by exactly one on *every* step — accepted,
  unsafe, or expired — so waiting cannot freeze time and a
  rejected proposal cannot be retried at the same tick forever
  (`stepTimed_clock`, `runTimed_clock`);
* expired work is a total no-op on the state however safe it
  would have been (`stepTimed_expired`), and a stream whose
  deadlines are all already past changes nothing at any length
  (`runTimed_all_expired` — replaying an old approved stream
  after its deadlines is inert);
* expiry never rescues unsafe work and liveness never overrides
  the invariant (`stepTimed_rejects_unsafe`);
* when every deadline covers the whole stream, the timed gate
  is exactly the Phase 29 gate on state, with the clock advanced
  by the stream length (`runTimed_eq_runGated_of_live`), so
  honest, in-date work costs nothing;
* any timed stream preserves the invariant
  (`runTimed_preserves`) and streams compose over concatenation
  (`runTimed_append`, checkpoint shape — the checkpoint carries
  the clock, so a resumed stream cannot rewind time).

Honest scope: the clock is a logical tick counter advanced by
the gate itself, and deadlines are caller-supplied numbers.
This proves the expiry rule over those ticks — not that ticks
track wall-clock time, that deadlines were set honestly, or
that a live proposal is still *wise* in the current state;
only the invariant judges that. No liveness claim: nothing
here promises a proposal is ever submitted before its deadline.
-/

/-- A proposal carrying the last tick at which it may land. -/
structure TimedProposal (P : Type) where
  deadline : Nat
  proposal : P
deriving Repr, DecidableEq

/-- The deadline gate, one step: accept iff the proposal is
    still live (`clock ≤ deadline`) AND the resulting state
    satisfies the invariant. The clock advances either way. -/
def stepTimed {α P : Type} (sys : GateSystem α P)
    (clock : Nat) (s : α) (q : TimedProposal P) : Nat × α :=
  if decide (clock ≤ q.deadline) &&
      sys.invariant (sys.step s q.proposal) then
    (clock + 1, sys.step s q.proposal)
  else
    (clock + 1, s)

/-- Time always passes: every step advances the clock by
    exactly one, whatever the verdict. -/
theorem stepTimed_clock {α P : Type} (sys : GateSystem α P)
    (clock : Nat) (s : α) (q : TimedProposal P) :
    (stepTimed sys clock s q).1 = clock + 1 := by
  unfold stepTimed
  split <;> rfl

/-- Expired work is a total no-op on the state, however safe
    it would have been: a stale approval cannot land. -/
theorem stepTimed_expired {α P : Type} (sys : GateSystem α P)
    (clock : Nat) (s : α) (q : TimedProposal P)
    (hexpired : q.deadline < clock) :
    stepTimed sys clock s q = (clock + 1, s) := by
  simp [stepTimed, show ¬ clock ≤ q.deadline by omega]

/-- Live, safe work is accepted exactly as proposed — the
    deadline check never blocks in-date honest work. -/
theorem stepTimed_accepts {α P : Type} (sys : GateSystem α P)
    (clock : Nat) (s : α) (q : TimedProposal P)
    (hlive : clock ≤ q.deadline)
    (hsafe : sys.invariant (sys.step s q.proposal) = true) :
    stepTimed sys clock s q = (clock + 1, sys.step s q.proposal) := by
  simp [stepTimed, hlive, hsafe]

/-- Unsafe work is a total no-op on the state at any tick:
    being in date cannot approve an invariant violation into
    existence. -/
theorem stepTimed_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (clock : Nat) (s : α)
    (q : TimedProposal P)
    (hunsafe : sys.invariant (sys.step s q.proposal) = false) :
    stepTimed sys clock s q = (clock + 1, s) := by
  simp [stepTimed, hunsafe]

/-- One timed step never breaks the invariant. -/
theorem stepTimed_preserves {α P : Type} (sys : GateSystem α P)
    (clock : Nat) (s : α) (q : TimedProposal P)
    (h : sys.invariant s = true) :
    sys.invariant (stepTimed sys clock s q).2 = true := by
  by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
  · by_cases hlive : clock ≤ q.deadline
    · rw [stepTimed_accepts sys clock s q hlive hsafe]; exact hsafe
    · rw [stepTimed_expired sys clock s q (by omega)]; exact h
  · rw [stepTimed_rejects_unsafe sys clock s q
      (by simpa [Bool.not_eq_true] using hsafe)]; exact h

/-- Run a whole timed proposal list through the gate. -/
def runTimed {α P : Type} (sys : GateSystem α P) :
    Nat -> α -> List (TimedProposal P) -> Nat × α
  | clock, s, [] => (clock, s)
  | clock, s, q :: rest =>
      let r := stepTimed sys clock s q
      runTimed sys r.1 r.2 rest

/-- Headline: ANY timed stream, however adversarial,
    preserves the invariant. -/
theorem runTimed_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (TimedProposal P)) (clock : Nat) (s : α),
    sys.invariant s = true ->
    sys.invariant (runTimed sys clock s qs).2 = true := by
  intro qs
  induction qs with
  | nil => intro clock s h; exact h
  | cons q rest ih =>
      intro clock s h
      show sys.invariant
        (runTimed sys (stepTimed sys clock s q).1
          (stepTimed sys clock s q).2 rest).2 = true
      exact ih _ _ (stepTimed_preserves sys clock s q h)

/-- The clock after a stream is exactly the start clock plus
    the stream length: no step is free, none costs double. -/
theorem runTimed_clock {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (TimedProposal P)) (clock : Nat) (s : α),
    (runTimed sys clock s qs).1 = clock + qs.length := by
  intro qs
  induction qs with
  | nil => intro clock s; simp [runTimed]
  | cons q rest ih =>
      intro clock s
      show (runTimed sys (stepTimed sys clock s q).1
          (stepTimed sys clock s q).2 rest).1
        = clock + (q :: rest).length
      rw [ih, stepTimed_clock]
      simp [Nat.add_comm, Nat.add_left_comm]

/-- Replaying a stream whose deadlines are all already past
    changes nothing at any length: old approvals are inert.
    (The clock still advances by the stream length, by
    `runTimed_clock`.) -/
theorem runTimed_all_expired {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (TimedProposal P)) (clock : Nat) (s : α),
    (∀ q ∈ qs, q.deadline < clock) ->
    (runTimed sys clock s qs).2 = s := by
  intro qs
  induction qs with
  | nil => intro clock s _; rfl
  | cons q rest ih =>
      intro clock s hall
      have hq : q.deadline < clock := hall q (by simp)
      have hrest : ∀ q' ∈ rest, q'.deadline < clock + 1 :=
        fun q' hq' => Nat.lt_succ_of_lt (hall q' (by simp [hq']))
      show (runTimed sys (stepTimed sys clock s q).1
          (stepTimed sys clock s q).2 rest).2 = s
      rw [stepTimed_expired sys clock s q hq]
      exact ih (clock + 1) s hrest

/-- When every deadline covers the whole stream, the timed
    gate is exactly the Phase 29 gate on state, with the clock
    advanced by the stream length: in-date work costs nothing. -/
theorem runTimed_eq_runGated_of_live {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (TimedProposal P)) (clock : Nat) (s : α),
    (∀ q ∈ qs, clock + qs.length ≤ q.deadline) ->
    runTimed sys clock s qs
      = (clock + qs.length,
         runGated sys s (qs.map TimedProposal.proposal)) := by
  intro qs
  induction qs with
  | nil => intro clock s _; rfl
  | cons q rest ih =>
      intro clock s hall
      have hq : clock + (q :: rest).length ≤ q.deadline :=
        hall q (by simp)
      have hrest : ∀ q' ∈ rest,
          (clock + 1) + rest.length ≤ q'.deadline := by
        intro q' hq'
        have h := hall q' (by simp [hq'])
        simp only [List.length_cons] at h ⊢
        omega
      have hstep : stepTimed sys clock s q
          = (clock + 1, stepGated sys s q.proposal) := by
        by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
        · rw [stepTimed_accepts sys clock s q (by
              simp only [List.length_cons] at hq; omega) hsafe,
            stepGated_accepts_safe sys s q.proposal hsafe]
        · have hfalse :
              sys.invariant (sys.step s q.proposal) = false := by
            simpa [Bool.not_eq_true] using hsafe
          rw [stepTimed_rejects_unsafe sys clock s q hfalse,
            stepGated_rejects_unsafe sys s q.proposal hfalse]
      show runTimed sys (stepTimed sys clock s q).1
            (stepTimed sys clock s q).2 rest
          = (clock + (q :: rest).length,
             runGated sys s ((q :: rest).map TimedProposal.proposal))
      rw [hstep]
      show runTimed sys (clock + 1) (stepGated sys s q.proposal) rest
          = (clock + (q :: rest).length,
             runGated sys (stepGated sys s q.proposal)
               (rest.map TimedProposal.proposal))
      rw [ih (clock + 1) (stepGated sys s q.proposal) hrest]
      simp only [List.length_cons]
      congr 1
      omega

/-- Streams compose over concatenation (checkpoint shape).
    The checkpoint carries the clock, so resuming a stream
    cannot rewind time to revive expired proposals. -/
theorem runTimed_append {α P : Type} (sys : GateSystem α P) :
    ∀ (qs₁ qs₂ : List (TimedProposal P)) (clock : Nat) (s : α),
    runTimed sys clock s (qs₁ ++ qs₂)
      = runTimed sys (runTimed sys clock s qs₁).1
          (runTimed sys clock s qs₁).2 qs₂ := by
  intro qs₁
  induction qs₁ with
  | nil => intro qs₂ clock s; rfl
  | cons q rest ih =>
      intro qs₂ clock s
      show runTimed sys (stepTimed sys clock s q).1
            (stepTimed sys clock s q).2 (rest ++ qs₂)
          = runTimed sys
              (runTimed sys (stepTimed sys clock s q).1
                (stepTimed sys clock s q).2 rest).1
              (runTimed sys (stepTimed sys clock s q).1
                (stepTimed sys clock s q).2 rest).2 qs₂
      exact ih qs₂ (stepTimed sys clock s q).1
        (stepTimed sys clock s q).2

/-! Concrete instance on the Phase 29 inventory domain, stock 10,
    starting at tick 0: a sale at its deadline tick lands, the
    same-style sale one tick past its deadline is refused, an
    in-date restock lands, and an in-date oversell is still
    refused by the invariant — ending at tick 4, stock 7.
    Replaying the whole stream afterwards (all deadlines past)
    leaves the stock untouched. Checked by `decide`. -/

example :
    runTimed inventorySystem 0 ⟨10, 0⟩
      [⟨0, InvOp.sell 5⟩,        -- live at deadline tick: lands (5)
       ⟨0, InvOp.sell 1⟩,        -- one tick late: expired, refused
       ⟨10, InvOp.restock 2⟩,    -- in date + safe: lands (7)
       ⟨10, InvOp.sell 999⟩]     -- in date but unsafe: refused
      = (4, ⟨7, 0⟩) := by decide

example :
    (runTimed inventorySystem 100 ⟨10, 0⟩
      [⟨0, InvOp.sell 5⟩, ⟨10, InvOp.restock 100⟩]).2
      = ⟨10, 0⟩ := by decide
