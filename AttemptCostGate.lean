import CostProgressGate

/-! Phase 121: Attempt-cost gate — rejected proposals
are not free, so retries cannot hide outside the
cost column.

Phase 120 charged only accepted proposals and named
the hole itself: "Rejected proposals are charged
nothing here". A proposer measured that way can spam
unbounded failed attempts — the real tokens, retries
and wall-clock a frontier agent actually burns — and
report a cost-per-accepted-change that prices only
its successes. Cost per accepted change then compares
one system's successes against another's total effort.

This phase charges every *considered* attempt.
`stepAttemptGated` first checks the attempt is
positively priced and fits the remaining budget; an
unaffordable or zero-priced attempt is not considered
at all (no state change, no charge — the budget is a
hard wall, not an overdraft). A considered attempt is
charged whether Phase 119's strict gate accepts it
or rejects it. Headline accounting, for any stream
and any proposer (`runAttemptGated_accounting`):

  `μ s + accepted ≤ μ final`
  `accepted ≤ attempts`
  `attempts ≤ spent`
  `spent + remaining = budget`

So charged attempts are at most the budget itself
(`runAttemptGated_attempts_le_budget`): no stream,
however long, gets more considered tries than it
paid for, and a reject-spam stream visibly drains
the budget instead of scoring free retries (concrete
separation from Phase 120 in `attempt_gate_concrete`,
where the same all-rejected stream spends 4 of 5
here and 0 under Phase 120's accepted-only pricing).

Honest scope: the attempt price is benchmark-supplied
like `μ` and Phase 120's cost — if a real proposer
call costs more than its priced attempt (hidden
retries inside one "attempt", unpriced tool calls),
the gate faithfully accounts a fictional price;
attempt-cost completeness is TCB. Attempts refused
as unaffordable are charged nothing, so the gate
bounds *considered* work, not proposals generated
outside it. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or superiority
claim is made: this proves the accounting mechanism
a fair cost comparison needs, not its outcome.
-/

/-- An attempt is considered only if positively
    priced and within the remaining budget. -/
def attemptAffordable {P : Type}
    (cost : P → Nat) (remaining : Nat) (p : P) : Bool :=
  decide (0 < cost p) && decide (cost p ≤ remaining)

/-- The attempt-cost gate: a considered attempt is
    charged win or lose; acceptance still requires
    Phase 119 strict progress. An unconsidered
    attempt changes neither state nor budget. -/
def stepAttemptGated {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P) : α × Nat :=
  if attemptAffordable cost remaining p then
    (if strictOk sys μ s p then sys.step s p else s,
     remaining - cost p)
  else (s, remaining)

/-- Run a stream through the attempt-cost gate. -/
def runAttemptGated {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) : α → Nat → List P → α × Nat
  | s, remaining, [] => (s, remaining)
  | s, remaining, p :: rest =>
      let next := stepAttemptGated sys μ cost remaining s p
      runAttemptGated sys μ cost next.1 next.2 rest

/-- Accepted count: considered and strict-ok. -/
def countAttemptAccepted {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) : α → Nat → List P → Nat
  | _, _, [] => 0
  | s, remaining, p :: rest =>
      let next := stepAttemptGated sys μ cost remaining s p
      (if attemptAffordable cost remaining p
          && strictOk sys μ s p then 1 else 0)
        + countAttemptAccepted sys μ cost next.1 next.2 rest

/-- Charged attempts: every considered proposal,
    accepted or rejected. -/
def countAttempts {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) : α → Nat → List P → Nat
  | _, _, [] => 0
  | s, remaining, p :: rest =>
      let next := stepAttemptGated sys μ cost remaining s p
      (if attemptAffordable cost remaining p then 1 else 0)
        + countAttempts sys μ cost next.1 next.2 rest

/-- Total spend: sum of prices of considered
    attempts, win or lose. -/
def spentAttempt {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) : α → Nat → List P → Nat
  | _, _, [] => 0
  | s, remaining, p :: rest =>
      let next := stepAttemptGated sys μ cost remaining s p
      (if attemptAffordable cost remaining p
       then cost p else 0)
        + spentAttempt sys μ cost next.1 next.2 rest

/-- Safety: charging for attempts never weakens
    Phase 119's veto; the invariant survives. -/
theorem stepAttemptGated_preserves {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (h : sys.invariant s = true) :
    sys.invariant
        (stepAttemptGated sys μ cost remaining s p).1
      = true := by
  unfold stepAttemptGated
  by_cases ha : attemptAffordable cost remaining p = true
  · by_cases hs : strictOk sys μ s p = true
    · have hsafe : sys.invariant (sys.step s p) = true := by
        unfold strictOk at hs
        simp at hs
        exact hs.1
      simp [ha, hs, hsafe]
    · simp [Bool.not_eq_true] at hs
      simp [ha, hs, h]
  · simp [Bool.not_eq_true] at ha
    simp [ha, h]

/-- Whole-run safety, any stream, any proposer,
    any budget. -/
theorem runAttemptGated_preserves {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) :
    ∀ (ps : List P) (s : α) (remaining : Nat),
    sys.invariant s = true →
    sys.invariant
        (runAttemptGated sys μ cost s remaining ps).1
      = true := by
  intro ps
  induction ps with
  | nil => intro s remaining h; exact h
  | cons p rest ih =>
      intro s remaining h
      exact ih _ _
        (stepAttemptGated_preserves sys μ cost remaining s p h)

/-- Liveness: safe, strictly-progressing, affordable
    work is accepted and charged. Not reject-all. -/
theorem stepAttemptGated_accepts {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true)
    (hprog : μ s < μ (sys.step s p))
    (hpos : 0 < cost p)
    (hfit : cost p ≤ remaining) :
    stepAttemptGated sys μ cost remaining s p
      = (sys.step s p, remaining - cost p) := by
  unfold stepAttemptGated attemptAffordable strictOk
  simp [hsafe, hprog, hpos, hfit]

/-- The headline behaviour: a considered but rejected
    attempt leaves the state untouched and still
    pays. Retries are not free. -/
theorem stepAttemptGated_rejects_but_charges
    {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (hrej : strictOk sys μ s p = false)
    (hpos : 0 < cost p)
    (hfit : cost p ≤ remaining) :
    stepAttemptGated sys μ cost remaining s p
      = (s, remaining - cost p) := by
  unfold stepAttemptGated attemptAffordable
  simp [hrej, hpos, hfit]

/-- Zero-priced attempts are not considered at all:
    free tries cannot be smuggled in at price zero. -/
theorem stepAttemptGated_zero_cost_unconsidered
    {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (h : cost p = 0) :
    stepAttemptGated sys μ cost remaining s p
      = (s, remaining) := by
  unfold stepAttemptGated attemptAffordable
  simp [h]

/-- Over-budget attempts are not considered and not
    charged: the budget is a hard wall, and the
    refusal itself cannot overdraw it. -/
theorem stepAttemptGated_over_budget_unconsidered
    {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (h : remaining < cost p) :
    stepAttemptGated sys μ cost remaining s p
      = (s, remaining) := by
  unfold stepAttemptGated attemptAffordable
  have : ¬ cost p ≤ remaining := Nat.not_le_of_gt h
  simp [this]

/-- Headline accounting, one induction so the four
    columns cannot drift: progress covers accepted,
    attempts cover accepted, spend covers attempts
    (each considered try costs at least one unit),
    and spend plus remaining is exactly the budget. -/
theorem runAttemptGated_accounting {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) :
    ∀ (ps : List P) (s : α) (budget : Nat),
    μ s + countAttemptAccepted sys μ cost s budget ps
      ≤ μ (runAttemptGated sys μ cost s budget ps).1
    ∧ countAttemptAccepted sys μ cost s budget ps
      ≤ countAttempts sys μ cost s budget ps
    ∧ countAttempts sys μ cost s budget ps
      ≤ spentAttempt sys μ cost s budget ps
    ∧ spentAttempt sys μ cost s budget ps
        + (runAttemptGated sys μ cost s budget ps).2
      = budget := by
  intro ps
  induction ps with
  | nil =>
      intro s budget
      simp [runAttemptGated, countAttemptAccepted,
        countAttempts, spentAttempt]
  | cons p rest ih =>
      intro s budget
      by_cases ha :
          attemptAffordable cost budget p = true
      · have hpos : 0 < cost p := by
          unfold attemptAffordable at ha
          simp at ha
          exact ha.1
        have hfit : cost p ≤ budget := by
          unfold attemptAffordable at ha
          simp at ha
          exact ha.2
        by_cases hs : strictOk sys μ s p = true
        · have hlt : μ s < μ (sys.step s p) := by
            unfold strictOk at hs
            simp at hs
            exact hs.2
          have hstep :
              stepAttemptGated sys μ cost budget s p
                = (sys.step s p, budget - cost p) := by
            unfold stepAttemptGated
            simp [ha, hs]
          have h := ih (sys.step s p) (budget - cost p)
          unfold countAttemptAccepted countAttempts
            spentAttempt runAttemptGated
          simp [ha, hs, hstep] at h ⊢
          omega
        · have hstep :
              stepAttemptGated sys μ cost budget s p
                = (s, budget - cost p) := by
            unfold stepAttemptGated
            simp [Bool.not_eq_true] at hs
            simp [ha, hs]
          have h := ih s (budget - cost p)
          unfold countAttemptAccepted countAttempts
            spentAttempt runAttemptGated
          simp [Bool.not_eq_true] at hs
          simp [ha, hs, hstep] at h ⊢
          omega
      · have hstep :
            stepAttemptGated sys μ cost budget s p
              = (s, budget) := by
          unfold stepAttemptGated
          simp [Bool.not_eq_true] at ha
          simp [ha]
        have h := ih s budget
        unfold countAttemptAccepted countAttempts
          spentAttempt runAttemptGated
        simp [Bool.not_eq_true] at ha
        simp [ha, hstep] at h ⊢
        omega

/-- Spend never exceeds budget, any stream. -/
theorem runAttemptGated_spent_le_budget {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget : Nat) :
    spentAttempt sys μ cost s budget ps ≤ budget := by
  have h :=
    (runAttemptGated_accounting sys μ cost ps s budget).2.2.2
  omega

/-- Considered attempts never exceed budget: a
    budget of `B` buys at most `B` tries, however
    long the proposal stream. Retry spam is bounded
    by what was paid for, not by proposer stamina. -/
theorem runAttemptGated_attempts_le_budget {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget : Nat) :
    countAttempts sys μ cost s budget ps ≤ budget := by
  have h := runAttemptGated_accounting sys μ cost ps s budget
  omega

/-- Accepted never exceeds budget either, through
    the attempts column. -/
theorem runAttemptGated_accepted_le_budget {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget : Nat) :
    countAttemptAccepted sys μ cost s budget ps
      ≤ budget := by
  have h := runAttemptGated_accounting sys μ cost ps s budget
  omega

/-- Positive accepted count still means real
    progress under attempt pricing. -/
theorem runAttemptGated_accepted_pos_imp_progress
    {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget : Nat)
    (h : 0 < countAttemptAccepted sys μ cost s budget ps) :
    μ s < μ (runAttemptGated sys μ cost s budget ps).1 := by
  have hb :=
    (runAttemptGated_accounting sys μ cost ps s budget).1
  omega

/-- Zero budget considers nothing: no attempts, no
    spend, state unmoved. A staller cannot even
    start for free. -/
theorem runAttemptGated_zero_budget {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) :
    ∀ (ps : List P) (s : α),
    runAttemptGated sys μ cost s 0 ps = (s, 0)
    ∧ countAttemptAccepted sys μ cost s 0 ps = 0
    ∧ countAttempts sys μ cost s 0 ps = 0
    ∧ spentAttempt sys μ cost s 0 ps = 0 := by
  intro ps
  induction ps with
  | nil => intro s; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons p rest ih =>
      intro s
      have ha : attemptAffordable cost 0 p = false := by
        unfold attemptAffordable
        by_cases hpos : 0 < cost p
        · have : ¬ cost p ≤ 0 := by omega
          simp [hpos, this]
        · simp [hpos]
      have hstep :
          stepAttemptGated sys μ cost 0 s p = (s, 0) := by
        unfold stepAttemptGated
        simp [ha]
      have h := ih s
      unfold runAttemptGated countAttemptAccepted
        countAttempts spentAttempt
      simp [hstep, ha, h]

/-- Concrete, checked by `decide`. Every attempt
    priced at 2, budget 5, three oversell proposals:
    the first two are considered, rejected and
    charged (remaining 1), the third is unaffordable
    and unconsidered — spend 4, attempts 2, accepted
    0, state unmoved. The same stream under Phase
    120's accepted-only pricing spends 0 and keeps
    the full budget: that is the free-retry hole,
    closed here. A mixed stream (one rejection, one
    real restock) pays for both tries: attempts 2,
    accepted 1, spent 4, stock 15. -/
theorem attempt_gate_concrete :
    runAttemptGated inventorySystem (fun i => i.stock.toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.sell 999, .sell 999, .sell 999]
      = (⟨10, 0⟩, 1)
    ∧ countAttempts inventorySystem
        (fun i => i.stock.toNat) (fun _ => 2)
        ⟨10, 0⟩ 5 [.sell 999, .sell 999, .sell 999] = 2
    ∧ countAttemptAccepted inventorySystem
        (fun i => i.stock.toNat) (fun _ => 2)
        ⟨10, 0⟩ 5 [.sell 999, .sell 999, .sell 999] = 0
    ∧ spentAttempt inventorySystem
        (fun i => i.stock.toNat) (fun _ => 2)
        ⟨10, 0⟩ 5 [.sell 999, .sell 999, .sell 999] = 4
    ∧ spentCost inventorySystem (fun i => i.stock.toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.sell 999, .sell 999, .sell 999] = 0
    ∧ runAttemptGated inventorySystem
        (fun i => i.stock.toNat) (fun _ => 2)
        ⟨10, 0⟩ 5 [.sell 999, .restock 5]
      = (⟨15, 0⟩, 1)
    ∧ countAttempts inventorySystem
        (fun i => i.stock.toNat) (fun _ => 2)
        ⟨10, 0⟩ 5 [.sell 999, .restock 5] = 2
    ∧ countAttemptAccepted inventorySystem
        (fun i => i.stock.toNat) (fun _ => 2)
        ⟨10, 0⟩ 5 [.sell 999, .restock 5] = 1
    ∧ spentAttempt inventorySystem
        (fun i => i.stock.toNat) (fun _ => 2)
        ⟨10, 0⟩ 5 [.sell 999, .restock 5] = 4 := by
  decide
