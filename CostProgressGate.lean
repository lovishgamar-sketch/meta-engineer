import StrictProgressGate

/-! Phase 120: Cost-progress gate — cost per accepted
change cannot be gamed to zero, and spend cannot
exceed budget.

The measurable claim is not only "1,000 consecutive
dependent changes, zero escaped violations" but also
"lower cost per accepted change than a frontier agent
held out". Phases 118-119 made accepted-count honest
against progress `μ`. They left the cost column
unmodelled: a benchmark that merely *records* costs
can be gamed by zero-cost (or unpriced) proposals,
whose accepted changes look free, and nothing in the
gate stops spend running past the stated budget.

This phase puts cost inside the gate. `stepCostGated`
accepts iff the proposal is invariant-safe, strictly
increases `μ` (Phase 119), has strictly positive
cost, and fits the remaining budget; acceptance
deducts the cost. Headline accounting, for any stream
and any proposer (`runCostGated_accounting`):

  `μ s + accepted ≤ μ final`
  `accepted ≤ spent`
  `spent + remaining = budget`

So every accepted change buys at least one unit of
`μ` *and* costs at least one unit of budget, total
spend never exceeds budget, and accepted is at most
the budget itself (`runCostGated_accepted_le_budget`):
a cost-per-accepted-change figure computed from this
gate's own columns cannot be padded with free changes
or financed by overspend. Zero budget accepts nothing
and moves nothing (`runCostGated_zero_budget`).

Honest scope: the cost function is supplied by the
benchmark, exactly as `μ` is. If real proposer calls
(tokens, wall-clock, retries, rejected proposals) are
not priced into `cost`, this gate faithfully accounts
a fictional price — cost-model completeness is TCB,
like invariant and `μ` quality before it. Rejected
proposals are charged nothing here; whether a sealed
benchmark should charge for them is a design choice
this phase does not make (charging them only tightens
the bounds). The v1 proposer is still synthetic, not
a frontier LLM, and no superiority or lower-cost
claim is made: this proves the accounting mechanism
a fair cost comparison needs, not its outcome.
-/

/-- Cost-aware acceptance: Phase 119 strict progress,
    positive cost, and cost fits the remaining budget. -/
def costOk {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P) : Bool :=
  strictOk sys μ s p
    && decide (0 < cost p)
    && decide (cost p ≤ remaining)

/-- The cost-progress gate: acceptance deducts cost
    from the remaining budget; rejection changes
    neither state nor budget. -/
def stepCostGated {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P) : α × Nat :=
  if costOk sys μ cost remaining s p
  then (sys.step s p, remaining - cost p)
  else (s, remaining)

/-- Run a stream through the cost-progress gate. -/
def runCostGated {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) : α → Nat → List P → α × Nat
  | s, remaining, [] => (s, remaining)
  | s, remaining, p :: rest =>
      let next := stepCostGated sys μ cost remaining s p
      runCostGated sys μ cost next.1 next.2 rest

/-- Accepted count under the cost gate, recursing on
    exactly the states and budgets the run visits. -/
def countCostAccepted {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) : α → Nat → List P → Nat
  | _, _, [] => 0
  | s, remaining, p :: rest =>
      let next := stepCostGated sys μ cost remaining s p
      (if costOk sys μ cost remaining s p then 1 else 0)
        + countCostAccepted sys μ cost next.1 next.2 rest

/-- Total spend under the cost gate: sum of costs of
    accepted proposals only. -/
def spentCost {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) : α → Nat → List P → Nat
  | _, _, [] => 0
  | s, remaining, p :: rest =>
      let next := stepCostGated sys μ cost remaining s p
      (if costOk sys μ cost remaining s p
       then cost p else 0)
        + spentCost sys μ cost next.1 next.2 rest

/-- Safety: the cost gate only narrows Phase 119's
    gate, so it never breaks the invariant. -/
theorem stepCostGated_preserves {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (h : sys.invariant s = true) :
    sys.invariant
        (stepCostGated sys μ cost remaining s p).1
      = true := by
  unfold stepCostGated costOk
  by_cases hc : strictOk sys μ s p = true
  · have hs : sys.invariant (sys.step s p) = true := by
      unfold strictOk at hc
      simp at hc
      exact hc.1
    by_cases hpos : 0 < cost p <;>
      by_cases hfit : cost p ≤ remaining <;>
      simp [hc, hpos, hfit, hs, h]
  · simp [Bool.not_eq_true] at hc
    simp [hc, h]

/-- Whole-run safety, any stream, any proposer,
    any budget. -/
theorem runCostGated_preserves {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) :
    ∀ (ps : List P) (s : α) (remaining : Nat),
    sys.invariant s = true →
    sys.invariant (runCostGated sys μ cost s remaining ps).1
      = true := by
  intro ps
  induction ps with
  | nil => intro s remaining h; exact h
  | cons p rest ih =>
      intro s remaining h
      exact ih _ _
        (stepCostGated_preserves sys μ cost remaining s p h)

/-- Liveness: safe, strictly-progressing, positively
    priced, affordable work is accepted and charged.
    This is not reject-all. -/
theorem stepCostGated_accepts {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true)
    (hprog : μ s < μ (sys.step s p))
    (hpos : 0 < cost p)
    (hfit : cost p ≤ remaining) :
    stepCostGated sys μ cost remaining s p
      = (sys.step s p, remaining - cost p) := by
  unfold stepCostGated costOk strictOk
  simp [hsafe, hprog, hpos, hfit]

/-- Zero-cost proposals are refused however safe and
    progressing: free accepted changes cannot pad the
    cost column. -/
theorem stepCostGated_rejects_zero_cost {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (h : cost p = 0) :
    stepCostGated sys μ cost remaining s p
      = (s, remaining) := by
  unfold stepCostGated costOk
  simp [h]

/-- Over-budget proposals are refused however safe and
    progressing: progress never overrides budget. -/
theorem stepCostGated_rejects_over_budget {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (h : remaining < cost p) :
    stepCostGated sys μ cost remaining s p
      = (s, remaining) := by
  unfold stepCostGated costOk
  have : ¬ cost p ≤ remaining := Nat.not_le_of_gt h
  simp [this]

/-- Unsafe or non-progressing proposals stay refused:
    Phase 119's vetoes survive pricing. -/
theorem stepCostGated_rejects_not_strict {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (h : strictOk sys μ s p = false) :
    stepCostGated sys μ cost remaining s p
      = (s, remaining) := by
  unfold stepCostGated costOk
  simp [h]

/-- Headline accounting, proved in one induction so
    the three columns can never drift apart:
    progress covers accepted, spend covers accepted
    (each accepted change costs at least one unit),
    and spend plus remaining is exactly the budget. -/
theorem runCostGated_accounting {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) :
    ∀ (ps : List P) (s : α) (budget : Nat),
    μ s + countCostAccepted sys μ cost s budget ps
      ≤ μ (runCostGated sys μ cost s budget ps).1
    ∧ countCostAccepted sys μ cost s budget ps
      ≤ spentCost sys μ cost s budget ps
    ∧ spentCost sys μ cost s budget ps
        + (runCostGated sys μ cost s budget ps).2
      = budget := by
  intro ps
  induction ps with
  | nil =>
      intro s budget
      simp [runCostGated, countCostAccepted, spentCost]
  | cons p rest ih =>
      intro s budget
      by_cases hc : costOk sys μ cost budget s p = true
      · have hlt : μ s < μ (sys.step s p) := by
          unfold costOk strictOk at hc
          simp at hc
          exact hc.1.1.2
        have hpos : 0 < cost p := by
          unfold costOk at hc
          simp at hc
          exact hc.1.2
        have hfit : cost p ≤ budget := by
          unfold costOk at hc
          simp at hc
          exact hc.2
        have hstep : stepCostGated sys μ cost budget s p
            = (sys.step s p, budget - cost p) := by
          unfold stepCostGated
          simp [hc]
        have h := ih (sys.step s p) (budget - cost p)
        show μ s + countCostAccepted sys μ cost s budget
              (p :: rest)
            ≤ μ (runCostGated sys μ cost s budget
                  (p :: rest)).1
          ∧ countCostAccepted sys μ cost s budget (p :: rest)
            ≤ spentCost sys μ cost s budget (p :: rest)
          ∧ spentCost sys μ cost s budget (p :: rest)
              + (runCostGated sys μ cost s budget
                  (p :: rest)).2 = budget
        unfold countCostAccepted spentCost runCostGated
        simp [hc, hstep] at h ⊢
        omega
      · have hstep : stepCostGated sys μ cost budget s p
            = (s, budget) := by
          unfold stepCostGated
          simp [Bool.not_eq_true] at hc
          simp [hc]
        have h := ih s budget
        show μ s + countCostAccepted sys μ cost s budget
              (p :: rest)
            ≤ μ (runCostGated sys μ cost s budget
                  (p :: rest)).1
          ∧ countCostAccepted sys μ cost s budget (p :: rest)
            ≤ spentCost sys μ cost s budget (p :: rest)
          ∧ spentCost sys μ cost s budget (p :: rest)
              + (runCostGated sys μ cost s budget
                  (p :: rest)).2 = budget
        unfold countCostAccepted spentCost runCostGated
        simp [Bool.not_eq_true] at hc
        simp [hc, hstep] at h ⊢
        omega

/-- Spend never exceeds budget, any stream. -/
theorem runCostGated_spent_le_budget {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget : Nat) :
    spentCost sys μ cost s budget ps ≤ budget := by
  have h := (runCostGated_accounting sys μ cost ps s budget).2.2
  omega

/-- Accepted never exceeds budget: with positive
    pricing, a budget of `B` buys at most `B` accepted
    changes, so cost per accepted change computed
    from these columns is at least one unit — never
    zero, never padded. -/
theorem runCostGated_accepted_le_budget {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget : Nat) :
    countCostAccepted sys μ cost s budget ps ≤ budget := by
  have h := runCostGated_accounting sys μ cost ps s budget
  omega

/-- Positive accepted count still means real progress
    under pricing (Phase 119's consequence, kept). -/
theorem runCostGated_accepted_pos_imp_progress
    {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget : Nat)
    (h : 0 < countCostAccepted sys μ cost s budget ps) :
    μ s < μ (runCostGated sys μ cost s budget ps).1 := by
  have hb :=
    (runCostGated_accounting sys μ cost ps s budget).1
  omega

/-- Zero budget is a hard stall, honestly exposed:
    nothing accepted, nothing spent, state unmoved.
    A zero-cost run cannot masquerade as progress. -/
theorem runCostGated_zero_budget {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (cost : P → Nat) :
    ∀ (ps : List P) (s : α),
    runCostGated sys μ cost s 0 ps = (s, 0)
    ∧ countCostAccepted sys μ cost s 0 ps = 0
    ∧ spentCost sys μ cost s 0 ps = 0 := by
  intro ps
  induction ps with
  | nil => intro s; exact ⟨rfl, rfl, rfl⟩
  | cons p rest ih =>
      intro s
      have hstep : stepCostGated sys μ cost 0 s p = (s, 0) := by
        unfold stepCostGated costOk
        by_cases hpos : 0 < cost p
        · have : ¬ cost p ≤ 0 := by omega
          simp [hpos, this]
        · simp [hpos]
      have h := ih s
      unfold runCostGated countCostAccepted spentCost
      have hc : costOk sys μ cost 0 s p = false := by
        unfold costOk
        by_cases hpos : 0 < cost p
        · have : ¬ cost p ≤ 0 := by omega
          simp [hpos, this]
        · simp [hpos]
      simp [hstep, hc, h]

/-- Concrete, checked by `decide`. Every proposal
    priced at 3, budget 5: the first restock is
    accepted and charged (remaining 2), the second is
    refused as over-budget — spend stops at 3, never
    past 5. Priced at 0, even a safe progressing
    restock is refused: free changes do not count.
    Budget 6 admits both restocks and spends exactly
    6 for 2 accepted changes. -/
theorem cost_gate_concrete :
    runCostGated inventorySystem (fun i => i.stock.toNat)
        (fun _ => 3) ⟨10, 0⟩ 5 [.restock 5, .restock 5]
      = (⟨15, 0⟩, 2)
    ∧ countCostAccepted inventorySystem
        (fun i => i.stock.toNat) (fun _ => 3)
        ⟨10, 0⟩ 5 [.restock 5, .restock 5] = 1
    ∧ spentCost inventorySystem (fun i => i.stock.toNat)
        (fun _ => 3) ⟨10, 0⟩ 5 [.restock 5, .restock 5] = 3
    ∧ runCostGated inventorySystem (fun i => i.stock.toNat)
        (fun _ => 0) ⟨10, 0⟩ 5 [.restock 5]
      = (⟨10, 0⟩, 5)
    ∧ runCostGated inventorySystem (fun i => i.stock.toNat)
        (fun _ => 3) ⟨10, 0⟩ 6 [.restock 5, .restock 5]
      = (⟨20, 0⟩, 0)
    ∧ spentCost inventorySystem (fun i => i.stock.toNat)
        (fun _ => 3) ⟨10, 0⟩ 6 [.restock 5, .restock 5] = 6 := by
  decide
