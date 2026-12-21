import BudgetGate

/-! Phase 41: budgeted transaction gate — atomic batches under a
hard cost ceiling.

Phase 39 made batches atomic (all of a coupled change, or none of
it) and Phase 40 put a budget inside the single-proposal gate, but
the two did not compose: a proposer could still submit an atomic
batch whose total cost blew the budget, or — worse — be charged
for the safe prefix of a batch that then rolled back. This phase
composes them. A batch is accepted iff it is batch-safe (every
intermediate raw state satisfies the invariant, Phase 39) *and*
its total nominal cost fits the remaining budget (Phase 40);
acceptance applies the whole batch raw and deducts the whole
batch cost, rejection — unsafe or unaffordable — is a total
no-op on state and budget alike. Headlines:

* `stepBudgetedBatch_accepts` / `_rejects_unsafe` /
  `_rejects_unaffordable`: the three outcomes are exact. In
  particular a rolled-back batch is never charged for its safe
  prefix, and a safe batch the budget cannot cover never
  half-applies to fit the money.
* `runBudgetedBatches_preserves` + `runBudgetedBatches_budget_le`:
  any list of batches preserves the invariant and total spend
  stays within the initial budget, by construction.
* `stepBudgetedBatch_singleton`: a one-proposal budgeted batch
  *is* the Phase 40 budget gate, so this extends both frozen
  gates rather than replacing either.
* `runBudgetedBatches_fst_eq_runBatches_of_budget_ge`: a budget
  covering the total cost of every batch makes this exactly the
  Phase 39 transaction gate on state — budgeting only refuses
  batches it cannot pay for whole. Zero cost is the special case
  (`runBudgetedBatches_zero_cost_eq_runBatches`).
* `runBudgetedBatches_append`: batch streams compose over
  concatenation, remaining budget included (checkpoint shape).

Honest scope: inherits both parents' limits. Atomicity is
semantic, in the model — not durability, crash recovery, or
isolation between simultaneous batches (Phase 39). The cost
numbers are caller-supplied, so the ceiling arithmetic is proved,
not the honesty of any real meter; costs are static per proposal
and the budget does not refill mid-run (Phase 40). A batch is
also charged its full nominal cost on acceptance even if some
steps are no-ops in the domain — pricing usefulness is still not
a theorem.
-/

/-- Total nominal cost of a list of batches. -/
def batchCostSum {P : Type} (cost : P -> Nat) : List (List P) -> Nat
  | [] => 0
  | ps :: rest => costSum cost ps + batchCostSum cost rest

/-- The budgeted transaction gate, one batch: accept whole iff
    batch-safe and the batch's total cost fits the budget,
    deducting the whole cost on acceptance only. -/
def stepBudgetedBatch {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (s : α) (budget : Nat) (ps : List P) :
    α × Nat :=
  if batchSafe sys s ps && decide (costSum cost ps <= budget) then
    (runRaw sys s ps, budget - costSum cost ps)
  else
    (s, budget)

/-- A safe, affordable batch applies exactly as its raw steps and
    is charged exactly its total cost — never more. -/
theorem stepBudgetedBatch_accepts {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) (s : α)
    (budget : Nat) (ps : List P)
    (hsafe : batchSafe sys s ps = true)
    (haff : costSum cost ps <= budget) :
    stepBudgetedBatch sys cost s budget ps
      = (runRaw sys s ps, budget - costSum cost ps) := by
  simp [stepBudgetedBatch, hsafe, haff]

/-- An unsafe batch is a total no-op: rolled back entire *and*
    uncharged. The safe prefix is neither applied nor billed. -/
theorem stepBudgetedBatch_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) (s : α)
    (budget : Nat) (ps : List P)
    (hunsafe : batchSafe sys s ps = false) :
    stepBudgetedBatch sys cost s budget ps = (s, budget) := by
  simp [stepBudgetedBatch, hunsafe]

/-- A batch the budget cannot cover whole is a total no-op,
    however safe it would have been: it does not shrink itself
    to fit the money, and no partial charge is taken. -/
theorem stepBudgetedBatch_rejects_unaffordable {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) (s : α)
    (budget : Nat) (ps : List P)
    (hpoor : budget < costSum cost ps) :
    stepBudgetedBatch sys cost s budget ps = (s, budget) := by
  simp [stepBudgetedBatch, Nat.not_le.mpr hpoor]

/-- One budgeted batch never breaks the invariant and never
    increases the budget. -/
theorem stepBudgetedBatch_preserves {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) (s : α)
    (budget : Nat) (ps : List P)
    (h : sys.invariant s = true) :
    sys.invariant (stepBudgetedBatch sys cost s budget ps).1
        = true ∧
      (stepBudgetedBatch sys cost s budget ps).2 <= budget := by
  by_cases hsafe : batchSafe sys s ps = true
  · by_cases haff : costSum cost ps <= budget
    · rw [stepBudgetedBatch_accepts sys cost s budget ps hsafe haff]
      exact ⟨runRaw_preserves_of_batchSafe sys ps s h hsafe,
        Nat.sub_le _ _⟩
    · rw [stepBudgetedBatch_rejects_unaffordable sys cost s budget
        ps (Nat.lt_of_not_le haff)]
      exact ⟨h, Nat.le_refl _⟩
  · rw [stepBudgetedBatch_rejects_unsafe sys cost s budget ps
      (Bool.not_eq_true _ |>.mp hsafe)]
    exact ⟨h, Nat.le_refl _⟩

/-- The empty batch is a no-op and free. -/
theorem stepBudgetedBatch_nil {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (s : α) (budget : Nat) :
    stepBudgetedBatch sys cost s budget [] = (s, budget) := by
  simp [stepBudgetedBatch, batchSafe, costSum, runRaw]

/-- A one-proposal budgeted batch is exactly the Phase 40 budget
    gate: budgeted transactions extend both frozen gates. -/
theorem stepBudgetedBatch_singleton {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) (s : α)
    (budget : Nat) (p : P) :
    stepBudgetedBatch sys cost s budget [p]
      = stepBudgeted sys cost s budget p := by
  by_cases hsafe : sys.invariant (sys.step s p) = true
  · by_cases haff : cost p <= budget
    · rw [stepBudgetedBatch_accepts sys cost s budget [p]
          (by simp [batchSafe, hsafe]) (by simp [costSum, haff]),
        stepBudgeted_accepts sys cost s budget p hsafe haff]
      simp [runRaw, costSum]
    · rw [stepBudgetedBatch_rejects_unaffordable sys cost s budget
          [p] (by simp [costSum]; omega),
        stepBudgeted_rejects_unaffordable sys cost s budget p
          (Nat.lt_of_not_le haff)]
  · rw [stepBudgetedBatch_rejects_unsafe sys cost s budget [p]
        (by simp [batchSafe, Bool.not_eq_true _ |>.mp hsafe]),
      stepBudgeted_rejects_unsafe sys cost s budget p
        (Bool.not_eq_true _ |>.mp hsafe)]

/-- Run a list of batches through the budgeted transaction gate,
    threading the remaining budget. -/
def runBudgetedBatches {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) : α -> Nat -> List (List P) -> α × Nat
  | s, budget, [] => (s, budget)
  | s, budget, ps :: rest =>
      runBudgetedBatches sys cost
        (stepBudgetedBatch sys cost s budget ps).1
        (stepBudgetedBatch sys cost s budget ps).2 rest

/-- Headline: any list of batches, however adversarial or
    expensive, preserves the invariant. -/
theorem runBudgetedBatches_preserves {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) :
    ∀ (batches : List (List P)) (s : α) (budget : Nat),
    sys.invariant s = true ->
    sys.invariant (runBudgetedBatches sys cost s budget batches).1
      = true := by
  intro batches
  induction batches with
  | nil => intro s budget h; exact h
  | cons ps rest ih =>
      intro s budget h
      exact ih _ _ (stepBudgetedBatch_preserves sys cost s budget
        ps h).1

/-- The remaining budget never exceeds the initial budget: total
    spend over all batches is at most the starting budget. -/
theorem runBudgetedBatches_budget_le {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) :
    ∀ (batches : List (List P)) (s : α) (budget : Nat),
    (runBudgetedBatches sys cost s budget batches).2 <= budget := by
  intro batches
  induction batches with
  | nil => intro s budget; exact Nat.le_refl _
  | cons ps rest ih =>
      intro s budget
      refine Nat.le_trans (ih _ _) ?_
      by_cases hsafe : batchSafe sys s ps = true
      · by_cases haff : costSum cost ps <= budget
        · rw [stepBudgetedBatch_accepts sys cost s budget ps
            hsafe haff]
          exact Nat.sub_le _ _
        · rw [stepBudgetedBatch_rejects_unaffordable sys cost s
            budget ps (Nat.lt_of_not_le haff)]
          exact Nat.le_refl _
      · rw [stepBudgetedBatch_rejects_unsafe sys cost s budget ps
          (Bool.not_eq_true _ |>.mp hsafe)]
        exact Nat.le_refl _

/-- Budgeted batch streams compose over concatenation: resuming
    from the state *and remaining budget* after `bs` with `cs`. -/
theorem runBudgetedBatches_append {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) :
    ∀ (bs cs : List (List P)) (s : α) (budget : Nat),
    runBudgetedBatches sys cost s budget (bs ++ cs)
      = runBudgetedBatches sys cost
          (runBudgetedBatches sys cost s budget bs).1
          (runBudgetedBatches sys cost s budget bs).2 cs := by
  intro bs
  induction bs with
  | nil => intro cs s budget; rfl
  | cons ps bs ih =>
      intro cs s budget
      simp only [List.cons_append, runBudgetedBatches]
      exact ih cs _ _

/-- A budget covering the total cost of every batch makes the
    budgeted transaction gate exactly the Phase 39 transaction
    gate on state: every safe batch is affordable whole
    (rejections never spend, so the budget stays ahead of the
    remaining batches), and budgeting changes nothing about what
    atomic safe work does. -/
theorem runBudgetedBatches_fst_eq_runBatches_of_budget_ge
    {α P : Type} (sys : GateSystem α P) (cost : P -> Nat) :
    ∀ (batches : List (List P)) (s : α) (budget : Nat),
    batchCostSum cost batches <= budget ->
    (runBudgetedBatches sys cost s budget batches).1
      = runBatches sys s batches := by
  intro batches
  induction batches with
  | nil => intro s budget _; rfl
  | cons ps rest ih =>
      intro s budget hbudget
      simp only [batchCostSum] at hbudget
      by_cases hsafe : batchSafe sys s ps = true
      · have haff : costSum cost ps <= budget := by omega
        simp only [runBudgetedBatches, runBatches]
        rw [stepBudgetedBatch_accepts sys cost s budget ps
            hsafe haff,
          stepBatch_of_safe sys s ps hsafe]
        exact ih _ _ (by omega)
      · have hunsafe : batchSafe sys s ps = false :=
          Bool.not_eq_true _ |>.mp hsafe
        simp only [runBudgetedBatches, runBatches]
        rw [stepBudgetedBatch_rejects_unsafe sys cost s budget ps
            hunsafe,
          stepBatch_of_unsafe sys s ps hunsafe]
        exact ih _ _ (by omega)

/-- Zero cost sums to zero over batches too. -/
theorem batchCostSum_zero {P : Type} :
    ∀ (batches : List (List P)),
    batchCostSum (fun _ => 0) batches = 0 := by
  intro batches
  induction batches with
  | nil => rfl
  | cons ps rest ih => simp [batchCostSum, costSum_zero, ih]

/-- Free batches are never budget-blocked: with zero cost the
    budgeted transaction gate is the plain transaction gate at
    any budget, including zero. -/
theorem runBudgetedBatches_zero_cost_eq_runBatches {α P : Type}
    (sys : GateSystem α P) (batches : List (List P)) (s : α)
    (budget : Nat) :
    (runBudgetedBatches sys (fun _ => 0) s budget batches).1
      = runBatches sys s batches :=
  runBudgetedBatches_fst_eq_runBatches_of_budget_ge sys _ batches
    s budget (by rw [batchCostSum_zero]; exact Nat.zero_le _)

/-- Inventory corollary: any budgeted batch stream keeps stock
    and reservations in bounds, whatever it costs. -/
theorem inventory_budgeted_batches_safe (cost : InvOp -> Nat)
    (batches : List (List InvOp)) (budget : Nat) :
    inventoryInvariant
      (runBudgetedBatches inventorySystem cost ⟨10, 0⟩ budget
        batches).1 = true :=
  runBudgetedBatches_preserves inventorySystem cost batches
    ⟨10, 0⟩ budget (by decide)

/-- Concretely, at unit cost against stock 10: the safe batch
    `[sell 5, sell 1]` with budget 1 rolls back *entire* — it
    does not half-apply the first sale to fit the money, and
    nothing is charged; with budget 2 it lands whole (stock 4,
    budget 0); and the unsafe batch `[sell 5, sell 999]` with
    budget 5 rolls back uncharged (stock 10, budget 5) — the
    safe prefix is neither applied nor billed. -/
example :
    stepBudgetedBatch inventorySystem (fun _ => 1) ⟨10, 0⟩ 1
        [.sell 5, .sell 1] = (⟨10, 0⟩, 1) ∧
    stepBudgetedBatch inventorySystem (fun _ => 1) ⟨10, 0⟩ 2
        [.sell 5, .sell 1] = (⟨4, 0⟩, 0) ∧
    stepBudgetedBatch inventorySystem (fun _ => 1) ⟨10, 0⟩ 5
        [.sell 5, .sell 999] = (⟨10, 0⟩, 5) := by
  decide

#check stepBudgetedBatch_rejects_unsafe
#check stepBudgetedBatch_singleton
#check runBudgetedBatches_preserves
#check runBudgetedBatches_fst_eq_runBatches_of_budget_ge
