import TransactionGate

/-! Phase 40: budget gate — safety *and* a hard cost ceiling.

The measurable claim for ProofGate is not only "zero invariant
violations over N dependent changes" but "lower cost per accepted
change". Until now cost was only reported after the fact
(Phase 29 stats, Phase 35 certified counts); nothing in the gate
itself stopped an expensive proposer from spending without bound
on safe-but-wasteful proposals.

This phase puts the budget *inside* the gate. Every proposal has a
cost (`cost : P -> Nat` — tokens, milliseconds, API calls, in
whatever unit the caller chooses). A proposal is accepted iff it
is safe (Phase 29 invariant check) *and* affordable
(`cost p <= budget`); acceptance deducts the cost, rejection —
unsafe or unaffordable — deducts nothing and changes nothing.
Headlines:

* `stepBudgeted_accepts` / `stepBudgeted_rejects_unsafe` /
  `stepBudgeted_rejects_unaffordable`: the two rejection reasons
  are both total no-ops, state and budget alike. An unsafe
  proposal is never charged for; a safe proposal the budget
  cannot cover never half-applies.
* `runBudgeted_preserves` + `runBudgeted_budget_le`: any proposal
  list preserves the invariant and the remaining budget never
  exceeds the initial budget — total spend is capped by
  construction, not by after-the-fact accounting.
* `runBudgeted_fst_eq_runGated_of_budget_ge`: a budget covering
  the total cost of the whole stream makes the budget gate
  exactly the plain Phase 29 gate on state. Budgeting only ever
  refuses work the budget cannot pay for; it never changes what
  affordable safe work does. Zero-cost proposals are the special
  case (`runBudgeted_zero_cost_eq_runGated`).
* `runBudgeted_of_budget_zero_pos`: with an exhausted budget and
  positive costs, the run is the identity — no free acceptance
  leaks through once the money is gone.
* `runBudgeted_append`: budgeted streams compose over
  concatenation, like every other stream here (Phases 31/36/39),
  so a checkpointed run resumes with its remaining budget.

Honest scope: `cost` is a caller-supplied number, not a measured
one — this phase proves the ceiling arithmetic, not that any
real token/time meter reports honestly. Costs are also static
per proposal (no state-dependent pricing) and the budget never
refills mid-run; a refill would be a new run with a new budget,
which `runBudgeted_append` already models. Nothing here says the
accepted work was *worth* its cost — usefulness is still not a
theorem.
-/

/-- Total nominal cost of a proposal list, accepted or not. -/
def costSum {P : Type} (cost : P -> Nat) : List P -> Nat
  | [] => 0
  | p :: rest => cost p + costSum cost rest

/-- The budget gate, one step: accept iff safe and affordable,
    deducting the cost on acceptance only. -/
def stepBudgeted {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (s : α) (budget : Nat) (p : P) : α × Nat :=
  if sys.invariant (sys.step s p) && decide (cost p <= budget) then
    (sys.step s p, budget - cost p)
  else
    (s, budget)

/-- A safe, affordable proposal is accepted verbatim and charged
    exactly its cost — never more. -/
theorem stepBudgeted_accepts {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (s : α) (budget : Nat) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true)
    (haff : cost p <= budget) :
    stepBudgeted sys cost s budget p
      = (sys.step s p, budget - cost p) := by
  simp [stepBudgeted, hsafe, haff]

/-- An unsafe proposal is a total no-op: state untouched and
    budget uncharged. The proposer is not billed for work the
    gate refused on safety grounds. -/
theorem stepBudgeted_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) (s : α)
    (budget : Nat) (p : P)
    (hunsafe : sys.invariant (sys.step s p) = false) :
    stepBudgeted sys cost s budget p = (s, budget) := by
  simp [stepBudgeted, hunsafe]

/-- A proposal the budget cannot cover is a total no-op, however
    safe it would have been: no partial application, no partial
    charge. -/
theorem stepBudgeted_rejects_unaffordable {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) (s : α)
    (budget : Nat) (p : P) (hpoor : budget < cost p) :
    stepBudgeted sys cost s budget p = (s, budget) := by
  simp [stepBudgeted, Nat.not_le.mpr hpoor]

/-- One budgeted step never breaks the invariant and never
    increases the budget. -/
theorem stepBudgeted_preserves {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (s : α) (budget : Nat) (p : P)
    (h : sys.invariant s = true) :
    sys.invariant (stepBudgeted sys cost s budget p).1 = true ∧
    (stepBudgeted sys cost s budget p).2 <= budget := by
  by_cases hsafe : sys.invariant (sys.step s p) = true
  · by_cases haff : cost p <= budget
    · rw [stepBudgeted_accepts sys cost s budget p hsafe haff]
      exact ⟨hsafe, Nat.sub_le _ _⟩
    · rw [stepBudgeted_rejects_unaffordable sys cost s budget p
        (Nat.lt_of_not_le haff)]
      exact ⟨h, Nat.le_refl _⟩
  · rw [stepBudgeted_rejects_unsafe sys cost s budget p
      (Bool.not_eq_true _ |>.mp hsafe)]
    exact ⟨h, Nat.le_refl _⟩

/-- Run a whole proposal list through the budget gate, threading
    the remaining budget. -/
def runBudgeted {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) : α -> Nat -> List P -> α × Nat
  | s, budget, [] => (s, budget)
  | s, budget, p :: rest =>
      runBudgeted sys cost
        (stepBudgeted sys cost s budget p).1
        (stepBudgeted sys cost s budget p).2 rest

/-- Headline: any proposal list, however adversarial or
    expensive, preserves the invariant under the budget gate. -/
theorem runBudgeted_preserves {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) :
    ∀ (ps : List P) (s : α) (budget : Nat),
    sys.invariant s = true ->
    sys.invariant (runBudgeted sys cost s budget ps).1 = true := by
  intro ps
  induction ps with
  | nil => intro s budget h; exact h
  | cons p rest ih =>
      intro s budget h
      exact ih _ _ (stepBudgeted_preserves sys cost s budget p h).1

/-- The remaining budget never exceeds the initial budget: total
    spend over the whole run is at most the starting budget, by
    construction. -/
theorem runBudgeted_budget_le {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) :
    ∀ (ps : List P) (s : α) (budget : Nat),
    (runBudgeted sys cost s budget ps).2 <= budget := by
  intro ps
  induction ps with
  | nil => intro s budget; exact Nat.le_refl _
  | cons p rest ih =>
      intro s budget
      exact Nat.le_trans (ih _ _)
        (by by_cases hsafe : sys.invariant (sys.step s p) = true
            · by_cases haff : cost p <= budget
              · rw [stepBudgeted_accepts sys cost s budget p hsafe haff]
                exact Nat.sub_le _ _
              · rw [stepBudgeted_rejects_unaffordable sys cost s budget p
                  (Nat.lt_of_not_le haff)]
                exact Nat.le_refl _
            · rw [stepBudgeted_rejects_unsafe sys cost s budget p
                (Bool.not_eq_true _ |>.mp hsafe)]
              exact Nat.le_refl _)

/-- Budgeted streams compose over concatenation: running
    `ps ++ qs` is resuming from the state *and remaining budget*
    after `ps` with `qs` — the checkpoint shape of Phases 36/39,
    budget included. -/
theorem runBudgeted_append {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) :
    ∀ (ps qs : List P) (s : α) (budget : Nat),
    runBudgeted sys cost s budget (ps ++ qs)
      = runBudgeted sys cost
          (runBudgeted sys cost s budget ps).1
          (runBudgeted sys cost s budget ps).2 qs := by
  intro ps
  induction ps with
  | nil => intro qs s budget; rfl
  | cons p ps ih =>
      intro qs s budget
      simp only [List.cons_append, runBudgeted]
      exact ih qs _ _

/-- A budget covering the stream's total nominal cost makes the
    budget gate exactly the plain Phase 29 gate on state: every
    safe proposal is affordable (rejections never spend, so the
    budget stays ahead of the remaining stream), and budgeting
    changes nothing about what safe work does. -/
theorem runBudgeted_fst_eq_runGated_of_budget_ge {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) :
    ∀ (ps : List P) (s : α) (budget : Nat),
    costSum cost ps <= budget ->
    (runBudgeted sys cost s budget ps).1 = runGated sys s ps := by
  intro ps
  induction ps with
  | nil => intro s budget _; rfl
  | cons p rest ih =>
      intro s budget hbudget
      simp only [costSum] at hbudget
      by_cases hsafe : sys.invariant (sys.step s p) = true
      · have haff : cost p <= budget := by omega
        simp only [runBudgeted, runGated]
        rw [stepBudgeted_accepts sys cost s budget p hsafe haff,
            stepGated_accepts_safe sys s p hsafe]
        exact ih _ _ (by omega)
      · have hunsafe : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp hsafe
        simp only [runBudgeted, runGated]
        rw [stepBudgeted_rejects_unsafe sys cost s budget p hunsafe,
            stepGated_rejects_unsafe sys s p hunsafe]
        exact ih _ _ (by omega)

/-- Zero cost sums to zero. -/
theorem costSum_zero {P : Type} :
    ∀ (ps : List P), costSum (fun _ => 0) ps = 0 := by
  intro ps
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [costSum, ih]

/-- Free proposals are never budget-blocked: with zero cost the
    budget gate is the plain gate at any budget, including zero. -/
theorem runBudgeted_zero_cost_eq_runGated {α P : Type}
    (sys : GateSystem α P) (ps : List P) (s : α) (budget : Nat) :
    (runBudgeted sys (fun _ => 0) s budget ps).1
      = runGated sys s ps :=
  runBudgeted_fst_eq_runGated_of_budget_ge sys _ ps s budget
    (by rw [costSum_zero]; exact Nat.zero_le _)

/-- An exhausted budget with positive costs accepts nothing: the
    run is the identity on state and budget. No free acceptance
    leaks through once the money is gone. -/
theorem runBudgeted_of_budget_zero_pos {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) :
    ∀ (ps : List P) (s : α),
    (∀ p ∈ ps, 0 < cost p) ->
    runBudgeted sys cost s 0 ps = (s, 0) := by
  intro ps
  induction ps with
  | nil => intro s _; rfl
  | cons p rest ih =>
      intro s hpos
      have hp : 0 < cost p := hpos p (by simp)
      simp only [runBudgeted]
      rw [stepBudgeted_rejects_unaffordable sys cost s 0 p hp]
      exact ih s (fun q hq => hpos q (by simp [hq]))

/-- Inventory corollary: any budgeted stream keeps stock and
    reservations in bounds, whatever it costs. -/
theorem inventory_budgeted_safe (cost : InvOp -> Nat)
    (ops : List InvOp) (budget : Nat) :
    inventoryInvariant
      (runBudgeted inventorySystem cost ⟨10, 0⟩ budget ops).1
      = true :=
  runBudgeted_preserves inventorySystem cost ops ⟨10, 0⟩ budget
    (by decide)

/-- Concretely, at unit cost with budget 2 against stock 10:
    `sell 5` accepted and charged, `sell 999` rejected unsafe and
    *not* charged, `sell 1` accepted with the last unit of
    budget, and the final `sell 1` — perfectly safe — refused
    because the budget is exhausted. Final stock 4, budget 0. -/
example :
    runBudgeted inventorySystem (fun _ => 1) ⟨10, 0⟩ 2
        [.sell 5, .sell 999, .sell 1, .sell 1]
      = (⟨4, 0⟩, 0) := by
  decide

#check stepBudgeted_rejects_unaffordable
#check runBudgeted_preserves
#check runBudgeted_budget_le
#check runBudgeted_fst_eq_runGated_of_budget_ge
