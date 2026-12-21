import BudgetedTransactionGate

/-! Phase 42: budgeted repair gate — repairs are not free.

Phase 34 added a third outcome (repair unsafe proposals instead of
rejecting them whole) and Phase 40 put a hard budget inside the
gate, but the two did not compose: a proposer could submit an
endless stream of near-misses and have every one repaired at no
accounted cost, so the repair path was an unbounded spend channel
around the budget. This phase composes them with an explicit
price for repair:

* raw result safe and affordable        -> accept verbatim,
  charged exactly `cost p` (`stepBudgetedRepair_accepts_safe`);
* raw unsafe, repair safe, and
  `cost p + fee` affordable             -> accept the repaired
  state, charged exactly `cost p + fee`
  (`stepBudgetedRepair_accepts_repaired`,
  `budgetedRepair_fee_charged`);
* anything else — unrepairable, or safe/repairable work the
  budget cannot cover — is a total no-op, state and budget
  alike, never charged and never half-applied
  (`stepBudgetedRepair_rejects_unrepairable`,
  `stepBudgetedRepair_rejects_unaffordable`,
  `stepBudgetedRepair_rejects_repair_unaffordable`).

In particular a tight budget can refuse a repair, but it can
never *force* the unsafe raw state through instead: the only
states this gate ever lands on are the safe raw result, the
safe repaired result, or the untouched current state
(`runBudgetedRepair_preserves`, any repair, any stream), and
total spend stays within the initial budget by construction
(`runBudgetedRepair_budget_le`).

Reductions to the frozen gates: identity repair is exactly the
Phase 40 budget gate at any fee (the repair branch can never
fire, `runBudgetedRepair_id_eq_runBudgeted`); a budget covering
the worst case `cost p + fee` for every proposal is exactly the
Phase 34 repair gate on state
(`runBudgetedRepair_fst_eq_runRepaired_of_budget_ge`), with
zero cost and zero fee as the special case; an exhausted budget
with positive costs accepts nothing, repaired or otherwise
(`runBudgetedRepair_of_budget_zero_pos`); and streams compose
over concatenation, remaining budget included
(`runBudgetedRepair_append`, checkpoint shape).

Honest scope: inherits both parents' limits. `cost` and `fee`
are caller-supplied numbers, so the ceiling arithmetic is
proved, not the honesty of any real meter, and whether a repair
preserves the proposer's intent is a policy choice of the repair
function, not a theorem (Phases 34/40). The fee is flat per
repaired proposal — pricing repair difficulty, or charging for
rejected proposals, would be its own phase.
-/

/-- The budgeted repair gate, one step: safe work is charged its
    cost, repaired work its cost plus the repair fee, and every
    rejection — unrepairable or unaffordable — is uncharged. -/
def stepBudgetedRepair {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) (cost : P -> Nat) (fee : Nat)
    (s : α) (budget : Nat) (p : P) : α × Nat :=
  if sys.invariant (sys.step s p) && decide (cost p <= budget) then
    (sys.step s p, budget - cost p)
  else if !sys.invariant (sys.step s p) &&
      sys.invariant (repair (sys.step s p)) &&
      decide (cost p + fee <= budget) then
    (repair (sys.step s p), budget - (cost p + fee))
  else
    (s, budget)

/-- Safe, affordable work is accepted exactly as proposed —
    repair is not consulted — and charged exactly its cost. -/
theorem stepBudgetedRepair_accepts_safe {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) (s : α) (budget : Nat) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true)
    (haff : cost p <= budget) :
    stepBudgetedRepair sys repair cost fee s budget p
      = (sys.step s p, budget - cost p) := by
  simp [stepBudgetedRepair, hsafe, haff]

/-- Unsafe work whose repair is safe and whose cost-plus-fee
    fits the budget lands on exactly the repaired state, charged
    exactly `cost p + fee`. -/
theorem stepBudgetedRepair_accepts_repaired {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) (s : α) (budget : Nat) (p : P)
    (hunsafe : sys.invariant (sys.step s p) = false)
    (hrepaired : sys.invariant (repair (sys.step s p)) = true)
    (haff : cost p + fee <= budget) :
    stepBudgetedRepair sys repair cost fee s budget p
      = (repair (sys.step s p), budget - (cost p + fee)) := by
  simp [stepBudgetedRepair, hunsafe, hrepaired, haff]

/-- The repair fee is really charged: spend on a repaired step
    is `cost p + fee`, never just `cost p`. Repair is not a
    discount path around the budget. -/
theorem budgetedRepair_fee_charged {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) (s : α) (budget : Nat) (p : P)
    (hunsafe : sys.invariant (sys.step s p) = false)
    (hrepaired : sys.invariant (repair (sys.step s p)) = true)
    (haff : cost p + fee <= budget) :
    budget - (stepBudgetedRepair sys repair cost fee s budget p).2
      = cost p + fee := by
  rw [stepBudgetedRepair_accepts_repaired sys repair cost fee s
    budget p hunsafe hrepaired haff]
  simp
  omega

/-- Unrepairable work is a total no-op at any budget: money
    cannot buy an unsafe state through this gate. -/
theorem stepBudgetedRepair_rejects_unrepairable {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) (s : α) (budget : Nat) (p : P)
    (hunsafe : sys.invariant (sys.step s p) = false)
    (hrepaired : sys.invariant (repair (sys.step s p)) = false) :
    stepBudgetedRepair sys repair cost fee s budget p
      = (s, budget) := by
  simp [stepBudgetedRepair, hunsafe, hrepaired]

/-- A budget below the proposal's own cost refuses everything,
    safe or repairable: no partial application, no partial
    charge, and the unsafe raw state is never substituted. -/
theorem stepBudgetedRepair_rejects_unaffordable {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) (s : α) (budget : Nat) (p : P)
    (hpoor : budget < cost p) :
    stepBudgetedRepair sys repair cost fee s budget p
      = (s, budget) := by
  simp [stepBudgetedRepair, Nat.not_le.mpr hpoor,
    show ¬ cost p + fee <= budget by omega]

/-- A budget that covers the proposal but not the repair fee
    refuses the repair whole and uncharged — it does not take
    the unsafe raw state at the lower price. -/
theorem stepBudgetedRepair_rejects_repair_unaffordable
    {α P : Type} (sys : GateSystem α P) (repair : α -> α)
    (cost : P -> Nat) (fee : Nat) (s : α) (budget : Nat) (p : P)
    (hunsafe : sys.invariant (sys.step s p) = false)
    (hpoor : budget < cost p + fee) :
    stepBudgetedRepair sys repair cost fee s budget p
      = (s, budget) := by
  simp [stepBudgetedRepair, hunsafe, Nat.not_le.mpr hpoor]

/-- One budgeted repair step never breaks the invariant and
    never increases the budget, whatever the repair does. -/
theorem stepBudgetedRepair_preserves {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) (s : α) (budget : Nat) (p : P)
    (h : sys.invariant s = true) :
    sys.invariant
        (stepBudgetedRepair sys repair cost fee s budget p).1
        = true ∧
      (stepBudgetedRepair sys repair cost fee s budget p).2
        <= budget := by
  by_cases hsafe : sys.invariant (sys.step s p) = true
  · by_cases haff : cost p <= budget
    · rw [stepBudgetedRepair_accepts_safe sys repair cost fee s
        budget p hsafe haff]
      exact ⟨hsafe, Nat.sub_le _ _⟩
    · rw [stepBudgetedRepair_rejects_unaffordable sys repair cost
        fee s budget p (Nat.lt_of_not_le haff)]
      exact ⟨h, Nat.le_refl _⟩
  · have hunsafe : sys.invariant (sys.step s p) = false :=
      Bool.not_eq_true _ |>.mp hsafe
    by_cases hrepaired :
        sys.invariant (repair (sys.step s p)) = true
    · by_cases haff : cost p + fee <= budget
      · rw [stepBudgetedRepair_accepts_repaired sys repair cost
          fee s budget p hunsafe hrepaired haff]
        exact ⟨hrepaired, Nat.sub_le _ _⟩
      · rw [stepBudgetedRepair_rejects_repair_unaffordable sys
          repair cost fee s budget p hunsafe
          (Nat.lt_of_not_le haff)]
        exact ⟨h, Nat.le_refl _⟩
    · rw [stepBudgetedRepair_rejects_unrepairable sys repair cost
        fee s budget p hunsafe (Bool.not_eq_true _ |>.mp hrepaired)]
      exact ⟨h, Nat.le_refl _⟩

/-- Budget monotonicity needs no safety hypothesis: every
    branch either deducts or keeps the budget. -/
theorem stepBudgetedRepair_budget_le {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) (s : α) (budget : Nat) (p : P) :
    (stepBudgetedRepair sys repair cost fee s budget p).2
      <= budget := by
  by_cases hsafe : sys.invariant (sys.step s p) = true
  · by_cases haff : cost p <= budget
    · rw [stepBudgetedRepair_accepts_safe sys repair cost fee s
        budget p hsafe haff]
      exact Nat.sub_le _ _
    · rw [stepBudgetedRepair_rejects_unaffordable sys repair cost
        fee s budget p (Nat.lt_of_not_le haff)]
      exact Nat.le_refl _
  · have hunsafe : sys.invariant (sys.step s p) = false :=
      Bool.not_eq_true _ |>.mp hsafe
    by_cases hrepaired :
        sys.invariant (repair (sys.step s p)) = true
    · by_cases haff : cost p + fee <= budget
      · rw [stepBudgetedRepair_accepts_repaired sys repair cost
          fee s budget p hunsafe hrepaired haff]
        exact Nat.sub_le _ _
      · rw [stepBudgetedRepair_rejects_repair_unaffordable sys
          repair cost fee s budget p hunsafe
          (Nat.lt_of_not_le haff)]
        exact Nat.le_refl _
    · rw [stepBudgetedRepair_rejects_unrepairable sys repair cost
        fee s budget p hunsafe (Bool.not_eq_true _ |>.mp hrepaired)]
      exact Nat.le_refl _

/-- Run a whole proposal list through the budgeted repair gate,
    threading the remaining budget. -/
def runBudgetedRepair {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) (cost : P -> Nat) (fee : Nat) :
    α -> Nat -> List P -> α × Nat
  | s, budget, [] => (s, budget)
  | s, budget, p :: rest =>
      runBudgetedRepair sys repair cost fee
        (stepBudgetedRepair sys repair cost fee s budget p).1
        (stepBudgetedRepair sys repair cost fee s budget p).2 rest

/-- Headline: any proposal list and any repair function —
    adversarial proposer, adversarial repair, any prices —
    preserves the invariant. -/
theorem runBudgetedRepair_preserves {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) :
    ∀ (ps : List P) (s : α) (budget : Nat),
    sys.invariant s = true ->
    sys.invariant
      (runBudgetedRepair sys repair cost fee s budget ps).1
      = true := by
  intro ps
  induction ps with
  | nil => intro s budget h; exact h
  | cons p rest ih =>
      intro s budget h
      exact ih _ _
        (stepBudgetedRepair_preserves sys repair cost fee s budget
          p h).1

/-- The remaining budget never exceeds the initial budget:
    repairs included, total spend is capped by construction. -/
theorem runBudgetedRepair_budget_le {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) :
    ∀ (ps : List P) (s : α) (budget : Nat),
    (runBudgetedRepair sys repair cost fee s budget ps).2
      <= budget := by
  intro ps
  induction ps with
  | nil => intro s budget; exact Nat.le_refl _
  | cons p rest ih =>
      intro s budget
      exact Nat.le_trans (ih _ _)
        (stepBudgetedRepair_budget_le sys repair cost fee s budget p)

/-- Budgeted repair streams compose over concatenation:
    resuming from the state *and remaining budget* after `ps`
    with `qs` (checkpoint shape). -/
theorem runBudgetedRepair_append {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) :
    ∀ (ps qs : List P) (s : α) (budget : Nat),
    runBudgetedRepair sys repair cost fee s budget (ps ++ qs)
      = runBudgetedRepair sys repair cost fee
          (runBudgetedRepair sys repair cost fee s budget ps).1
          (runBudgetedRepair sys repair cost fee s budget ps).2
          qs := by
  intro ps
  induction ps with
  | nil => intro qs s budget; rfl
  | cons p ps ih =>
      intro qs s budget
      simp only [List.cons_append, runBudgetedRepair]
      exact ih qs _ _

/-- Identity repair is exactly the Phase 40 budget gate, at any
    fee: the repair branch can never fire, so nothing is ever
    charged the fee. -/
theorem stepBudgetedRepair_id_eq_stepBudgeted {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) (fee : Nat)
    (s : α) (budget : Nat) (p : P) :
    stepBudgetedRepair sys id cost fee s budget p
      = stepBudgeted sys cost s budget p := by
  by_cases hsafe : sys.invariant (sys.step s p) = true
  · by_cases haff : cost p <= budget
    · rw [stepBudgetedRepair_accepts_safe sys id cost fee s budget
          p hsafe haff,
        stepBudgeted_accepts sys cost s budget p hsafe haff]
    · rw [stepBudgetedRepair_rejects_unaffordable sys id cost fee
          s budget p (Nat.lt_of_not_le haff),
        stepBudgeted_rejects_unaffordable sys cost s budget p
          (Nat.lt_of_not_le haff)]
  · have hunsafe : sys.invariant (sys.step s p) = false :=
      Bool.not_eq_true _ |>.mp hsafe
    rw [stepBudgetedRepair_rejects_unrepairable sys id cost fee s
        budget p hunsafe (by simpa using hunsafe),
      stepBudgeted_rejects_unsafe sys cost s budget p hunsafe]

/-- ...and therefore whole runs agree with the budget gate. -/
theorem runBudgetedRepair_id_eq_runBudgeted {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) (fee : Nat) :
    ∀ (ps : List P) (s : α) (budget : Nat),
    runBudgetedRepair sys id cost fee s budget ps
      = runBudgeted sys cost s budget ps := by
  intro ps
  induction ps with
  | nil => intro s budget; rfl
  | cons p rest ih =>
      intro s budget
      simp only [runBudgetedRepair, runBudgeted,
        stepBudgetedRepair_id_eq_stepBudgeted]
      exact ih _ _

/-- A budget covering the worst case — `cost p + fee` for every
    proposal — makes this exactly the Phase 34 repair gate on
    state: every safe proposal and every safe repair is
    affordable (rejections never spend, so the budget stays
    ahead of the remaining stream), and pricing changes nothing
    about what the repair gate does. -/
theorem runBudgetedRepair_fst_eq_runRepaired_of_budget_ge
    {α P : Type} (sys : GateSystem α P) (repair : α -> α)
    (cost : P -> Nat) (fee : Nat) :
    ∀ (ps : List P) (s : α) (budget : Nat),
    costSum (fun p => cost p + fee) ps <= budget ->
    (runBudgetedRepair sys repair cost fee s budget ps).1
      = runRepaired sys repair s ps := by
  intro ps
  induction ps with
  | nil => intro s budget _; rfl
  | cons p rest ih =>
      intro s budget hbudget
      simp only [costSum] at hbudget
      by_cases hsafe : sys.invariant (sys.step s p) = true
      · have haff : cost p <= budget := by omega
        simp only [runBudgetedRepair, runRepaired]
        rw [stepBudgetedRepair_accepts_safe sys repair cost fee s
            budget p hsafe haff,
          stepRepaired_of_safe sys repair s p hsafe]
        exact ih _ _ (by omega)
      · have hunsafe : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp hsafe
        by_cases hrepaired :
            sys.invariant (repair (sys.step s p)) = true
        · have haff : cost p + fee <= budget := by omega
          simp only [runBudgetedRepair, runRepaired]
          rw [stepBudgetedRepair_accepts_repaired sys repair cost
              fee s budget p hunsafe hrepaired haff,
            stepRepaired_of_unsafe_repaired sys repair s p
              hunsafe hrepaired]
          exact ih _ _ (by omega)
        · have hunrepairable :
              sys.invariant (repair (sys.step s p)) = false :=
            Bool.not_eq_true _ |>.mp hrepaired
          simp only [runBudgetedRepair, runRepaired]
          rw [stepBudgetedRepair_rejects_unrepairable sys repair
              cost fee s budget p hunsafe hunrepairable,
            stepRepaired_of_unrepairable sys repair s p hunsafe
              hunrepairable]
          exact ih _ _ (by omega)

/-- Free proposals and a free repair are never budget-blocked:
    at zero cost and zero fee this is the plain repair gate at
    any budget, including zero. -/
theorem runBudgetedRepair_zero_eq_runRepaired {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (ps : List P)
    (s : α) (budget : Nat) :
    (runBudgetedRepair sys repair (fun _ => 0) 0 s budget ps).1
      = runRepaired sys repair s ps :=
  runBudgetedRepair_fst_eq_runRepaired_of_budget_ge sys repair _ 0
    ps s budget (by simp [costSum_zero])

/-- An exhausted budget with positive costs accepts nothing —
    no safe acceptance and no repaired acceptance leaks through
    once the money is gone. -/
theorem runBudgetedRepair_of_budget_zero_pos {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (cost : P -> Nat)
    (fee : Nat) :
    ∀ (ps : List P) (s : α),
    (∀ p ∈ ps, 0 < cost p) ->
    runBudgetedRepair sys repair cost fee s 0 ps = (s, 0) := by
  intro ps
  induction ps with
  | nil => intro s _; rfl
  | cons p rest ih =>
      intro s hpos
      have hp : 0 < cost p := hpos p (by simp)
      simp only [runBudgetedRepair]
      rw [stepBudgetedRepair_rejects_unaffordable sys repair cost
        fee s 0 p hp]
      exact ih s (fun q hq => hpos q (by simp [hq]))

/-- Elevator corollary: any budgeted repair stream keeps the
    coupled interlock invariant, whatever it costs. -/
theorem elevator_budgeted_repair_safe (cost : ElevOp -> Nat)
    (fee : Nat) (ops : List ElevOp) (budget : Nat) :
    elevatorInvariant
      (runBudgetedRepair elevatorSystem elevatorRepair cost fee
        elevatorInit budget ops).1 = true :=
  runBudgetedRepair_preserves elevatorSystem elevatorRepair cost
    fee ops elevatorInit budget (by decide)

/-- Concretely, at unit cost with repair fee 2: `goTo 5` is safe
    (charged 1), `goTo 99` is repaired to floor 20 (charged
    1 + 2), `stop` is safe (charged 1) — budget 5 lands the
    whole stream ending stopped at floor 20 with budget 0.
    With budget 3 the repair no longer fits after `goTo 5`
    (needs 3, has 2), so it is refused whole and uncharged —
    the car does *not* take the unsafe floor 99 at the lower
    price — and `stop` still lands: floor 5, budget 1. -/
example :
    runBudgetedRepair elevatorSystem elevatorRepair (fun _ => 1)
        2 elevatorInit 5 [.goTo 5, .goTo 99, .stop]
      = (⟨20, 0, false, false, false⟩, 0) ∧
    runBudgetedRepair elevatorSystem elevatorRepair (fun _ => 1)
        2 elevatorInit 3 [.goTo 5, .goTo 99, .stop]
      = (⟨5, 0, false, false, false⟩, 1) := by
  decide

/-- An adversarial repair still cannot smuggle an unsafe state
    in, however large the budget: unrepairable means rejected
    and uncharged. -/
example :
    stepBudgetedRepair elevatorSystem
        (fun _ => ⟨99, 99, true, true, true⟩) (fun _ => 1) 2
        elevatorInit 100 (.goTo 99)
      = (elevatorInit, 100) := by
  decide

#check stepBudgetedRepair_accepts_repaired
#check budgetedRepair_fee_charged
#check stepBudgetedRepair_rejects_repair_unaffordable
#check runBudgetedRepair_preserves
#check runBudgetedRepair_budget_le
#check runBudgetedRepair_id_eq_runBudgeted
#check runBudgetedRepair_fst_eq_runRepaired_of_budget_ge
