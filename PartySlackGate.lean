import PartyWaitToCountGate

/-! Phase 188: Party slack gate — the exact
unspent headroom inside the current budget, dual
to Phase 186/187's wait for more.

`budgetSlack f seen rivals budget` is `budget`
minus the minimum budget that already admits the
currently admitted count: budget that can be cut
without losing anyone. The minimum plus the slack
is exactly the budget (`minBudget_add_budgetSlack`),
zero slack is exactly sitting on the minimum
(`budgetSlack_eq_zero_iff`), and the headline
conservation law (`slack_add_waitToNext_eq_stepPrice`)
splits the next step price exactly into slack
already in hand plus wait still to pay — so slack
alone is always strictly below the step price
(`budgetSlack_lt_stepPrice_of_length_lt`) and the
wait is the step price minus the slack
(`waitToNext_eq_stepPrice_sub_slack`). Cutting
exactly the slack keeps the count
(`length_sub_budgetSlack`), cutting one more drops
below it (`length_sub_budgetSlack_succ_lt`), and
adding budget below the wait grows the slack by
exactly that amount (`budgetSlack_add_of_lt_wait`).
Concretely (`party_slack_concrete`) the party-1
replay list at budget 3 has slack 3, cutting it
all still admits both rivals, and the multi-core
stays at least 1.

Honest scope: slack is over budgets for the
listed rivals in the given order under the
marginal-total price against the listed seen
set — exact headroom behaviour of this admission
problem, not a claim that an efficient rule finds
the cheapest set, and not a claim about wall-clock
or token headroom. Off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent. Real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-187 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made.
-/

/-- The exact budget that can be cut without
    losing anyone: current budget minus the
    minimum budget for the currently admitted
    count. -/
def budgetSlack
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) : Nat :=
  budget - minBudgetForCount f seen rivals
    (optimalAdmit f seen rivals budget).length

/-- The minimum budget for the current count
    never exceeds the current budget. -/
theorem minBudget_length_le_budget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    minBudgetForCount f seen rivals
        (optimalAdmit f seen rivals budget).length
      ≤ budget :=
  (le_optimalAdmit_length_iff_minBudget_le
    f seen rivals
    (optimalAdmit_length_le f seen rivals budget)
    budget).mp (Nat.le_refl _)

/-- No slack is lost in the accounting: minimum
    plus slack is exactly the budget. -/
theorem minBudget_add_budgetSlack
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    minBudgetForCount f seen rivals
          (optimalAdmit f seen rivals budget).length
        + budgetSlack f seen rivals budget
      = budget := by
  unfold budgetSlack
  have h := minBudget_length_le_budget
    f seen rivals budget
  omega

/-- Zero slack is exactly sitting on the minimum
    budget for the current count. -/
theorem budgetSlack_eq_zero_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    budgetSlack f seen rivals budget = 0
      ↔ budget = minBudgetForCount f seen rivals
          (optimalAdmit f seen rivals
            budget).length := by
  unfold budgetSlack
  have h := minBudget_length_le_budget
    f seen rivals budget
  omega

/-- Headline conservation law: below full
    admission, the next step price splits exactly
    into slack already in hand plus wait still to
    pay. -/
theorem slack_add_waitToNext_eq_stepPrice
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    budgetSlack f seen rivals budget
        + waitToNext f seen rivals budget
      = stepPrice f seen rivals
          (optimalAdmit f seen rivals
            budget).length := by
  have h1 := minBudget_add_budgetSlack
    f seen rivals budget
  have h2 := budget_add_waitToNext f seen rivals hb
  have h3 := minBudget_add_stepPrice f seen rivals hb
  omega

/-- Slack alone never covers the next step:
    some wait always remains below full
    admission. -/
theorem budgetSlack_lt_stepPrice_of_length_lt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    budgetSlack f seen rivals budget
      < stepPrice f seen rivals
          (optimalAdmit f seen rivals
            budget).length := by
  have h1 := slack_add_waitToNext_eq_stepPrice
    f seen rivals hb
  have h2 := waitToNext_pos_of_length_lt
    f seen rivals hb
  omega

/-- The wait is exactly the step price minus the
    slack already in hand. -/
theorem waitToNext_eq_stepPrice_sub_slack
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    waitToNext f seen rivals budget
      = stepPrice f seen rivals
            (optimalAdmit f seen rivals
              budget).length
          - budgetSlack f seen rivals budget := by
  have h1 := slack_add_waitToNext_eq_stepPrice
    f seen rivals hb
  omega

/-- Cutting exactly the slack keeps the admitted
    count: the slack is exactly the removable
    headroom. -/
theorem length_sub_budgetSlack
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    (optimalAdmit f seen rivals
        (budget - budgetSlack f seen rivals
          budget)).length
      = (optimalAdmit f seen rivals budget).length := by
  have hmin := minBudget_length_le_budget
    f seen rivals budget
  have hcut : budget - budgetSlack f seen rivals
        budget
      = minBudgetForCount f seen rivals
          (optimalAdmit f seen rivals
            budget).length := by
    unfold budgetSlack
    omega
  rw [hcut]
  apply Nat.le_antisymm
  · exact optimalAdmit_length_mono_budget
      f seen rivals hmin
  · exact minBudgetForCount_admits f seen rivals
      (optimalAdmit_length_le f seen rivals budget)

/-- Cutting one more than the slack drops below
    the current count, when there is budget below
    the minimum to cut into. -/
theorem length_sub_budgetSlack_succ_lt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (h : budgetSlack f seen rivals budget < budget) :
    (optimalAdmit f seen rivals
        (budget - (budgetSlack f seen rivals
          budget + 1))).length
      < (optimalAdmit f seen rivals budget).length := by
  have hmin := minBudget_length_le_budget
    f seen rivals budget
  have hcut : budget - (budgetSlack f seen rivals
        budget + 1)
      < minBudgetForCount f seen rivals
          (optimalAdmit f seen rivals
            budget).length := by
    unfold budgetSlack at h ⊢
    omega
  refine Nat.lt_of_not_le ?_
  intro hcon
  have := (le_optimalAdmit_length_iff_minBudget_le
    f seen rivals
    (optimalAdmit_length_le f seen rivals budget)
    _).mp hcon
  omega

/-- Adding budget below the wait grows the slack
    by exactly that amount: nothing is admitted,
    everything becomes headroom. -/
theorem budgetSlack_add_of_lt_wait
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget d : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length)
    (hd : d < waitToNext f seen rivals budget) :
    budgetSlack f seen rivals (budget + d)
      = budgetSlack f seen rivals budget + d := by
  have hlen := length_add_eq_of_lt_wait
    f seen rivals hb hd
  have hmin := minBudget_length_le_budget
    f seen rivals budget
  unfold budgetSlack
  rw [hlen]
  omega

/-- Concretely: the party-1 replay list at budget
    3 has slack 3, cutting it all still admits
    both rivals, and the multi-core stays at
    least 1. -/
theorem party_slack_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ budgetSlack [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 3 = 3
      ∧ (optimalAdmit [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]]
          (3 - budgetSlack [p, p] [[p, p], [p, p]]
            [[p, p], [p, p]] 3)).length = 2
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, _, _, hsum, _, hcore⟩ :=
    party_step_price_concrete
  have hmin2 : minBudgetForCount [p, p]
        [[p, p], [p, p]] [[p, p], [p, p]] 2 = 0 := by
    have h := stepPriceSum_eq_minBudget
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
      2 (by simp)
    omega
  have hlen3 : (optimalAdmit [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 3).length = 2 := by
    apply Nat.le_antisymm
    · have h := optimalAdmit_length_le
        [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 3
      simp at h
      omega
    · exact (le_optimalAdmit_length_iff_minBudget_le
        [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
        (by simp) 3).mpr (by omega)
  have hslack : budgetSlack [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 3 = 3 := by
    unfold budgetSlack
    rw [hlen3, hmin2]
  have hcut := length_sub_budgetSlack
    [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 3
  rw [hlen3] at hcut
  exact ⟨p, hp, hverdict, hslack, hcut, hcore⟩

#print axioms minBudget_length_le_budget
#print axioms minBudget_add_budgetSlack
#print axioms budgetSlack_eq_zero_iff
#print axioms slack_add_waitToNext_eq_stepPrice
#print axioms budgetSlack_lt_stepPrice_of_length_lt
#print axioms waitToNext_eq_stepPrice_sub_slack
#print axioms length_sub_budgetSlack
#print axioms length_sub_budgetSlack_succ_lt
#print axioms budgetSlack_add_of_lt_wait
#print axioms party_slack_concrete
