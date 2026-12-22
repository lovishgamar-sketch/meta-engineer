import PartySlackGate

/-! Phase 189: Party cut gate — the exact maximum
budget cut that still keeps a chosen count
admitted, generalising Phase 188's slack (the cut
that keeps the current count) the way Phase 187
generalised the wait.

`cutToCount f seen rivals budget k` is `budget`
minus the minimum budget for `k`: the most that can
be removed while at least `k` stay admitted. The
minimum plus the cut is exactly the budget
(`minBudget_add_cutToCount`), the cut for the
current count is exactly the slack
(`cutToCount_current_eq_slack`), the cut for zero
is the whole budget (`cutToCount_zero`), and
keeping more rivals never allows a larger cut
(`cutToCount_antitone_count`), so slack is the
smallest cut among counts already admitted
(`slack_le_cutToCount_of_le_length`). The headline
greatest-cut law says a cut `d` within the
budget keeps `k` admitted iff `d` is at most
the cut
(`le_length_sub_iff_cut_le`) — in particular
cutting exactly the cut keeps `k`
(`le_length_sub_cutToCount`) and cutting one more
drops below `k` whenever there is budget below
`k`'s minimum to cut into
(`length_sub_cut_succ_lt`). Slack plus the wait to
any higher target is exactly the gap between the
two minimum budgets
(`slack_add_waitToCount_eq_min_sub_min`).
Concretely (`party_cut_concrete`) the party-1
replay list at budget 3 can cut all 3 and still
keep both rivals, and the multi-core stays at
least 1.

Honest scope: cuts are over budgets for the listed
rivals in the given order under the marginal-total
price against the listed seen set — exact
removable-headroom behaviour of this admission
problem, not a claim that an efficient rule finds
the cheapest set, and not a claim about wall-clock
or token savings. Off-record or unlisted-family
equivocation is not priced here, ids can be shared
or multiplied, and no real stake is slashed or
spent. Real lodgement, uncontrolled parties/clock,
no off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-188 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority
claim is made.
-/

/-- The exact maximum budget that can be cut while
    at least `k` rivals stay admitted: current
    budget minus the minimum budget for `k`. -/
def cutToCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget k : Nat) : Nat :=
  budget - minBudgetForCount f seen rivals k

/-- The minimum budget for any count already
    admitted never exceeds the current budget. -/
theorem minBudget_le_of_le_length
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat}
    (hk : k ≤ (optimalAdmit f seen rivals
      budget).length) :
    minBudgetForCount f seen rivals k ≤ budget :=
  (le_optimalAdmit_length_iff_minBudget_le
    f seen rivals
    (Nat.le_trans hk
      (optimalAdmit_length_le f seen rivals budget))
    budget).mp hk

/-- No budget is lost in the accounting: for a
    count already admitted, its minimum plus the
    cut is exactly the budget. -/
theorem minBudget_add_cutToCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat}
    (hk : k ≤ (optimalAdmit f seen rivals
      budget).length) :
    minBudgetForCount f seen rivals k
        + cutToCount f seen rivals budget k
      = budget := by
  unfold cutToCount
  have h := minBudget_le_of_le_length
    f seen rivals hk
  omega

/-- Phase 188's slack is the special case of the
    cut that keeps the current count. -/
theorem cutToCount_current_eq_slack
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    cutToCount f seen rivals budget
        (optimalAdmit f seen rivals budget).length
      = budgetSlack f seen rivals budget := rfl

/-- Keeping nobody allows cutting the whole
    budget. -/
theorem cutToCount_zero
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    cutToCount f seen rivals budget 0 = budget := by
  unfold cutToCount
  rw [minBudgetForCount_zero]
  omega

/-- Keeping more rivals never allows a larger cut:
    the cut is antitone in the kept count. -/
theorem cutToCount_antitone_count
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k k' : Nat} (hk' : k' ≤ rivals.length)
    (hle : k ≤ k') :
    cutToCount f seen rivals budget k'
      ≤ cutToCount f seen rivals budget k := by
  unfold cutToCount
  have h := minBudgetForCount_mono_count
    f seen rivals hk' hle
  omega

/-- Slack is the smallest cut among counts already
    admitted: any lower kept count allows at least
    as much cutting. -/
theorem slack_le_cutToCount_of_le_length
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat}
    (hk : k ≤ (optimalAdmit f seen rivals
      budget).length) :
    budgetSlack f seen rivals budget
      ≤ cutToCount f seen rivals budget k := by
  rw [← cutToCount_current_eq_slack]
  exact cutToCount_antitone_count f seen rivals
    (optimalAdmit_length_le f seen rivals budget) hk

/-- Headline greatest-cut law: for a count already
    admitted, cutting `d` within the budget keeps
    it admitted iff `d` is at most the cut. The cut is the exact
    maximal removable headroom for `k`. -/
theorem le_length_sub_iff_cut_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k d : Nat}
    (hk : k ≤ (optimalAdmit f seen rivals
      budget).length) (hd : d ≤ budget) :
    k ≤ (optimalAdmit f seen rivals
        (budget - d)).length
      ↔ d ≤ cutToCount f seen rivals budget k := by
  have hkr : k ≤ rivals.length :=
    Nat.le_trans hk
      (optimalAdmit_length_le f seen rivals budget)
  have hmin := minBudget_le_of_le_length
    f seen rivals hk
  have h := le_optimalAdmit_length_iff_minBudget_le
    f seen rivals hkr (budget - d)
  unfold cutToCount
  constructor
  · intro hle
    have := h.mp hle
    omega
  · intro hd
    apply h.mpr
    omega

/-- Cutting exactly the cut keeps the count
    admitted. -/
theorem le_length_sub_cutToCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat}
    (hk : k ≤ (optimalAdmit f seen rivals
      budget).length) :
    k ≤ (optimalAdmit f seen rivals
        (budget - cutToCount f seen rivals
          budget k)).length :=
  (le_length_sub_iff_cut_le f seen rivals hk
    (Nat.sub_le _ _)).mpr (Nat.le_refl _)

/-- Cutting one more than the cut drops below the
    kept count, when there is budget below its
    minimum to cut into. -/
theorem length_sub_cut_succ_lt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat}
    (hk : k ≤ (optimalAdmit f seen rivals
      budget).length)
    (h : cutToCount f seen rivals budget k
      < budget) :
    (optimalAdmit f seen rivals
        (budget - (cutToCount f seen rivals
          budget k + 1))).length < k := by
  refine Nat.lt_of_not_le ?_
  intro hcon
  have := (le_length_sub_iff_cut_le
    f seen rivals hk h).mp hcon
  omega

/-- Generalised conservation: slack already in
    hand plus the wait to any higher target is
    exactly the gap between the target's and the
    current count's minimum budgets. -/
theorem slack_add_waitToCount_eq_min_sub_min
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat} (hk : k ≤ rivals.length)
    (hlt : (optimalAdmit f seen rivals budget).length
      < k) :
    budgetSlack f seen rivals budget
        + waitToCount f seen rivals budget k
      = minBudgetForCount f seen rivals k
          - minBudgetForCount f seen rivals
              (optimalAdmit f seen rivals
                budget).length := by
  have h1 := minBudget_add_budgetSlack
    f seen rivals budget
  have h2 := budget_add_waitToCount_of_length_lt
    f seen rivals hk hlt
  omega

/-- Concretely: the party-1 replay list at budget
    3 can cut all 3 and still keep both rivals,
    cutting for zero is the whole budget, and the
    multi-core stays at least 1. -/
theorem party_cut_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ cutToCount [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 3 2 = 3
      ∧ cutToCount [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 3 0 = 3
      ∧ 2 ≤ (optimalAdmit [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]]
          (3 - cutToCount [p, p] [[p, p], [p, p]]
            [[p, p], [p, p]] 3 2)).length
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hslack, hcutlen,
    hcore⟩ := party_slack_concrete
  have hlen3 : (optimalAdmit [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 3).length = 2 := by
    have h := length_sub_budgetSlack
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 3
    rw [hslack] at h
    rw [hslack] at hcutlen
    omega
  have hcut : cutToCount [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 3 2 = 3 := by
    have h := cutToCount_current_eq_slack
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 3
    rw [hlen3, hslack] at h
    exact h
  have hkeep := le_length_sub_cutToCount
    [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
    (budget := 3) (k := 2) (by omega)
  exact ⟨p, hp, hverdict, hcut,
    cutToCount_zero _ _ _ _, hkeep, hcore⟩

#print axioms minBudget_le_of_le_length
#print axioms minBudget_add_cutToCount
#print axioms cutToCount_current_eq_slack
#print axioms cutToCount_zero
#print axioms cutToCount_antitone_count
#print axioms slack_le_cutToCount_of_le_length
#print axioms le_length_sub_iff_cut_le
#print axioms le_length_sub_cutToCount
#print axioms length_sub_cut_succ_lt
#print axioms slack_add_waitToCount_eq_min_sub_min
#print axioms party_cut_concrete
