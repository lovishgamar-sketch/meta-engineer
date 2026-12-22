import PartyWaitGate

/-! Phase 187: Party wait-to-count gate — the exact
extra budget needed to reach any target admitted
count, generalising Phase 186's wait for the next
rival.

`waitToCount f seen rivals budget k` is the extra
budget beyond `budget` needed before at least `k`
rivals are admitted (0 once `k` are already in).
Zero wait is exactly already having `k`
(`waitToCount_eq_zero_iff`), below the target the
budget plus the wait lands exactly on `k`'s
minimum budget with no slack
(`budget_add_waitToCount_of_length_lt`), and the
headline least-wait law says extra budget `d`
reaches `k` iff `d` is at least the wait
(`le_length_add_iff_waitToCount_le`) — in
particular paying exactly the wait always reaches
`k` (`le_length_add_waitToCount`). The wait is
monotone in the target count
(`waitToCount_mono_count`), antitone in the
current budget (`waitToCount_antitone_budget`),
and counts down exactly as budget is added
(`waitToCount_add_budget`). Phase 186's
`waitToNext` is the special case of target
`length + 1` (`waitToNext_eq_waitToCount_succ`),
and the wait for full admission never exceeds the
unspent marginal total
(`waitToCount_full_le_total_sub`). Concretely
(`party_wait_to_count_concrete`) the party-1
replay list needs zero extra budget beyond 3 to
have both rivals, paying that wait keeps both
admitted, and it keeps a multi-core of at least 1.

Honest scope: waits are over budgets for the
listed rivals in the given order under the
marginal-total price against the listed seen
set — exact waiting behaviour of this admission
problem, not a claim that an efficient rule finds
the cheapest set, and not a claim about wall-clock
or token waiting time. Off-record or
unlisted-family equivocation is not priced here,
ids can be shared or multiplied, and no real
stake is slashed or spent. Real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-186 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made.
-/

/-- The exact extra budget beyond `budget` needed
    before at least `k` rivals are admitted; 0
    once `k` are already in. -/
def waitToCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget k : Nat) : Nat :=
  minBudgetForCount f seen rivals k - budget

/-- Zero wait is exactly already having the target
    count admitted. -/
theorem waitToCount_eq_zero_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat} (hk : k ≤ rivals.length) :
    waitToCount f seen rivals budget k = 0
      ↔ k ≤ (optimalAdmit f seen rivals
          budget).length := by
  unfold waitToCount
  have h := le_optimalAdmit_length_iff_minBudget_le
    f seen rivals hk budget
  omega

/-- Below the target count, the current budget is
    still strictly short of the target's minimum
    budget. -/
theorem budget_lt_minBudget_of_length_lt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat} (hk : k ≤ rivals.length)
    (hlt : (optimalAdmit f seen rivals budget).length
      < k) :
    budget < minBudgetForCount f seen rivals k := by
  by_cases hlt' : budget
      < minBudgetForCount f seen rivals k
  · exact hlt'
  · have hle : minBudgetForCount f seen rivals k
        ≤ budget := by omega
    have := (le_optimalAdmit_length_iff_minBudget_le
      f seen rivals hk budget).mpr hle
    omega

/-- No slack in the wait: below the target, budget
    plus wait is exactly the target's minimum
    budget. -/
theorem budget_add_waitToCount_of_length_lt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat} (hk : k ≤ rivals.length)
    (hlt : (optimalAdmit f seen rivals budget).length
      < k) :
    budget + waitToCount f seen rivals budget k
      = minBudgetForCount f seen rivals k := by
  unfold waitToCount
  have h := budget_lt_minBudget_of_length_lt
    f seen rivals hk hlt
  omega

/-- Headline least-wait law: extra budget `d`
    reaches the target count `k` iff `d` is at
    least the wait. The wait is the exact minimal
    price of reaching `k`. -/
theorem le_length_add_iff_waitToCount_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat} (hk : k ≤ rivals.length)
    (d : Nat) :
    k ≤ (optimalAdmit f seen rivals
        (budget + d)).length
      ↔ waitToCount f seen rivals budget k ≤ d := by
  unfold waitToCount
  have h := le_optimalAdmit_length_iff_minBudget_le
    f seen rivals hk (budget + d)
  omega

/-- Paying exactly the wait always reaches the
    target count. -/
theorem le_length_add_waitToCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k : Nat} (hk : k ≤ rivals.length) :
    k ≤ (optimalAdmit f seen rivals
        (budget + waitToCount f seen rivals
          budget k)).length :=
  (le_length_add_iff_waitToCount_le
    f seen rivals hk _).mpr (Nat.le_refl _)

/-- A larger target count never has a shorter
    wait. -/
theorem waitToCount_mono_count
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget k k' : Nat} (hk' : k' ≤ rivals.length)
    (hle : k ≤ k') :
    waitToCount f seen rivals budget k
      ≤ waitToCount f seen rivals budget k' := by
  unfold waitToCount
  have h := minBudgetForCount_mono_count
    f seen rivals hk' hle
  omega

/-- A larger current budget never has a longer
    wait for the same target. -/
theorem waitToCount_antitone_budget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget budget' k : Nat}
    (hle : budget ≤ budget') :
    waitToCount f seen rivals budget' k
      ≤ waitToCount f seen rivals budget k := by
  unfold waitToCount
  omega

/-- The wait counts down exactly as budget is
    added: after `d` more budget, the remaining
    wait is the old wait minus `d`. -/
theorem waitToCount_add_budget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget k d : Nat) :
    waitToCount f seen rivals (budget + d) k
      = waitToCount f seen rivals budget k - d := by
  unfold waitToCount
  omega

/-- Phase 186's wait for the next rival is the
    special case of waiting for target
    `length + 1`. -/
theorem waitToNext_eq_waitToCount_succ
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    waitToNext f seen rivals budget
      = waitToCount f seen rivals budget
          ((optimalAdmit f seen rivals
            budget).length + 1) := by
  unfold waitToNext waitToCount
  simp only [hb, ↓reduceIte]

/-- The wait for full admission never exceeds the
    marginal total still unspent. -/
theorem waitToCount_full_le_total_sub
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    waitToCount f seen rivals budget rivals.length
      ≤ marginalTotal f seen rivals - budget := by
  unfold waitToCount
  have h := minBudgetForCount_le_total
    f seen rivals (Nat.le_refl _)
  omega

/-- Concretely: the party-1 replay list needs zero
    extra budget beyond 3 to have both rivals,
    paying that wait keeps both admitted, and the
    multi-core stays at least 1. -/
theorem party_wait_to_count_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ waitToCount [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 3 2 = 0
      ∧ 2 ≤ (optimalAdmit [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]]
          (3 + waitToCount [p, p] [[p, p], [p, p]]
            [[p, p], [p, p]] 3 2)).length
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hwait, _, hcore⟩ :=
    party_wait_concrete
  have hlen3 : (optimalAdmit [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 3).length = 2 :=
    (waitToNext_eq_zero_iff_length_eq
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 3).mp
      hwait
  have hwait2 : waitToCount [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 3 2 = 0 :=
    (waitToCount_eq_zero_iff
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
      (by simp)).mpr (by omega)
  have hreach := le_length_add_waitToCount
    [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
    (budget := 3) (k := 2) (by simp)
  exact ⟨p, hp, hverdict, hwait2, hreach, hcore⟩

#print axioms waitToCount_eq_zero_iff
#print axioms budget_lt_minBudget_of_length_lt
#print axioms budget_add_waitToCount_of_length_lt
#print axioms le_length_add_iff_waitToCount_le
#print axioms le_length_add_waitToCount
#print axioms waitToCount_mono_count
#print axioms waitToCount_antitone_budget
#print axioms waitToCount_add_budget
#print axioms waitToNext_eq_waitToCount_succ
#print axioms waitToCount_full_le_total_sub
#print axioms party_wait_to_count_concrete
