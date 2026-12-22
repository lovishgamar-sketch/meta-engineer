import PartyCheapestWitnessGate

/-! Phase 181: Party frontier-exact gate — every
budget lies in exactly one minimum-budget interval,
and that interval names the exact admitted count.

Phase 179 priced each count (`minBudgetForCount`)
and Phase 180 showed a cheapest sublist attains
each price. This phase closes the frontier: for
`k` below the rival count, optimal admission
admits exactly `k` rivals iff the budget is at
least the minimum for `k` and below the minimum
for `k + 1`
(`optimalAdmit_length_eq_iff_interval`). So the
intervals `[minBudget k, minBudget (k+1))`
partition all budgets that do not admit everyone,
with no gap and no overlap
(`exists_interval_of_length_lt`,
`interval_unique`), and at or above the full
minimum everyone is admitted
(`optimalAdmit_length_eq_full_of_min_le`). A flat
frontier step (`minBudget (k+1) = minBudget k`)
holds iff the minimum budget for `k` already
admits `k + 1` (`minBudget_succ_eq_iff_admits_succ`),
in which case the `k` interval is empty
(`interval_empty_of_flat_step`). A cheapest
sublist is affordable iff the budget reaches its
count's minimum (`isCheapest_affordable_iff`), so
below that minimum no cheapest set fits
(`not_isCheapest_affordable_below_minBudget`).
The endpoints are exact: the empty set is the
unique cheapest 0-sublist (`isCheapest_zero_iff`)
and the whole sequence is the unique cheapest
full sublist (`isCheapest_full_iff`). Concretely
(`party_frontier_exact_concrete`) the party-1
replay list at budget 0 admits both rivals, its
full minimum is 0, and the whole list is its
unique cheapest 2-sublist.

Honest scope: exactness is over sublists of the
listed rivals in the given order under the
marginal-total price against the listed seen
set — an exact budget/count frontier for this
admission problem, not a claim that an efficient
rule finds the cheapest set. Off-record or
unlisted-family equivocation is not priced here,
ids can be shared or multiplied, and no real
stake is slashed or spent. Real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-180 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- Inside the `k` interval, optimal admission
    admits exactly `k`: at least `k` by the
    threshold law, at most `k` below the next
    minimum. -/
theorem optimalAdmit_length_eq_of_interval
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k budget : Nat} (hk : k ≤ rivals.length)
    (hlo : minBudgetForCount f seen rivals k
      ≤ budget)
    (hhi : budget
      < minBudgetForCount f seen rivals (k + 1)) :
    (optimalAdmit f seen rivals budget).length
      = k :=
  Nat.le_antisymm
    (optimalAdmit_length_le_of_budget_lt_minBudget_succ
      f seen rivals hhi)
    ((le_optimalAdmit_length_iff_minBudget_le
      f seen rivals hk budget).mpr hlo)

/-- Headline: below the full rival count, the
    admitted count is exactly `k` iff the budget
    lies in the `k` minimum-budget interval. -/
theorem optimalAdmit_length_eq_iff_interval
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k budget : Nat} (hk : k < rivals.length) :
    (optimalAdmit f seen rivals budget).length = k
      ↔ minBudgetForCount f seen rivals k ≤ budget
        ∧ budget
          < minBudgetForCount f seen rivals (k + 1) := by
  constructor
  · intro hlen
    refine ⟨?_, ?_⟩
    · exact minBudgetForCount_le_of_admits
        f seen rivals (Nat.le_of_eq hlen.symm)
    · by_cases hnot : budget
          < minBudgetForCount f seen rivals (k + 1)
      · exact hnot
      · have hsucc : k + 1
            ≤ (optimalAdmit f seen rivals
              budget).length :=
          (le_optimalAdmit_length_iff_minBudget_le
            f seen rivals hk budget).mpr
            (Nat.le_of_not_lt hnot)
        omega
  · rintro ⟨hlo, hhi⟩
    exact optimalAdmit_length_eq_of_interval
      f seen rivals (Nat.le_of_lt hk) hlo hhi

/-- Every budget that does not admit everyone
    lies in the interval of its own admitted
    count: the intervals cover all such budgets. -/
theorem exists_interval_of_length_lt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat)
    (hlt : (optimalAdmit f seen rivals
        budget).length < rivals.length) :
    minBudgetForCount f seen rivals
        (optimalAdmit f seen rivals budget).length
      ≤ budget
    ∧ budget < minBudgetForCount f seen rivals
        ((optimalAdmit f seen rivals
          budget).length + 1) :=
  (optimalAdmit_length_eq_iff_interval
    f seen rivals hlt).mp rfl

/-- No budget lies in two different intervals:
    the frontier partition has no overlap. -/
theorem interval_unique
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k j budget : Nat}
    (hk : k < rivals.length)
    (hj : j < rivals.length)
    (hki : minBudgetForCount f seen rivals k
        ≤ budget
      ∧ budget
        < minBudgetForCount f seen rivals (k + 1))
    (hji : minBudgetForCount f seen rivals j
        ≤ budget
      ∧ budget
        < minBudgetForCount f seen rivals (j + 1)) :
    k = j := by
  have h1 :=
    (optimalAdmit_length_eq_iff_interval
      f seen rivals hk).mpr hki
  have h2 :=
    (optimalAdmit_length_eq_iff_interval
      f seen rivals hj).mpr hji
  omega

/-- At or above the full minimum budget, optimal
    admission admits every rival. -/
theorem optimalAdmit_length_eq_full_of_min_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hlo : minBudgetForCount f seen rivals
        rivals.length ≤ budget) :
    (optimalAdmit f seen rivals budget).length
      = rivals.length :=
  Nat.le_antisymm
    (optimalAdmit_length_le f seen rivals budget)
    ((le_optimalAdmit_length_iff_minBudget_le
      f seen rivals (Nat.le_refl _) budget).mpr hlo)

/-- A flat frontier step holds iff the minimum
    budget for `k` already admits `k + 1` rivals:
    the extra rival is free at that price. -/
theorem minBudget_succ_eq_iff_admits_succ
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k + 1 ≤ rivals.length) :
    minBudgetForCount f seen rivals (k + 1)
        = minBudgetForCount f seen rivals k
      ↔ k + 1 ≤ (optimalAdmit f seen rivals
          (minBudgetForCount f seen rivals k)).length := by
  constructor
  · intro hflat
    exact (le_optimalAdmit_length_iff_minBudget_le
      f seen rivals hk _).mpr (Nat.le_of_eq hflat)
  · intro hadmits
    apply Nat.le_antisymm
    · exact minBudgetForCount_le_of_admits
        f seen rivals hadmits
    · exact minBudgetForCount_mono_count
        f seen rivals hk (Nat.le_succ k)

/-- A flat step makes the `k` interval empty:
    no budget admits exactly `k` when `k + 1`
    costs no more than `k`. -/
theorem interval_empty_of_flat_step
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k budget : Nat}
    (hflat : minBudgetForCount f seen rivals (k + 1)
      = minBudgetForCount f seen rivals k) :
    ¬ (minBudgetForCount f seen rivals k ≤ budget
      ∧ budget
        < minBudgetForCount f seen rivals (k + 1)) := by
  rintro ⟨hlo, hhi⟩
  omega

/-- A cheapest sublist is affordable iff the
    budget reaches its count's minimum budget. -/
theorem isCheapest_affordable_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k budget : Nat} (hk : k ≤ rivals.length)
    {b : List (List QuorumPresentation)}
    (hb : IsCheapestSublist f seen rivals k b) :
    affordableSequence f seen b budget
      ↔ minBudgetForCount f seen rivals k
        ≤ budget := by
  unfold affordableSequence
  rw [isCheapestSublist_marginalTotal_eq
    f seen rivals hk hb]

/-- Below the minimum, no cheapest sublist of
    that count fits the budget. -/
theorem not_isCheapest_affordable_below_minBudget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k budget : Nat} (hk : k ≤ rivals.length)
    {b : List (List QuorumPresentation)}
    (hb : IsCheapestSublist f seen rivals k b)
    (hlt : budget
      < minBudgetForCount f seen rivals k) :
    ¬ affordableSequence f seen b budget :=
  fun haff =>
    Nat.not_lt.mpr
      ((isCheapest_affordable_iff f seen rivals
        hk hb).mp haff) hlt

/-- The empty set is the unique cheapest
    0-sublist. -/
theorem isCheapest_zero_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {b : List (List QuorumPresentation)} :
    IsCheapestSublist f seen rivals 0 b ↔ b = [] := by
  constructor
  · intro hb
    cases b with
    | nil => rfl
    | cons _ _ => exact (Nat.succ_ne_zero _ hb.2.1).elim
  · intro hb
    subst hb
    refine ⟨by induction rivals with
      | nil => exact List.Sublist.slnil
      | cons a r ih => exact List.Sublist.cons a ih,
      rfl, fun c _ hclen => ?_⟩
    cases c with
    | nil => exact Nat.le_refl _
    | cons _ _ => exact (Nat.succ_ne_zero _ hclen).elim

/-- The whole sequence is the unique cheapest
    full-length sublist. -/
theorem isCheapest_full_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {b : List (List QuorumPresentation)} :
    IsCheapestSublist f seen rivals rivals.length b
      ↔ b = rivals := by
  constructor
  · intro hb
    exact hb.1.eq_of_length hb.2.1
  · intro hb
    rw [hb]
    refine ⟨List.Sublist.refl _, rfl,
      fun c hc hclen => ?_⟩
    have hc' : c = rivals := hc.eq_of_length hclen
    rw [hc']
    exact Nat.le_refl _

/-- Concretely: the party-1 replay list at budget
    0 admits both rivals, its full minimum budget
    is 0, and the whole list is its unique
    cheapest 2-sublist, keeping a multi-core of
    at least 1. -/
theorem party_frontier_exact_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ (optimalAdmit [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 0).length = 2
      ∧ minBudgetForCount [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 2 = 0
      ∧ IsCheapestSublist [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 2 [[p, p], [p, p]]
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hmin, hcore⟩ :=
    party_min_budget_concrete
  refine ⟨p, hp, hverdict, ?_, hmin, ?_, hcore⟩
  · have h := optimalAdmit_length_eq_full_of_min_le
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
      (budget := 0) (by simpa using Nat.le_of_eq hmin)
    simpa using h
  · exact (isCheapest_full_iff [p, p]
      [[p, p], [p, p]] [[p, p], [p, p]]).mpr rfl

#print axioms optimalAdmit_length_eq_of_interval
#print axioms optimalAdmit_length_eq_iff_interval
#print axioms exists_interval_of_length_lt
#print axioms interval_unique
#print axioms optimalAdmit_length_eq_full_of_min_le
#print axioms minBudget_succ_eq_iff_admits_succ
#print axioms interval_empty_of_flat_step
#print axioms isCheapest_affordable_iff
#print axioms not_isCheapest_affordable_below_minBudget
#print axioms isCheapest_zero_iff
#print axioms isCheapest_full_iff
#print axioms party_frontier_exact_concrete
