import PartyOptimalAdmissionGate

/-! Phase 179: Party minimum-budget gate —
the exact cheapest budget that admits `k`
rivals.

Phase 178 fixed, for a given budget, the exact
maximum number of rivals any affordable sublist
can admit. This phase inverts that question,
which is the form a cost claim needs: given a
target count `k`, what is the cheapest budget
that admits `k` rivals, and is that price exact?

First the count is characterised exactly
(`le_optimalAdmit_length_iff`): `k` is at most
the optimal length at a budget iff some
affordable sublist of the rivals has length
exactly `k` — the forward direction takes a
prefix of the optimal list, which stays
affordable (`affordable_prefix`), so every
count below the optimum is attainable, not
just the optimum itself. At the whole
sequence's marginal total everything is
admitted (`optimalAdmit_at_total_budget`), so
every `k` up to the rival count is attainable
at some budget no larger than that total
(`exists_budget_admits_of_le_length`).

`minBudgetForCount` is that cheapest budget.
The headline is the threshold law
(`le_optimalAdmit_length_iff_minBudget_le`):
for `k` within the rival count, a budget
admits `k` rivals iff it is at least
`minBudgetForCount` — no cheaper budget works
(`not_exists_affordable_length_k_below_minBudget`:
below the minimum there is no affordable
sublist of length `k` at all), and the minimum
itself works (`minBudgetForCount_admits`). The
minimum never exceeds the whole sequence's
marginal total (`minBudgetForCount_le_total`),
is zero for `k = 0`
(`minBudgetForCount_zero`), and never decreases
as the target count grows
(`minBudgetForCount_mono_count`). Concretely
(`party_min_budget_concrete`) admitting both
rivals on the party-1 replay list costs a
minimum budget of exactly 0 and keeps a
multi-core of at least 1.

Honest scope: the minimum is over budgets for
sublists of the listed rivals in the given
order under the marginal-total price against
the listed seen set — an exact price for this
admission problem, not a claim that any
efficient rule finds the attaining sublist, and
`minBudgetForCount` is a computable bounded
search over budgets up to that total, not a
claimed efficient algorithm.
Off-record or unlisted-family equivocation is
not priced here, ids can be shared or
multiplied, and no real stake is slashed or
spent. Real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-178 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- Every count up to the optimum is attainable:
    a prefix of the optimally admitted list is
    an affordable sublist of exactly that
    length. -/
theorem exists_affordable_sublist_length_of_le_optimal
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget k : Nat)
    (hk : k
      ≤ (optimalAdmit f seen rivals budget).length) :
    ∃ b : List (List QuorumPresentation),
      List.Sublist b rivals
      ∧ affordableSequence f seen b budget
      ∧ b.length = k := by
  refine ⟨(optimalAdmit f seen rivals budget).take k,
    List.Sublist.trans (List.take_sublist k _)
      (optimalAdmit_sublist f seen rivals budget),
    ?_, ?_⟩
  · have hsplit := List.take_append_drop k
      (optimalAdmit f seen rivals budget)
    have haff := optimalAdmit_affordable f seen
      rivals budget
    rw [← hsplit] at haff
    exact affordable_prefix haff
  · rw [List.length_take]
    omega

/-- Conversely, any affordable sublist of length
    `k` shows `k` is at most the optimum. -/
theorem le_optimalAdmit_length_of_exists_affordable
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget k : Nat)
    (h : ∃ b : List (List QuorumPresentation),
      List.Sublist b rivals
      ∧ affordableSequence f seen b budget
      ∧ b.length = k) :
    k ≤ (optimalAdmit f seen rivals budget).length := by
  obtain ⟨b, hb, haff, hlen⟩ := h
  rw [← hlen]
  exact optimalAdmit_length_max f seen rivals
    budget b hb haff

/-- Exact characterisation of attainable counts:
    `k` fits under the optimum at a budget iff
    some affordable sublist has length exactly
    `k`. -/
theorem le_optimalAdmit_length_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget k : Nat) :
    k ≤ (optimalAdmit f seen rivals budget).length
      ↔ ∃ b : List (List QuorumPresentation),
        List.Sublist b rivals
        ∧ affordableSequence f seen b budget
        ∧ b.length = k :=
  ⟨exists_affordable_sublist_length_of_le_optimal
      f seen rivals budget k,
    le_optimalAdmit_length_of_exists_affordable
      f seen rivals budget k⟩

/-- At the whole sequence's marginal total,
    optimal admission admits every rival. -/
theorem optimalAdmit_at_total_budget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    optimalAdmit f seen rivals
        (marginalTotal f seen rivals)
      = rivals :=
  optimalAdmit_eq_whole_of_affordable f seen rivals
    (marginalTotal f seen rivals)
    (affordable_exact_budget f seen rivals)

/-- Every count within the rival list is
    attainable at some budget, and the whole
    sequence's marginal total is such a budget. -/
theorem exists_budget_admits_of_le_length
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length) :
    ∃ budget : Nat,
      budget ≤ marginalTotal f seen rivals
      ∧ k ≤ (optimalAdmit f seen rivals
          budget).length := by
  refine ⟨marginalTotal f seen rivals, Nat.le_refl _,
    ?_⟩
  rw [optimalAdmit_at_total_budget]
  exact hk

/-- Bounded search for the cheapest admitting
    budget: check `start`, then step up, for
    `fuel` steps. -/
def minBudgetSearch
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (k : Nat) : Nat → Nat → Nat
  | 0, start => start
  | fuel + 1, start =>
      if k ≤ (optimalAdmit f seen rivals
          start).length
      then start
      else minBudgetSearch f seen rivals k fuel
        (start + 1)

theorem le_minBudgetSearch
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (k : Nat) :
    ∀ (fuel start : Nat),
      start ≤ minBudgetSearch f seen rivals k
        fuel start := by
  intro fuel
  induction fuel with
  | zero => intro start; exact Nat.le_refl start
  | succ fuel ih =>
      intro start
      unfold minBudgetSearch
      split
      · exact Nat.le_refl start
      · exact Nat.le_trans (Nat.le_succ start)
          (ih (start + 1))

theorem minBudgetSearch_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (k : Nat) :
    ∀ (fuel start : Nat),
      minBudgetSearch f seen rivals k fuel start
        ≤ start + fuel := by
  intro fuel
  induction fuel with
  | zero => intro start; simp [minBudgetSearch]
  | succ fuel ih =>
      intro start
      unfold minBudgetSearch
      split
      · omega
      · have h := ih (start + 1)
        omega

theorem minBudgetSearch_le_of_admits
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (k : Nat) :
    ∀ (fuel start budget : Nat),
      start ≤ budget → budget ≤ start + fuel →
      k ≤ (optimalAdmit f seen rivals
        budget).length →
      minBudgetSearch f seen rivals k fuel start
        ≤ budget := by
  intro fuel
  induction fuel with
  | zero =>
      intro start budget hstart _ _
      have : start = budget := by omega
      simp [minBudgetSearch, this]
  | succ fuel ih =>
      intro start budget hstart hbudget hadmits
      unfold minBudgetSearch
      split
      · exact hstart
      · rename_i hnot
        have hlt : start < budget := by
          rcases Nat.lt_or_eq_of_le hstart with h | h
          · exact h
          · subst h
            exact absurd hadmits hnot
        exact ih (start + 1) budget hlt (by omega)
          hadmits

theorem admits_minBudgetSearch_of_exists
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (k : Nat) :
    ∀ (fuel start : Nat),
      (∃ budget : Nat, start ≤ budget
        ∧ budget ≤ start + fuel
        ∧ k ≤ (optimalAdmit f seen rivals
            budget).length) →
      k ≤ (optimalAdmit f seen rivals
        (minBudgetSearch f seen rivals k fuel
          start)).length := by
  intro fuel
  induction fuel with
  | zero =>
      intro start h
      obtain ⟨budget, hstart, hbudget, hadmits⟩ := h
      have : budget = start := by omega
      simp [minBudgetSearch, ← this]
      exact hadmits
  | succ fuel ih =>
      intro start h
      obtain ⟨budget, hstart, hbudget, hadmits⟩ := h
      unfold minBudgetSearch
      split
      · rename_i hadmits_start
        exact hadmits_start
      · rename_i hnot
        have hlt : start < budget := by
          rcases Nat.lt_or_eq_of_le hstart with h | h
          · exact h
          · subst h
            exact absurd hadmits hnot
        exact ih (start + 1)
          ⟨budget, hlt, by omega, hadmits⟩

/-- The cheapest budget that admits `k` rivals:
    bounded search from 0 up to the whole
    sequence's marginal total, which always
    admits every count within the rival list. -/
def minBudgetForCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (k : Nat) : Nat :=
  minBudgetSearch f seen rivals k
    (marginalTotal f seen rivals) 0

/-- Any budget that admits `k` rivals is at
    least the minimum budget for `k`. -/
theorem minBudgetForCount_le_of_admits
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k budget : Nat}
    (h : k
      ≤ (optimalAdmit f seen rivals budget).length) :
    minBudgetForCount f seen rivals k ≤ budget := by
  unfold minBudgetForCount
  by_cases hle : budget
      ≤ marginalTotal f seen rivals
  · exact minBudgetSearch_le_of_admits f seen
      rivals k _ 0 budget (Nat.zero_le budget)
      (by simpa using hle) h
  · have hsearch := minBudgetSearch_le f seen
      rivals k (marginalTotal f seen rivals) 0
    omega

/-- The minimum budget itself admits `k` rivals,
    whenever `k` is within the rival count. -/
theorem minBudgetForCount_admits
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length) :
    k ≤ (optimalAdmit f seen rivals
      (minBudgetForCount f seen rivals k)).length := by
  unfold minBudgetForCount
  apply admits_minBudgetSearch_of_exists
  refine ⟨marginalTotal f seen rivals,
    Nat.zero_le _, by simp, ?_⟩
  rw [optimalAdmit_at_total_budget]
  exact hk

/-- Headline threshold law: for `k` within the
    rival count, a budget admits `k` rivals iff
    it is at least the minimum budget for `k`.
    The price is exact, with no cheaper budget
    and no slack at the threshold. -/
theorem le_optimalAdmit_length_iff_minBudget_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length)
    (budget : Nat) :
    k ≤ (optimalAdmit f seen rivals budget).length
      ↔ minBudgetForCount f seen rivals k
        ≤ budget :=
  ⟨minBudgetForCount_le_of_admits f seen rivals,
    fun hle => Nat.le_trans
      (minBudgetForCount_admits f seen rivals hk)
      (optimalAdmit_length_mono_budget f seen
        rivals hle)⟩

/-- Below the minimum budget there is no
    affordable sublist of length `k` at all:
    the negative case of the threshold law. -/
theorem not_exists_affordable_length_k_below_minBudget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k budget : Nat}
    (hlt : budget
      < minBudgetForCount f seen rivals k) :
    ¬ ∃ b : List (List QuorumPresentation),
      List.Sublist b rivals
      ∧ affordableSequence f seen b budget
      ∧ b.length = k :=
  fun h => Nat.not_lt.mpr
    (minBudgetForCount_le_of_admits f seen rivals
      (le_optimalAdmit_length_of_exists_affordable
        f seen rivals budget k h)) hlt

/-- The minimum budget never exceeds the whole
    sequence's marginal total. -/
theorem minBudgetForCount_le_total
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length) :
    minBudgetForCount f seen rivals k
      ≤ marginalTotal f seen rivals := by
  apply minBudgetForCount_le_of_admits
  rw [optimalAdmit_at_total_budget]
  exact hk

/-- Admitting zero rivals is free. -/
theorem minBudgetForCount_zero
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    minBudgetForCount f seen rivals 0 = 0 :=
  Nat.le_zero.mp
    (minBudgetForCount_le_of_admits f seen rivals
      (Nat.zero_le _))

/-- A larger target count never has a smaller
    minimum budget. -/
theorem minBudgetForCount_mono_count
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k k' : Nat} (hk' : k' ≤ rivals.length)
    (hle : k ≤ k') :
    minBudgetForCount f seen rivals k
      ≤ minBudgetForCount f seen rivals k' :=
  minBudgetForCount_le_of_admits f seen rivals
    (Nat.le_trans hle
      (minBudgetForCount_admits f seen rivals hk'))

/-- Concretely: admitting both rivals on the
    party-1 replay list has minimum budget
    exactly 0, and keeps a multi-core of at
    least 1. -/
theorem party_min_budget_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ minBudgetForCount [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 2 = 0
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hopt, _, hcore⟩ :=
    party_optimal_admission_concrete
  refine ⟨p, hp, hverdict, ?_, hcore⟩
  apply Nat.le_zero.mp
  apply minBudgetForCount_le_of_admits
  rw [hopt]
  simp

#print axioms exists_affordable_sublist_length_of_le_optimal
#print axioms le_optimalAdmit_length_of_exists_affordable
#print axioms le_optimalAdmit_length_iff
#print axioms optimalAdmit_at_total_budget
#print axioms exists_budget_admits_of_le_length
#print axioms le_minBudgetSearch
#print axioms minBudgetSearch_le
#print axioms minBudgetSearch_le_of_admits
#print axioms admits_minBudgetSearch_of_exists
#print axioms minBudgetForCount_le_of_admits
#print axioms minBudgetForCount_admits
#print axioms le_optimalAdmit_length_iff_minBudget_le
#print axioms not_exists_affordable_length_k_below_minBudget
#print axioms minBudgetForCount_le_total
#print axioms minBudgetForCount_zero
#print axioms minBudgetForCount_mono_count
#print axioms party_min_budget_concrete
