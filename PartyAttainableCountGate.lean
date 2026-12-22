import PartyStepPriceGate

/-! Phase 183: Party attainable-count gate — exactly
which admitted counts some budget can realise, and
how many distinct counts are attainable at all.

Phase 182 showed an exact count `k` below the full
rival count is attainable by some budget iff its step
price is positive. This phase counts the frontier:
`positiveStepCount n` counts paid steps among the
first `n`, `skippedStepCount n` counts free steps,
and the two partition `n`
(`positive_add_skippedStepCount`). The full count is
always attainable (`exists_budget_length_full`), so
for `k ≤ rivals.length` attainability is exactly
"`k` is full or its step is paid"
(`exists_budget_length_eq_iff`), and below full a
count is skipped at every budget iff its step is
free (`not_exists_budget_length_eq_iff`). Hence the
number of distinct attainable counts is
`positiveStepCount rivals.length + 1`
(`attainableCountCount`), attainable plus skipped
counts total `rivals.length + 1`
(`attainable_add_skipped`), every count is attainable
iff no step is skipped
(`all_counts_attainable_of_skipped_eq_zero`), and if
every step is free then only the full count is
attainable (`only_full_attainable_of_skipped_eq`).
Concretely (`party_attainable_count_concrete`) the
party-1 replay list has 0 positive steps, 2 skipped
steps and exactly 1 attainable count, no budget
admits exactly 0 or exactly 1 rival there, and the
multi-core stays at least 1.

Honest scope: attainability is over budgets for the
listed rivals in the given order under the
marginal-total price against the listed seen set —
an exact count of the distinct optimal-admission
lengths for this admission problem, not a claim that
an efficient rule finds the cheapest set, and not a
claim that step prices are monotone in `k`.
Off-record or unlisted-family equivocation is not
priced here, ids can be shared or multiplied, and no
real stake is slashed or spent. Real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-182 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority claim
is made.
-/

/-- Number of paid (positive-price) steps among the
    first `n` frontier steps. -/
def positiveStepCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    Nat → Nat
  | 0 => 0
  | n + 1 => positiveStepCount f seen rivals n
      + (if 0 < stepPrice f seen rivals n then 1 else 0)

/-- Number of free (zero-price) steps among the first
    `n` frontier steps: exactly the skipped counts
    below `n`. -/
def skippedStepCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    Nat → Nat
  | 0 => 0
  | n + 1 => skippedStepCount f seen rivals n
      + (if stepPrice f seen rivals n = 0 then 1 else 0)

/-- Paid and free steps partition the first `n` steps:
    every step is exactly one of the two. -/
theorem positive_add_skippedStepCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (n : Nat) :
    positiveStepCount f seen rivals n
        + skippedStepCount f seen rivals n
      = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (positiveStepCount f seen rivals n
            + (if 0 < stepPrice f seen rivals n
                then 1 else 0))
          + (skippedStepCount f seen rivals n
            + (if stepPrice f seen rivals n = 0
                then 1 else 0))
        = n + 1
      by_cases h : 0 < stepPrice f seen rivals n
      · have hne : stepPrice f seen rivals n ≠ 0 := by
          omega
        simp [h, hne]
        omega
      · have hz : stepPrice f seen rivals n = 0 := by
          omega
        simp [hz]
        omega

/-- At most `n` of the first `n` steps are skipped. -/
theorem skippedStepCount_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (n : Nat) :
    skippedStepCount f seen rivals n ≤ n := by
  have h := positive_add_skippedStepCount
    f seen rivals n
  omega

/-- At most `n` of the first `n` steps are paid. -/
theorem positiveStepCount_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (n : Nat) :
    positiveStepCount f seen rivals n ≤ n := by
  have h := positive_add_skippedStepCount
    f seen rivals n
  omega

/-- If no step among the first `n` is skipped, every
    step below `n` is paid. -/
theorem stepPrice_pos_of_skippedStepCount_eq_zero
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {n k : Nat} (hk : k < n)
    (h : skippedStepCount f seen rivals n = 0) :
    0 < stepPrice f seen rivals k := by
  induction n with
  | zero => omega
  | succ n ih =>
      show 0 < stepPrice f seen rivals k
      have hsucc : skippedStepCount f seen rivals n
          + (if stepPrice f seen rivals n = 0
              then 1 else 0) = 0 := h
      have hn : skippedStepCount f seen rivals n = 0 := by
        omega
      by_cases hkn : k = n
      · subst hkn
        by_cases hpos : 0 < stepPrice f seen rivals k
        · exact hpos
        · have hz : stepPrice f seen rivals k = 0 := by
            omega
          simp [hz] at hsucc
      · exact ih (by omega) hn

/-- If every step among the first `n` is skipped,
    every step below `n` is free. -/
theorem stepPrice_eq_zero_of_skippedStepCount_eq
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {n k : Nat} (hk : k < n)
    (h : skippedStepCount f seen rivals n = n) :
    stepPrice f seen rivals k = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
      have hsucc : skippedStepCount f seen rivals n
          + (if stepPrice f seen rivals n = 0
              then 1 else 0) = n + 1 := h
      have hle := skippedStepCount_le f seen rivals n
      by_cases hkn : k = n
      · subst hkn
        by_cases hz : stepPrice f seen rivals k = 0
        · exact hz
        · simp [hz] at hsucc
          omega
      · have hn : skippedStepCount f seen rivals n
            = n := by
          by_cases hz : stepPrice f seen rivals n = 0
          · simp [hz] at hsucc
            omega
          · simp [hz] at hsucc
            omega
        exact ih (by omega) hn

/-- The full rival count is always attainable: the
    marginal-total budget admits everyone. -/
theorem exists_budget_length_full
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    ∃ budget : Nat,
      (optimalAdmit f seen rivals budget).length
        = rivals.length :=
  ⟨marginalTotal f seen rivals, by
    rw [optimalAdmit_at_total_budget]⟩

/-- Headline characterisation: for `k` at most the
    full rival count, some budget admits exactly `k`
    rivals iff `k` is the full count or its step is
    paid. -/
theorem exists_budget_length_eq_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length) :
    (∃ budget : Nat,
        (optimalAdmit f seen rivals budget).length = k)
      ↔ k = rivals.length
        ∨ 0 < stepPrice f seen rivals k := by
  constructor
  · intro hexact
    by_cases hfull : k = rivals.length
    · exact Or.inl hfull
    · exact Or.inr
        ((stepPrice_pos_iff_exists_exact
          f seen rivals (by omega)).mpr hexact)
  · rintro (rfl | hpos)
    · exact exists_budget_length_full f seen rivals
    · by_cases hfull : k = rivals.length
      · subst hfull
        exact exists_budget_length_full f seen rivals
      · exact (stepPrice_pos_iff_exists_exact
          f seen rivals (by omega)).mp hpos

/-- Below the full count, a count is skipped at every
    budget iff its step is free. -/
theorem not_exists_budget_length_eq_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k < rivals.length) :
    (¬ ∃ budget : Nat,
        (optimalAdmit f seen rivals budget).length = k)
      ↔ stepPrice f seen rivals k = 0 := by
  constructor
  · intro hnone
    by_cases hz : stepPrice f seen rivals k = 0
    · exact hz
    · exact absurd
        ((stepPrice_pos_iff_exists_exact
          f seen rivals hk).mp (by omega)) hnone
  · intro hz hexact
    have hpos := (stepPrice_pos_iff_exists_exact
      f seen rivals hk).mpr hexact
    omega

/-- The number of distinct attainable admitted
    counts: one per paid step, plus the always
    attainable full count. -/
def attainableCountCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    Nat :=
  positiveStepCount f seen rivals rivals.length + 1

/-- Attainable counts plus skipped counts exhaust
    every count from `0` to the full rival count. -/
theorem attainable_add_skipped
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    attainableCountCount f seen rivals
        + skippedStepCount f seen rivals
            rivals.length
      = rivals.length + 1 := by
  unfold attainableCountCount
  have h := positive_add_skippedStepCount
    f seen rivals rivals.length
  omega

/-- With no skipped step, every count up to the full
    rival count is attainable by some budget. -/
theorem all_counts_attainable_of_skipped_eq_zero
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (h : skippedStepCount f seen rivals
        rivals.length = 0)
    {k : Nat} (hk : k ≤ rivals.length) :
    ∃ budget : Nat,
      (optimalAdmit f seen rivals budget).length
        = k := by
  apply (exists_budget_length_eq_iff
    f seen rivals hk).mpr
  by_cases hfull : k = rivals.length
  · exact Or.inl hfull
  · exact Or.inr
      (stepPrice_pos_of_skippedStepCount_eq_zero
        f seen rivals (by omega) h)

/-- With every step skipped, only the full count is
    attainable; every smaller count is skipped at
    every budget. -/
theorem only_full_attainable_of_skipped_eq
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (h : skippedStepCount f seen rivals
        rivals.length = rivals.length)
    {k : Nat} (hk : k < rivals.length) :
    ¬ ∃ budget : Nat,
      (optimalAdmit f seen rivals budget).length
        = k :=
  (not_exists_budget_length_eq_iff
    f seen rivals hk).mpr
    (stepPrice_eq_zero_of_skippedStepCount_eq
      f seen rivals hk h)

/-- Concretely: the party-1 replay list has 0 paid
    steps, 2 skipped steps and exactly 1 attainable
    count, so no budget admits exactly 0 or exactly
    1 rival there, and the multi-core stays at
    least 1. -/
theorem party_attainable_count_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ positiveStepCount [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 2 = 0
      ∧ skippedStepCount [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 2 = 2
      ∧ attainableCountCount [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] = 1
      ∧ ¬ (∃ budget : Nat,
          (optimalAdmit [p, p] [[p, p], [p, p]]
            [[p, p], [p, p]] budget).length = 0)
      ∧ ¬ (∃ budget : Nat,
          (optimalAdmit [p, p] [[p, p], [p, p]]
            [[p, p], [p, p]] budget).length = 1)
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hstep0, hstep1, _, _,
    hcore⟩ := party_step_price_concrete
  have hpos : positiveStepCount [p, p]
      [[p, p], [p, p]] [[p, p], [p, p]] 2 = 0 := by
    simp [positiveStepCount, hstep0, hstep1]
  have hskip : skippedStepCount [p, p]
      [[p, p], [p, p]] [[p, p], [p, p]] 2 = 2 := by
    simp [skippedStepCount, hstep0, hstep1]
  refine ⟨p, hp, hverdict, hpos, hskip, ?_, ?_, ?_,
    hcore⟩
  · unfold attainableCountCount
    simp [hpos]
  · exact only_full_attainable_of_skipped_eq
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
      hskip (by simp)
  · exact only_full_attainable_of_skipped_eq
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
      hskip (by simp)

#print axioms positive_add_skippedStepCount
#print axioms skippedStepCount_le
#print axioms positiveStepCount_le
#print axioms stepPrice_pos_of_skippedStepCount_eq_zero
#print axioms stepPrice_eq_zero_of_skippedStepCount_eq
#print axioms exists_budget_length_full
#print axioms exists_budget_length_eq_iff
#print axioms not_exists_budget_length_eq_iff
#print axioms attainable_add_skipped
#print axioms all_counts_attainable_of_skipped_eq_zero
#print axioms only_full_attainable_of_skipped_eq
#print axioms party_attainable_count_concrete
