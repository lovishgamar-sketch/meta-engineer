import FreshSignerListGapDecompositionGate

/-! Phase 287: Fresh-signer list gap monotonicity gate —
Phase 286 split the disagreement gap into left shift,
right extension, and separation. Phase 287 proves each
component is monotone: enlarging the committee list to a
superset can only grow (never shrink) the left shift
(`freshListLeftGapCount_le_of_subset`), the right
extension (`freshListRightGapCount_le_of_subset`), and
the separation (`freshListSeparationCount_le_of_subset`)
— adding committees can never hide disagreement on
either side, nor make separated committees look touching.
Each component also inherits Phase 283's order/duplicate
invariance (`freshListLeftGapCount_eq_of_mem_iff` and
siblings, `freshListLeftGapCount_dup` and siblings), and
a single committee has all three components zero.

Honest limits, proved concretely
(`fresh_signer_list_gap_monotonicity_concrete`):
monotonicity is not strict — adding the interior
committee at offset 1 to offsets 0 and 2 (size 5) leaves
left, right, and separation unchanged; and equal
components do not mean equal rosters — offsets 0, 2 and
offsets 0, 1, 2 (size 5) share left 2, right 2,
separation 0. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run, and
no lower-cost, margin, or superiority claim is made. -/

/-- Extremal bounds under enlargement: latest start and
    latest end can only grow; earliest start and earliest
    end can only fall. -/
theorem freshList_extrema_le_of_subset
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hsub : ∀ c ∈ xs, c ∈ ys) :
    freshListStart xs ≤ freshListStart ys
    ∧ freshListFirstStart ys ≤ freshListFirstStart xs
    ∧ freshListEnd ys ≤ freshListEnd xs
    ∧ freshListLastEnd xs ≤ freshListLastEnd ys := by
  obtain ⟨a, ha, haeq⟩ := exists_freshListStart hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListFirstStart hxs
  obtain ⟨d, hd, hdeq⟩ := exists_freshListEnd hxs
  obtain ⟨e, he, heeq⟩ := exists_freshListLastEnd hxs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← haeq]; exact le_freshListStart (hsub a ha)
  · rw [← hbeq]
    exact freshListFirstStart_le_of_mem (hsub b hb)
  · rw [← hdeq]
    exact freshListEnd_le_of_mem (hsub d hd)
  · rw [← heeq]; exact le_freshListLastEnd (hsub e he)

/-- Enlarging the list never shrinks the left shift. -/
theorem freshListLeftGapCount_le_of_subset
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hsub : ∀ c ∈ xs, c ∈ ys) :
    freshListLeftGapCount xs
      ≤ freshListLeftGapCount ys := by
  obtain ⟨h1, h2, -, -⟩ :=
    freshList_extrema_le_of_subset hxs hsub
  have h3 := freshListFirstStart_le_start hxs
  simp only [freshListLeftGapCount]
  omega

/-- Enlarging the list never shrinks the right
    extension. -/
theorem freshListRightGapCount_le_of_subset
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hsub : ∀ c ∈ xs, c ∈ ys) :
    freshListRightGapCount xs
      ≤ freshListRightGapCount ys := by
  obtain ⟨-, -, h1, h2⟩ :=
    freshList_extrema_le_of_subset hxs hsub
  have h3 := freshListEnd_le_lastEnd hxs
  simp only [freshListRightGapCount]
  omega

/-- Enlarging the list never shrinks the separation:
    separated committees can never be made to look
    touching by adding more committees. -/
theorem freshListSeparationCount_le_of_subset
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hsub : ∀ c ∈ xs, c ∈ ys) :
    freshListSeparationCount xs
      ≤ freshListSeparationCount ys := by
  obtain ⟨h1, -, h2, -⟩ :=
    freshList_extrema_le_of_subset hxs hsub
  simp only [freshListSeparationCount]
  omega

/-- The left shift depends only on which committees are
    present, never on order or duplicates. -/
theorem freshListLeftGapCount_eq_of_mem_iff
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (h : ∀ c, c ∈ xs ↔ c ∈ ys) :
    freshListLeftGapCount xs
      = freshListLeftGapCount ys := by
  simp only [freshListLeftGapCount,
    freshListStart_eq_of_mem_iff hxs h,
    freshListFirstStart_eq_of_mem_iff hxs h]

/-- The right extension depends only on which committees
    are present. -/
theorem freshListRightGapCount_eq_of_mem_iff
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (h : ∀ c, c ∈ xs ↔ c ∈ ys) :
    freshListRightGapCount xs
      = freshListRightGapCount ys := by
  simp only [freshListRightGapCount,
    freshListLastEnd_eq_of_mem_iff hxs h,
    freshListEnd_eq_of_mem_iff hxs h]

/-- The separation depends only on which committees are
    present. -/
theorem freshListSeparationCount_eq_of_mem_iff
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (h : ∀ c, c ∈ xs ↔ c ∈ ys) :
    freshListSeparationCount xs
      = freshListSeparationCount ys := by
  simp only [freshListSeparationCount,
    freshListStart_eq_of_mem_iff hxs h,
    freshListEnd_eq_of_mem_iff hxs h]

/-- Listing the head committee twice changes none of the
    three components. -/
theorem freshList_gap_components_dup
    {c : Nat × Nat} {xs : List (Nat × Nat)} :
    freshListLeftGapCount (c :: c :: xs)
        = freshListLeftGapCount (c :: xs)
    ∧ freshListRightGapCount (c :: c :: xs)
        = freshListRightGapCount (c :: xs)
    ∧ freshListSeparationCount (c :: c :: xs)
        = freshListSeparationCount (c :: xs) := by
  have h : ∀ d, d ∈ c :: c :: xs ↔ d ∈ c :: xs := by
    intro d
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | rfl | h)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
  exact ⟨freshListLeftGapCount_eq_of_mem_iff (by simp) h,
    freshListRightGapCount_eq_of_mem_iff (by simp) h,
    freshListSeparationCount_eq_of_mem_iff (by simp) h⟩

/-- A single committee has zero left shift, right
    extension, and separation. -/
theorem freshList_gap_components_singleton
    {c : Nat × Nat} :
    freshListLeftGapCount [c] = 0
    ∧ freshListRightGapCount [c] = 0
    ∧ freshListSeparationCount [c] = 0 := by
  obtain ⟨o, n⟩ := c
  simp [freshListLeftGapCount, freshListRightGapCount,
    freshListSeparationCount, freshListFirstStart,
    freshListLastEnd, freshListStart, freshListEnd,
    freshListEndFrom, freshListFirstStartFrom]

/-- Honest limits, concretely: adding the interior
    offset-1 committee to offsets 0 and 2 (size 5) leaves
    left 2, right 2, separation 0 unchanged, so
    monotonicity is not strict and equal components do
    not mean equal rosters; adding offset 10 grows left
    and right to 10 and separation to 5. -/
theorem fresh_signer_list_gap_monotonicity_concrete :
    freshListLeftGapCount [(0, 5), (2, 5)] = 2
    ∧ freshListLeftGapCount [(0, 5), (1, 5), (2, 5)] = 2
    ∧ freshListRightGapCount [(0, 5), (2, 5)] = 2
    ∧ freshListRightGapCount [(0, 5), (1, 5), (2, 5)] = 2
    ∧ freshListSeparationCount [(0, 5), (2, 5)] = 0
    ∧ freshListSeparationCount [(0, 5), (1, 5), (2, 5)]
        = 0
    ∧ freshListLeftGapCount [(0, 5), (10, 5)] = 10
    ∧ freshListRightGapCount [(0, 5), (10, 5)] = 10
    ∧ freshListSeparationCount [(0, 5), (10, 5)] = 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshList_extrema_le_of_subset
#print axioms freshListLeftGapCount_le_of_subset
#print axioms freshListRightGapCount_le_of_subset
#print axioms freshListSeparationCount_le_of_subset
#print axioms freshListLeftGapCount_eq_of_mem_iff
#print axioms freshListRightGapCount_eq_of_mem_iff
#print axioms freshListSeparationCount_eq_of_mem_iff
#print axioms freshList_gap_components_dup
#print axioms freshList_gap_components_singleton
#print axioms fresh_signer_list_gap_monotonicity_concrete
