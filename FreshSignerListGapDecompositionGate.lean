import FreshSignerListUnanimityGate

/-! Phase 286: Fresh-signer list gap decomposition gate —
Phases 284-285 defined the disagreement gap (span minus
common-seat count) and characterised its zero. Phase 286
splits the gap into where the disagreement sits: the left
shift from the earliest start to the latest start
(`freshListLeftGapCount`), the right extension from the
earliest end to the latest end
(`freshListRightGapCount`), and the separation by which
the latest start overshoots the earliest end
(`freshListSeparationCount`, positive exactly when the
committees have no common seat and do not even touch).
The exact identity
`left + right = gap + separation`
(`freshListLeft_add_right`) holds for every list: when
the committees overlap or touch, separation is zero and
the gap is exactly left shift plus right extension; when
they are separated, left plus right double-counts the
separation, so it strictly exceeds the gap. Each side
alone never exceeds the gap
(`freshListLeftGapCount_le_gap`,
`freshListRightGapCount_le_gap`), and positive overlap
forces the clean decomposition
(`freshListGapCount_eq_left_add_right_of_overlap_pos`).

Honest limits, proved concretely
(`fresh_signer_list_gap_decomposition_concrete`):
offsets 0, 1, 2 of size 5 split gap 4 as left 2 + right
2; disjoint offsets 0 and 10 of size 5 have left 10 and
right 10 but gap only 15, the missing 5 being the
separation — so left plus right is not the gap in
general; touching committees at offsets 0 and 5 of size
5 have separation 0 and gap = left + right = 10 although
their common-seat count is 0, so the clean decomposition
does not certify overlap. Exact seat arithmetic only: ids
are deterministic from the certificate, so a common id
is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run, and
no lower-cost, margin, or superiority claim is made. -/

/-- Left shift: how far the latest start sits after the
    earliest start. -/
def freshListLeftGapCount (xs : List (Nat × Nat)) : Nat :=
  freshListStart xs - freshListFirstStart xs

/-- Right extension: how far the latest end sits after
    the earliest end. -/
def freshListRightGapCount (xs : List (Nat × Nat)) : Nat :=
  freshListLastEnd xs - freshListEnd xs

/-- Separation: how far the latest start overshoots the
    earliest end; zero when the committees overlap or
    touch. -/
def freshListSeparationCount (xs : List (Nat × Nat)) :
    Nat :=
  freshListStart xs - freshListEnd xs

/-- The earliest start never exceeds the latest start. -/
theorem freshListFirstStart_le_start
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListFirstStart xs ≤ freshListStart xs := by
  obtain ⟨c, hc, hceq⟩ := exists_freshListStart hxs
  have h := freshListFirstStart_le_of_mem hc
  omega

/-- The earliest end never exceeds the latest end. -/
theorem freshListEnd_le_lastEnd
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListEnd xs ≤ freshListLastEnd xs := by
  obtain ⟨c, hc, hceq⟩ := exists_freshListEnd hxs
  have h := le_freshListLastEnd hc
  omega

/-- The latest start never exceeds the latest end: the
    committee attaining the latest start ends by then. -/
theorem freshListStart_le_lastEnd
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListStart xs ≤ freshListLastEnd xs := by
  obtain ⟨c, hc, hceq⟩ := exists_freshListStart hxs
  have h := le_freshListLastEnd hc
  omega

/-- The earliest start never exceeds the earliest end:
    the committee attaining the earliest end starts at or
    after the earliest start and ends at the earliest
    end. -/
theorem freshListFirstStart_le_end
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListFirstStart xs ≤ freshListEnd xs := by
  obtain ⟨c, hc, hceq⟩ := exists_freshListEnd hxs
  have h := freshListFirstStart_le_of_mem hc
  omega

/-- Exact decomposition: left shift plus right extension
    equals the disagreement gap plus the separation, for
    every list. Overlap or touching makes separation
    zero; separation is exactly the double-count. -/
theorem freshListLeft_add_right
    {xs : List (Nat × Nat)} :
    freshListLeftGapCount xs + freshListRightGapCount xs
      = freshListGapCount xs
        + freshListSeparationCount xs := by
  by_cases hxs : xs = []
  · subst hxs
    rfl
  · have h1 := freshListFirstStart_le_start hxs
    have h2 := freshListEnd_le_lastEnd hxs
    have h3 := freshListStart_le_lastEnd hxs
    have h4 := freshListFirstStart_le_end hxs
    simp only [freshListLeftGapCount,
      freshListRightGapCount, freshListGapCount,
      freshListSeparationCount, freshListSpanCount,
      freshListOverlapCount]
    omega

/-- The left shift alone never exceeds the whole gap. -/
theorem freshListLeftGapCount_le_gap
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListLeftGapCount xs ≤ freshListGapCount xs := by
  have h1 := freshListFirstStart_le_start hxs
  have h2 := freshListEnd_le_lastEnd hxs
  have h3 := freshListStart_le_lastEnd hxs
  have h4 := freshListFirstStart_le_end hxs
  simp only [freshListLeftGapCount, freshListGapCount,
    freshListSpanCount, freshListOverlapCount]
  omega

/-- The right extension alone never exceeds the whole
    gap. -/
theorem freshListRightGapCount_le_gap
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListRightGapCount xs ≤ freshListGapCount xs := by
  have h1 := freshListFirstStart_le_start hxs
  have h2 := freshListEnd_le_lastEnd hxs
  have h3 := freshListStart_le_lastEnd hxs
  have h4 := freshListFirstStart_le_end hxs
  simp only [freshListRightGapCount, freshListGapCount,
    freshListSpanCount, freshListOverlapCount]
  omega

/-- The clean decomposition `gap = left + right` holds
    iff the separation is zero, i.e. the committees
    overlap or touch. -/
theorem freshListGapCount_eq_left_add_right_iff
    {xs : List (Nat × Nat)} :
    freshListGapCount xs
        = freshListLeftGapCount xs
          + freshListRightGapCount xs
      ↔ freshListSeparationCount xs = 0 := by
  have h := freshListLeft_add_right (xs := xs)
  constructor <;> intro hh <;> omega

/-- Positive separation means no common seat at all. -/
theorem freshListOverlapCount_eq_zero_of_separation_pos
    {xs : List (Nat × Nat)}
    (h : 0 < freshListSeparationCount xs) :
    freshListOverlapCount xs = 0 := by
  simp only [freshListSeparationCount,
    freshListOverlapCount] at h ⊢
  omega

/-- Positive common-seat count forces zero separation
    and the clean decomposition of the gap into left
    shift plus right extension. -/
theorem freshListGapCount_eq_left_add_right_of_overlap_pos
    {xs : List (Nat × Nat)}
    (h : 0 < freshListOverlapCount xs) :
    freshListSeparationCount xs = 0
    ∧ freshListGapCount xs
        = freshListLeftGapCount xs
          + freshListRightGapCount xs := by
  have hsep : freshListSeparationCount xs = 0 := by
    simp only [freshListSeparationCount,
      freshListOverlapCount] at h ⊢
    omega
  exact ⟨hsep,
    freshListGapCount_eq_left_add_right_iff.mpr hsep⟩

/-- Honest limits, concretely: offsets 0, 1, 2 of size 5
    split gap 4 as left 2 + right 2 with separation 0;
    disjoint offsets 0 and 10 of size 5 have left 10,
    right 10, gap 15 and separation 5, so left + right
    overcounts the gap; touching offsets 0 and 5 of size
    5 have separation 0 and gap = left + right = 10 with
    common-seat count 0, so the clean decomposition does
    not certify overlap. -/
theorem fresh_signer_list_gap_decomposition_concrete :
    freshListLeftGapCount [(0, 5), (1, 5), (2, 5)] = 2
    ∧ freshListRightGapCount [(0, 5), (1, 5), (2, 5)] = 2
    ∧ freshListGapCount [(0, 5), (1, 5), (2, 5)] = 4
    ∧ freshListSeparationCount [(0, 5), (1, 5), (2, 5)]
        = 0
    ∧ freshListLeftGapCount [(0, 5), (10, 5)] = 10
    ∧ freshListRightGapCount [(0, 5), (10, 5)] = 10
    ∧ freshListGapCount [(0, 5), (10, 5)] = 15
    ∧ freshListSeparationCount [(0, 5), (10, 5)] = 5
    ∧ freshListSeparationCount [(0, 5), (5, 5)] = 0
    ∧ freshListGapCount [(0, 5), (5, 5)] = 10
    ∧ freshListOverlapCount [(0, 5), (5, 5)] = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

#print axioms freshListFirstStart_le_start
#print axioms freshListEnd_le_lastEnd
#print axioms freshListStart_le_lastEnd
#print axioms freshListFirstStart_le_end
#print axioms freshListLeft_add_right
#print axioms freshListLeftGapCount_le_gap
#print axioms freshListRightGapCount_le_gap
#print axioms freshListGapCount_eq_left_add_right_iff
#print axioms freshListOverlapCount_eq_zero_of_separation_pos
#print axioms freshListGapCount_eq_left_add_right_of_overlap_pos
#print axioms fresh_signer_list_gap_decomposition_concrete
