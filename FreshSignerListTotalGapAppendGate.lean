import FreshSignerListGapAppendGate

/-! Phase 289: Fresh-signer list total-gap append gate —
Phase 288 gave exact merge laws for the three gap
components. Phase 289 does the same for the total
disagreement gap (`freshListGapCount = span - overlap`):
the merged overlap is exactly
`min (end xs) (end ys) - max (start xs) (start ys)`
(`freshListOverlapCount_append`), the merged span is
exactly `max (lastEnd xs) (lastEnd ys)
- min (firstStart xs) (firstStart ys)`
(`freshListSpanCount_append`), and so the merged gap is
determined exactly by the two sides' extrema
(`freshListGapCount_append`). Merging commutes for gap,
overlap, and span; each side's gap and span never exceed
the merged ones, and the merged overlap never exceeds
either side's. In particular a merged zero gap forces
zero gap on both sides
(`freshListGapCount_append_eq_zero`).

Honest limits, proved concretely
(`fresh_signer_list_total_gap_append_concrete`): the
converse fails — merging the zero-gap singletons at
offsets 0 and 10 (size 5) creates gap 15, so per-roster
zero-gap reports cannot certify a unanimous merge; the
extrema are needed. Merging an interior committee into
offsets 0 and 2 leaves gap 4 unchanged, and merging a
roster with itself changes nothing. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority
claim is made. -/

/-- Exact merged overlap, from the two sides' extrema. -/
theorem freshListOverlapCount_append
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListOverlapCount (xs ++ ys)
      = min (freshListEnd xs) (freshListEnd ys)
        - max (freshListStart xs)
            (freshListStart ys) := by
  simp only [freshListOverlapCount,
    freshListEnd_append hxs hys,
    freshListStart_append hxs hys]

/-- Exact merged span, from the two sides' extrema. -/
theorem freshListSpanCount_append
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListSpanCount (xs ++ ys)
      = max (freshListLastEnd xs) (freshListLastEnd ys)
        - min (freshListFirstStart xs)
            (freshListFirstStart ys) := by
  simp only [freshListSpanCount,
    freshListLastEnd_append hxs hys,
    freshListFirstStart_append hxs hys]

/-- Exact merged total gap, from the two sides'
    extrema. -/
theorem freshListGapCount_append
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListGapCount (xs ++ ys)
      = (max (freshListLastEnd xs) (freshListLastEnd ys)
          - min (freshListFirstStart xs)
              (freshListFirstStart ys))
        - (min (freshListEnd xs) (freshListEnd ys)
          - max (freshListStart xs)
              (freshListStart ys)) := by
  simp only [freshListGapCount,
    freshListSpanCount_append hxs hys,
    freshListOverlapCount_append hxs hys]

/-- Merging rosters in either order gives the same total
    gap. -/
theorem freshListGapCount_append_comm
    {xs ys : List (Nat × Nat)} :
    freshListGapCount (xs ++ ys)
      = freshListGapCount (ys ++ xs) := by
  by_cases hxs : xs = []
  · subst hxs; simp
  · have hne : xs ++ ys ≠ [] := by
      cases xs with
      | nil => exact absurd rfl hxs
      | cons c cs => simp
    exact freshListGapCount_eq_of_mem_iff hne
      (fun c => by simp [List.mem_append, or_comm])

/-- Each side's gap and span never exceed the merged
    ones, and the merged overlap never exceeds either
    side's. -/
theorem freshList_gap_span_overlap_append_bounds
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListGapCount xs ≤ freshListGapCount (xs ++ ys)
    ∧ freshListGapCount ys ≤ freshListGapCount (xs ++ ys)
    ∧ freshListSpanCount xs
        ≤ freshListSpanCount (xs ++ ys)
    ∧ freshListSpanCount ys
        ≤ freshListSpanCount (xs ++ ys)
    ∧ freshListOverlapCount (xs ++ ys)
        ≤ freshListOverlapCount xs
    ∧ freshListOverlapCount (xs ++ ys)
        ≤ freshListOverlapCount ys :=
  ⟨freshListGapCount_le_of_subset hxs
      (fun _ hc => List.mem_append_left ys hc),
    freshListGapCount_le_of_subset hys
      (fun _ hc => List.mem_append_right xs hc),
    freshListSpanCount_le_of_subset hxs
      (fun _ hc => List.mem_append_left ys hc),
    freshListSpanCount_le_of_subset hys
      (fun _ hc => List.mem_append_right xs hc),
    freshListOverlapCount_le_of_subset hxs
      (fun _ hc => List.mem_append_left ys hc),
    freshListOverlapCount_le_of_subset hys
      (fun _ hc => List.mem_append_right xs hc)⟩

/-- A merged zero gap forces zero gap on both sides:
    merging cannot hide disagreement. -/
theorem freshListGapCount_append_eq_zero
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ [])
    (h : freshListGapCount (xs ++ ys) = 0) :
    freshListGapCount xs = 0
    ∧ freshListGapCount ys = 0 := by
  have hb := freshList_gap_span_overlap_append_bounds
    hxs hys
  omega

/-- Merging a roster with itself changes nothing:
    overlap, span, and gap are all idempotent. -/
theorem freshList_gap_append_self
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListOverlapCount (xs ++ xs)
        = freshListOverlapCount xs
    ∧ freshListSpanCount (xs ++ xs)
        = freshListSpanCount xs
    ∧ freshListGapCount (xs ++ xs)
        = freshListGapCount xs := by
  refine ⟨?_, ?_, ?_⟩
  · rw [freshListOverlapCount_append hxs hxs]
    simp [freshListOverlapCount]
  · rw [freshListSpanCount_append hxs hxs]
    simp [freshListSpanCount]
  · rw [freshListGapCount_append hxs hxs]
    simp [freshListGapCount, freshListSpanCount,
      freshListOverlapCount]

/-- Honest limits, concretely: merging zero-gap
    singletons at offsets 0 and 10 (size 5) creates gap
    15 (zero gap on each side does not certify a
    unanimous merge); merging an interior committee into
    offsets 0 and 2 leaves gap 4; merging offsets 0,2
    with itself leaves gap 4. -/
theorem fresh_signer_list_total_gap_append_concrete :
    freshListGapCount [(0, 5)] = 0
    ∧ freshListGapCount [(10, 5)] = 0
    ∧ freshListGapCount ([(0, 5)] ++ [(10, 5)]) = 15
    ∧ freshListOverlapCount ([(0, 5)] ++ [(10, 5)]) = 0
    ∧ freshListSpanCount ([(0, 5)] ++ [(10, 5)]) = 15
    ∧ freshListGapCount ([(0, 5), (2, 5)] ++ [(1, 5)])
        = 4
    ∧ freshListGapCount
        ([(0, 5), (2, 5)] ++ [(0, 5), (2, 5)]) = 4 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshListOverlapCount_append
#print axioms freshListSpanCount_append
#print axioms freshListGapCount_append
#print axioms freshListGapCount_append_comm
#print axioms freshList_gap_span_overlap_append_bounds
#print axioms freshListGapCount_append_eq_zero
#print axioms freshList_gap_append_self
#print axioms fresh_signer_list_total_gap_append_concrete
