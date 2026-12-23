import FreshSignerListTotalGapAppendGate

/-! Phase 290: Fresh-signer list triple-merge gate —
Phase 289 gave exact two-roster merge laws for overlap,
span, and total gap. Phase 290 extends them to three
rosters merged in any grouping or order: the triple
extrema are exactly the max/min of the three sides'
extrema (`freshList_extrema_append_append`), so the
triple gap is determined exactly by the three sides'
extrema (`freshListGapCount_append_append`). Grouping
never matters (`freshList_gap_append_assoc`) and neither
does swapping the last two rosters
(`freshListGapCount_append_swap_last`). Each side's gap
never exceeds the triple gap, and a zero triple gap
forces zero gap on every side and full unanimity across
all three rosters (`freshListGapCount_append_append_eq_zero`,
`freshListGapCount_append_append_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_list_triple_merge_concrete`): three
zero-gap singletons at offsets 0, 1, 2 (size 5) merge to
gap 4, and offsets 0, 10, 20 merge to gap 25, so
per-roster zero-gap reports cannot certify a unanimous
triple merge; the extrema, or cross-roster unanimity,
are needed. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority
claim is made. -/

private theorem append_ne_nil_left
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ []) :
    xs ++ ys ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons c cs => simp

/-- Exact triple extrema: each extremum of the merged
    roster is the max/min of the three sides' extrema. -/
theorem freshList_extrema_append_append
    {xs ys zs : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) (hzs : zs ≠ []) :
    freshListStart ((xs ++ ys) ++ zs)
        = max (max (freshListStart xs)
            (freshListStart ys)) (freshListStart zs)
    ∧ freshListFirstStart ((xs ++ ys) ++ zs)
        = min (min (freshListFirstStart xs)
            (freshListFirstStart ys))
            (freshListFirstStart zs)
    ∧ freshListEnd ((xs ++ ys) ++ zs)
        = min (min (freshListEnd xs) (freshListEnd ys))
            (freshListEnd zs)
    ∧ freshListLastEnd ((xs ++ ys) ++ zs)
        = max (max (freshListLastEnd xs)
            (freshListLastEnd ys))
            (freshListLastEnd zs) := by
  have hxy := append_ne_nil_left (ys := ys) hxs
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [freshListStart_append hxy hzs,
      freshListStart_append hxs hys,
      freshListFirstStart_append hxy hzs,
      freshListFirstStart_append hxs hys,
      freshListEnd_append hxy hzs,
      freshListEnd_append hxs hys,
      freshListLastEnd_append hxy hzs,
      freshListLastEnd_append hxs hys]

/-- Exact triple gap, from the three sides' extrema. -/
theorem freshListGapCount_append_append
    {xs ys zs : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) (hzs : zs ≠ []) :
    freshListGapCount ((xs ++ ys) ++ zs)
      = (max (max (freshListLastEnd xs)
            (freshListLastEnd ys))
            (freshListLastEnd zs)
          - min (min (freshListFirstStart xs)
              (freshListFirstStart ys))
              (freshListFirstStart zs))
        - (min (min (freshListEnd xs)
              (freshListEnd ys)) (freshListEnd zs)
          - max (max (freshListStart xs)
              (freshListStart ys))
              (freshListStart zs)) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    freshList_extrema_append_append hxs hys hzs
  simp only [freshListGapCount, freshListSpanCount,
    freshListOverlapCount, h1, h2, h3, h4]

/-- Grouping never matters: overlap, span, and gap of a
    triple merge are associative. -/
theorem freshList_gap_append_assoc
    {xs ys zs : List (Nat × Nat)} :
    freshListOverlapCount ((xs ++ ys) ++ zs)
        = freshListOverlapCount (xs ++ (ys ++ zs))
    ∧ freshListSpanCount ((xs ++ ys) ++ zs)
        = freshListSpanCount (xs ++ (ys ++ zs))
    ∧ freshListGapCount ((xs ++ ys) ++ zs)
        = freshListGapCount (xs ++ (ys ++ zs)) := by
  rw [List.append_assoc]
  exact ⟨rfl, rfl, rfl⟩

/-- Swapping the last two rosters never changes the
    triple gap. -/
theorem freshListGapCount_append_swap_last
    {xs ys zs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListGapCount ((xs ++ ys) ++ zs)
      = freshListGapCount ((xs ++ zs) ++ ys) := by
  apply freshListGapCount_eq_of_mem_iff
    (append_ne_nil_left (append_ne_nil_left hxs))
  intro c
  simp [List.mem_append, or_comm]

/-- Each side's gap never exceeds the triple gap:
    merging three rosters cannot hide any side's
    disagreement. -/
theorem freshList_gap_le_append_append
    {xs ys zs : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) (hzs : zs ≠ []) :
    freshListGapCount xs
        ≤ freshListGapCount ((xs ++ ys) ++ zs)
    ∧ freshListGapCount ys
        ≤ freshListGapCount ((xs ++ ys) ++ zs)
    ∧ freshListGapCount zs
        ≤ freshListGapCount ((xs ++ ys) ++ zs) :=
  ⟨freshListGapCount_le_of_subset hxs
      (fun _ hc => List.mem_append_left zs
        (List.mem_append_left ys hc)),
    freshListGapCount_le_of_subset hys
      (fun _ hc => List.mem_append_left zs
        (List.mem_append_right xs hc)),
    freshListGapCount_le_of_subset hzs
      (fun _ hc => List.mem_append_right (xs ++ ys) hc)⟩

/-- A zero triple gap forces zero gap on every side. -/
theorem freshListGapCount_append_append_eq_zero
    {xs ys zs : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) (hzs : zs ≠ [])
    (h : freshListGapCount ((xs ++ ys) ++ zs) = 0) :
    freshListGapCount xs = 0
    ∧ freshListGapCount ys = 0
    ∧ freshListGapCount zs = 0 := by
  have hb := freshList_gap_le_append_append hxs hys hzs
  omega

/-- Exact characterisation: the triple gap is zero iff
    every committee in all three rosters is identical.
    Per-roster unanimity alone is not enough; the
    rosters must also agree with each other. -/
theorem freshListGapCount_append_append_eq_zero_iff
    {xs ys zs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListGapCount ((xs ++ ys) ++ zs) = 0
      ↔ ∀ c ∈ xs ++ ys ++ zs, ∀ d ∈ xs ++ ys ++ zs,
          c = d := by
  have hne : (xs ++ ys) ++ zs ≠ [] :=
    append_ne_nil_left (append_ne_nil_left hxs)
  rw [List.append_assoc] at hne
  rw [List.append_assoc]
  exact freshListGapCount_eq_zero_iff_all_eq hne

/-- Honest limits, concretely: three zero-gap singletons
    at offsets 0, 1, 2 (size 5) merge to gap 4; offsets
    0, 10, 20 merge to gap 25; swapping the last two
    rosters leaves gap 4; three copies of one committee
    merge to gap 0. -/
theorem fresh_signer_list_triple_merge_concrete :
    freshListGapCount [(0, 5)] = 0
    ∧ freshListGapCount [(1, 5)] = 0
    ∧ freshListGapCount [(2, 5)] = 0
    ∧ freshListGapCount
        (([(0, 5)] ++ [(1, 5)]) ++ [(2, 5)]) = 4
    ∧ freshListGapCount
        (([(0, 5)] ++ [(10, 5)]) ++ [(20, 5)]) = 25
    ∧ freshListGapCount
        (([(0, 5)] ++ [(2, 5)]) ++ [(1, 5)]) = 4
    ∧ freshListGapCount
        (([(3, 5)] ++ [(3, 5)]) ++ [(3, 5)]) = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshList_extrema_append_append
#print axioms freshListGapCount_append_append
#print axioms freshList_gap_append_assoc
#print axioms freshListGapCount_append_swap_last
#print axioms freshList_gap_le_append_append
#print axioms freshListGapCount_append_append_eq_zero
#print axioms freshListGapCount_append_append_eq_zero_iff
#print axioms fresh_signer_list_triple_merge_concrete
