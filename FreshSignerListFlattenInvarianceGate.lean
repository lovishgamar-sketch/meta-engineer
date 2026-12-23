import FreshSignerListFlattenDecompositionGate

/-! Phase 295: Fresh-signer list flatten invariance gate
— Phases 291-294 showed the merged gap, sandwich, and
decomposition of a batch of rosters. Phase 295 proves
the full invariance package: all six merged counts
(overlap, span, gap, left shift, right extension,
separation) depend only on which committees appear
somewhere in the batch
(`freshList_counts_flatten_eq_of_mem_iff`). Hence
reordering rosters (`freshList_counts_flatten_perm`),
listing a roster twice
(`freshList_counts_flatten_dup_roster`), splitting one
roster into two or merging two rosters into one
(`freshList_counts_flatten_split_roster`), and swapping
two sub-batches (`freshList_counts_flatten_append_comm`)
change none of the six counts. No regrouping trick can
improve a batch report: the only way to change any
merged count is to change the actual set of committees.

Honest limits, proved concretely
(`fresh_signer_list_flatten_invariance_concrete`):
rosters [(0,5),(2,5)] and [(1,5)] regrouped, reordered,
or duplicated all give overlap 3, span 7, gap 4, left 2,
right 2, separation 0, while adding a genuinely new
offset-10 committee changes gap to 15 and separation
to 5, so invariance is about presentation, not about
the committees themselves. Exact seat arithmetic only:
ids are deterministic from the certificate, so a common
id is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. -/

/-- All six merged counts depend only on which committees
    appear somewhere in the batch, never on grouping. -/
theorem freshList_counts_flatten_eq_of_mem_iff
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : ∀ c, (∃ xs ∈ X, c ∈ xs)
      ↔ (∃ ys ∈ Y, c ∈ ys)) :
    freshListOverlapCount X.flatten
        = freshListOverlapCount Y.flatten
    ∧ freshListSpanCount X.flatten
        = freshListSpanCount Y.flatten
    ∧ freshListGapCount X.flatten
        = freshListGapCount Y.flatten
    ∧ freshListLeftGapCount X.flatten
        = freshListLeftGapCount Y.flatten
    ∧ freshListRightGapCount X.flatten
        = freshListRightGapCount Y.flatten
    ∧ freshListSeparationCount X.flatten
        = freshListSeparationCount Y.flatten := by
  have hm : ∀ c, c ∈ X.flatten ↔ c ∈ Y.flatten :=
    fun c => by
      rw [freshList_mem_flatten, freshList_mem_flatten]
      exact h c
  exact ⟨freshListOverlapCount_eq_of_mem_iff hne hm,
    freshListSpanCount_eq_of_mem_iff hne hm,
    freshListGapCount_eq_of_mem_iff hne hm,
    freshListLeftGapCount_eq_of_mem_iff hne hm,
    freshListRightGapCount_eq_of_mem_iff hne hm,
    freshListSeparationCount_eq_of_mem_iff hne hm⟩

/-- Reordering the rosters changes none of the six merged
    counts. -/
theorem freshList_counts_flatten_perm
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) (h : List.Perm X Y) :
    freshListOverlapCount X.flatten
        = freshListOverlapCount Y.flatten
    ∧ freshListSpanCount X.flatten
        = freshListSpanCount Y.flatten
    ∧ freshListGapCount X.flatten
        = freshListGapCount Y.flatten
    ∧ freshListLeftGapCount X.flatten
        = freshListLeftGapCount Y.flatten
    ∧ freshListRightGapCount X.flatten
        = freshListRightGapCount Y.flatten
    ∧ freshListSeparationCount X.flatten
        = freshListSeparationCount Y.flatten :=
  freshList_counts_flatten_eq_of_mem_iff hne
    (fun c => by
      constructor
      · rintro ⟨xs, hxs, hc⟩
        exact ⟨xs, h.subset hxs, hc⟩
      · rintro ⟨ys, hys, hc⟩
        exact ⟨ys, h.symm.subset hys, hc⟩)

/-- Listing the same roster twice changes none of the six
    merged counts. -/
theorem freshList_counts_flatten_dup_roster
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hne : (xs :: X).flatten ≠ []) :
    freshListOverlapCount (xs :: xs :: X).flatten
        = freshListOverlapCount (xs :: X).flatten
    ∧ freshListSpanCount (xs :: xs :: X).flatten
        = freshListSpanCount (xs :: X).flatten
    ∧ freshListGapCount (xs :: xs :: X).flatten
        = freshListGapCount (xs :: X).flatten
    ∧ freshListLeftGapCount (xs :: xs :: X).flatten
        = freshListLeftGapCount (xs :: X).flatten
    ∧ freshListRightGapCount (xs :: xs :: X).flatten
        = freshListRightGapCount (xs :: X).flatten
    ∧ freshListSeparationCount (xs :: xs :: X).flatten
        = freshListSeparationCount (xs :: X).flatten := by
  have hne' : (xs :: xs :: X).flatten ≠ [] := by
    cases xs with
    | nil => simpa using hne
    | cons c cs => simp [List.flatten_cons]
  exact freshList_counts_flatten_eq_of_mem_iff hne'
    (fun c => by
      constructor
      · rintro ⟨ys, hys, hc⟩
        simp only [List.mem_cons] at hys ⊢
        rcases hys with rfl | rfl | hys
        · exact ⟨ys, Or.inl rfl, hc⟩
        · exact ⟨ys, Or.inl rfl, hc⟩
        · exact ⟨ys, Or.inr hys, hc⟩
      · rintro ⟨ys, hys, hc⟩
        simp only [List.mem_cons] at hys ⊢
        rcases hys with rfl | hys
        · exact ⟨ys, Or.inl rfl, hc⟩
        · exact ⟨ys, Or.inr (Or.inr hys), hc⟩)

/-- Splitting one roster into two, or merging two rosters
    into one, changes none of the six merged counts:
    regrouping cannot launder a batch report. -/
theorem freshList_counts_flatten_split_roster
    {xs ys : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hne : ((xs ++ ys) :: X).flatten ≠ []) :
    freshListOverlapCount ((xs ++ ys) :: X).flatten
        = freshListOverlapCount (xs :: ys :: X).flatten
    ∧ freshListSpanCount ((xs ++ ys) :: X).flatten
        = freshListSpanCount (xs :: ys :: X).flatten
    ∧ freshListGapCount ((xs ++ ys) :: X).flatten
        = freshListGapCount (xs :: ys :: X).flatten
    ∧ freshListLeftGapCount ((xs ++ ys) :: X).flatten
        = freshListLeftGapCount (xs :: ys :: X).flatten
    ∧ freshListRightGapCount ((xs ++ ys) :: X).flatten
        = freshListRightGapCount (xs :: ys :: X).flatten
    ∧ freshListSeparationCount ((xs ++ ys) :: X).flatten
        = freshListSeparationCount (xs :: ys :: X).flatten :=
  freshList_counts_flatten_eq_of_mem_iff hne
    (fun c => by
      constructor
      · rintro ⟨zs, hzs, hc⟩
        simp only [List.mem_cons] at hzs
        rcases hzs with rfl | hzs
        · rw [List.mem_append] at hc
          rcases hc with hc | hc
          · exact ⟨xs, by simp, hc⟩
          · exact ⟨ys, by simp, hc⟩
        · exact ⟨zs, by simp [hzs], hc⟩
      · rintro ⟨zs, hzs, hc⟩
        simp only [List.mem_cons] at hzs
        rcases hzs with rfl | rfl | hzs
        · exact ⟨zs ++ ys, by simp,
            List.mem_append_left ys hc⟩
        · exact ⟨xs ++ zs, by simp,
            List.mem_append_right xs hc⟩
        · exact ⟨zs, by simp [hzs], hc⟩)

/-- Swapping two sub-batches changes none of the six
    merged counts. -/
theorem freshList_counts_flatten_append_comm
    {X Y : List (List (Nat × Nat))}
    (hne : (X ++ Y).flatten ≠ []) :
    freshListOverlapCount (X ++ Y).flatten
        = freshListOverlapCount (Y ++ X).flatten
    ∧ freshListSpanCount (X ++ Y).flatten
        = freshListSpanCount (Y ++ X).flatten
    ∧ freshListGapCount (X ++ Y).flatten
        = freshListGapCount (Y ++ X).flatten
    ∧ freshListLeftGapCount (X ++ Y).flatten
        = freshListLeftGapCount (Y ++ X).flatten
    ∧ freshListRightGapCount (X ++ Y).flatten
        = freshListRightGapCount (Y ++ X).flatten
    ∧ freshListSeparationCount (X ++ Y).flatten
        = freshListSeparationCount (Y ++ X).flatten :=
  freshList_counts_flatten_eq_of_mem_iff hne
    (fun c => by
      constructor
      · rintro ⟨xs, hxs, hc⟩
        rw [List.mem_append] at hxs
        exact ⟨xs, List.mem_append.mpr hxs.symm, hc⟩
      · rintro ⟨xs, hxs, hc⟩
        rw [List.mem_append] at hxs
        exact ⟨xs, List.mem_append.mpr hxs.symm, hc⟩)

/-- Honest limits, concretely: regrouping, reordering, or
    duplicating rosters over offsets 0,1,2 keeps overlap
    3, span 7, gap 4, left 2, right 2, separation 0,
    while a genuinely new offset-10 committee moves gap
    to 15 and separation to 5. -/
theorem fresh_signer_list_flatten_invariance_concrete :
    freshListOverlapCount [[(0, 5), (2, 5)], [(1, 5)]].flatten
      = 3
    ∧ freshListSpanCount [[(1, 5)], [(2, 5)], [(0, 5)]].flatten
      = 7
    ∧ freshListGapCount
        [[(0, 5)], [(0, 5)], [(1, 5)], [(2, 5)]].flatten = 4
    ∧ freshListLeftGapCount [[(0, 5), (1, 5), (2, 5)]].flatten
      = 2
    ∧ freshListRightGapCount [[(2, 5)], [(0, 5), (1, 5)]].flatten
      = 2
    ∧ freshListSeparationCount
        [[(0, 5)], [(1, 5)], [(2, 5)]].flatten = 0
    ∧ freshListGapCount
        [[(0, 5)], [(1, 5)], [(2, 5)], [(10, 5)]].flatten = 15
    ∧ freshListSeparationCount
        [[(0, 5)], [(1, 5)], [(2, 5)], [(10, 5)]].flatten
      = 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshList_counts_flatten_eq_of_mem_iff
#print axioms freshList_counts_flatten_perm
#print axioms freshList_counts_flatten_dup_roster
#print axioms freshList_counts_flatten_split_roster
#print axioms freshList_counts_flatten_append_comm
#print axioms fresh_signer_list_flatten_invariance_concrete
