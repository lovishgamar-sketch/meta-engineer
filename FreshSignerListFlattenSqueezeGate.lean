import FreshSignerListFlattenSubsetGate

/-! Phase 297: Fresh-signer list flatten squeeze gate —
Phase 295 proved regrouping cannot change the six merged
counts, and Phase 296 proved enlarging a batch moves
them only the honest way. Phase 297 proves the equality
side. Mutual committee-wise refinement forces all six
counts equal (`freshList_counts_flatten_eq_of_mutual`).
More generally, a middle batch sandwiched committee-wise
between two batches whose six counts already agree is
squeezed to exactly those counts
(`freshList_counts_flatten_squeeze`): no intermediate
report can hide between two equal endpoints. Appending
only committees already present, or consing a roster
whose committees are already present, changes none of
the six counts (`freshList_counts_flatten_append_eq_of_present`,
`freshList_counts_flatten_cons_eq_of_present`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_squeeze_concrete`): equality
of all six counts does NOT imply no new committee was
added. Offsets 0, 2 (size 5) and offsets 0, 1, 2 both
give overlap 3, span 7, gap 4, left 2, right 2,
separation 0, although offset 1 is genuinely new: a
committee strictly inside the existing envelope is
invisible to these six counts. So the squeeze certifies
the counts, never the roster contents. Exact seat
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
has run, and no lower-cost, margin, or superiority claim
is made. -/

/-- Mutual committee-wise refinement forces all six
    merged counts equal. -/
theorem freshList_counts_flatten_eq_of_mutual
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (hXY : ∀ c ∈ X.flatten, c ∈ Y.flatten)
    (hYX : ∀ c ∈ Y.flatten, c ∈ X.flatten) :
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
      rw [← freshList_mem_flatten, ← freshList_mem_flatten]
      exact ⟨fun hc => hXY c hc, fun hc => hYX c hc⟩)

/-- Squeeze: a batch committee-wise between two batches
    with identical six counts has exactly those counts. -/
theorem freshList_counts_flatten_squeeze
    {X Y Z : List (List (Nat × Nat))}
    (hneX : X.flatten ≠ []) (hneY : Y.flatten ≠ [])
    (hXY : ∀ c ∈ X.flatten, c ∈ Y.flatten)
    (hYZ : ∀ c ∈ Y.flatten, c ∈ Z.flatten)
    (hOverlap : freshListOverlapCount X.flatten
        = freshListOverlapCount Z.flatten)
    (hSpan : freshListSpanCount X.flatten
        = freshListSpanCount Z.flatten)
    (hGap : freshListGapCount X.flatten
        = freshListGapCount Z.flatten)
    (hLeft : freshListLeftGapCount X.flatten
        = freshListLeftGapCount Z.flatten)
    (hRight : freshListRightGapCount X.flatten
        = freshListRightGapCount Z.flatten)
    (hSep : freshListSeparationCount X.flatten
        = freshListSeparationCount Z.flatten) :
    freshListOverlapCount Y.flatten
        = freshListOverlapCount X.flatten
    ∧ freshListSpanCount Y.flatten
        = freshListSpanCount X.flatten
    ∧ freshListGapCount Y.flatten
        = freshListGapCount X.flatten
    ∧ freshListLeftGapCount Y.flatten
        = freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount Y.flatten
        = freshListRightGapCount X.flatten
    ∧ freshListSeparationCount Y.flatten
        = freshListSeparationCount X.flatten := by
  obtain ⟨ho1, hs1, hg1, hl1, hr1, hp1⟩ :=
    freshList_counts_flatten_le_of_refines hneX hXY
  obtain ⟨ho2, hs2, hg2, hl2, hr2, hp2⟩ :=
    freshList_counts_flatten_le_of_refines hneY hYZ
  omega

/-- Appending a batch whose committees are already present
    changes none of the six merged counts. -/
theorem freshList_counts_flatten_append_eq_of_present
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : ∀ c ∈ Y.flatten, c ∈ X.flatten) :
    freshListOverlapCount (X ++ Y).flatten
        = freshListOverlapCount X.flatten
    ∧ freshListSpanCount (X ++ Y).flatten
        = freshListSpanCount X.flatten
    ∧ freshListGapCount (X ++ Y).flatten
        = freshListGapCount X.flatten
    ∧ freshListLeftGapCount (X ++ Y).flatten
        = freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount (X ++ Y).flatten
        = freshListRightGapCount X.flatten
    ∧ freshListSeparationCount (X ++ Y).flatten
        = freshListSeparationCount X.flatten := by
  have hne' : (X ++ Y).flatten ≠ [] := by
    intro hempty
    apply hne
    rw [freshList_flatten_append] at hempty
    exact (List.append_eq_nil_iff.mp hempty).1
  exact freshList_counts_flatten_eq_of_mutual hne'
    (fun c hc => by
      rw [freshList_flatten_append] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hc
      · exact h c hc)
    (fun c hc => by
      rw [freshList_flatten_append]
      exact List.mem_append_left _ hc)

/-- Consing a roster whose committees are already present
    changes none of the six merged counts. -/
theorem freshList_counts_flatten_cons_eq_of_present
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : ∀ c ∈ xs, c ∈ X.flatten) :
    freshListOverlapCount (xs :: X).flatten
        = freshListOverlapCount X.flatten
    ∧ freshListSpanCount (xs :: X).flatten
        = freshListSpanCount X.flatten
    ∧ freshListGapCount (xs :: X).flatten
        = freshListGapCount X.flatten
    ∧ freshListLeftGapCount (xs :: X).flatten
        = freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount (xs :: X).flatten
        = freshListRightGapCount X.flatten
    ∧ freshListSeparationCount (xs :: X).flatten
        = freshListSeparationCount X.flatten := by
  have hne' : (xs :: X).flatten ≠ [] := by
    simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff,
      not_and]
    intro _
    exact hne
  exact freshList_counts_flatten_eq_of_mutual hne'
    (fun c hc => by
      simp only [List.flatten_cons, List.mem_append] at hc
      rcases hc with hc | hc
      · exact h c hc
      · exact hc)
    (fun c hc => by
      simp only [List.flatten_cons, List.mem_append]
      exact Or.inr hc)

/-- Honest limits, concretely: a genuinely new committee
    strictly inside the existing envelope (offset 1 added
    to offsets 0, 2, size 5) leaves all six counts
    unchanged, so count equality never certifies that no
    committee was added. -/
theorem fresh_signer_list_flatten_squeeze_concrete :
    (1, 5) ∉ [[(0, 5), (2, 5)]].flatten
    ∧ freshListOverlapCount [[(0, 5), (2, 5)]].flatten = 3
    ∧ freshListSpanCount [[(0, 5), (2, 5)]].flatten = 7
    ∧ freshListGapCount [[(0, 5), (2, 5)]].flatten = 4
    ∧ freshListLeftGapCount [[(0, 5), (2, 5)]].flatten = 2
    ∧ freshListRightGapCount [[(0, 5), (2, 5)]].flatten = 2
    ∧ freshListSeparationCount [[(0, 5), (2, 5)]].flatten = 0
    ∧ freshListOverlapCount
        [[(0, 5), (1, 5), (2, 5)]].flatten = 3
    ∧ freshListSpanCount
        [[(0, 5), (1, 5), (2, 5)]].flatten = 7
    ∧ freshListGapCount
        [[(0, 5), (1, 5), (2, 5)]].flatten = 4
    ∧ freshListLeftGapCount
        [[(0, 5), (1, 5), (2, 5)]].flatten = 2
    ∧ freshListRightGapCount
        [[(0, 5), (1, 5), (2, 5)]].flatten = 2
    ∧ freshListSeparationCount
        [[(0, 5), (1, 5), (2, 5)]].flatten = 0 := by
  decide

#print axioms freshList_counts_flatten_eq_of_mutual
#print axioms freshList_counts_flatten_squeeze
#print axioms freshList_counts_flatten_append_eq_of_present
#print axioms freshList_counts_flatten_cons_eq_of_present
#print axioms fresh_signer_list_flatten_squeeze_concrete
