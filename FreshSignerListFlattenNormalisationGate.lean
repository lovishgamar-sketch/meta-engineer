import FreshSignerListFlattenSqueezeGate

/-! Phase 298: Fresh-signer list flatten normalisation
gate — Phases 295-297 proved regrouping, enlarging, and
squeezing laws for the six merged counts. Phase 298
proves the normalisation laws a report pipeline needs:
padding a batch cannot move any count. Appending the
whole batch to itself
(`freshList_counts_flatten_append_self_eq`), consing an
empty roster (`freshList_counts_flatten_cons_nil_eq`),
reversing the batch order
(`freshList_counts_flatten_reverse_eq`), and reversing
every roster internally
(`freshList_counts_flatten_map_reverse_eq`) all leave
overlap, span, gap, left, right, and separation exactly
unchanged. So duplicate submissions, empty reports, and
order shuffles are normalised away by the counts
themselves: no padding attack can inflate or deflate a
merged report.

Honest limits, proved concretely
(`fresh_signer_list_flatten_normalisation_concrete`):
the same invariance means the counts cannot certify how
many reports were submitted. Offsets 0, 2 (size 5) as two
rosters and the same batch doubled with an empty roster
added (five rosters) give identical counts — overlap 3,
span 7, gap 4, left 2, right 2, separation 0 — although
the roster count differs, so report multiplicity and
empty submissions are invisible to these counts and must
be audited separately. Exact seat arithmetic only: ids
are deterministic from the certificate, so a common id
is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. -/

/-- Appending the whole batch to itself (duplicate
    submission of every roster) changes none of the six
    merged counts. -/
theorem freshList_counts_flatten_append_self_eq
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount (X ++ X).flatten
        = freshListOverlapCount X.flatten
    ∧ freshListSpanCount (X ++ X).flatten
        = freshListSpanCount X.flatten
    ∧ freshListGapCount (X ++ X).flatten
        = freshListGapCount X.flatten
    ∧ freshListLeftGapCount (X ++ X).flatten
        = freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount (X ++ X).flatten
        = freshListRightGapCount X.flatten
    ∧ freshListSeparationCount (X ++ X).flatten
        = freshListSeparationCount X.flatten :=
  freshList_counts_flatten_append_eq_of_present hne
    (fun _ hc => hc)

/-- Consing an empty roster (an empty report) changes
    none of the six merged counts. -/
theorem freshList_counts_flatten_cons_nil_eq
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount ([] :: X).flatten
        = freshListOverlapCount X.flatten
    ∧ freshListSpanCount ([] :: X).flatten
        = freshListSpanCount X.flatten
    ∧ freshListGapCount ([] :: X).flatten
        = freshListGapCount X.flatten
    ∧ freshListLeftGapCount ([] :: X).flatten
        = freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount ([] :: X).flatten
        = freshListRightGapCount X.flatten
    ∧ freshListSeparationCount ([] :: X).flatten
        = freshListSeparationCount X.flatten :=
  freshList_counts_flatten_cons_eq_of_present hne
    (fun _ hc => by cases hc)

/-- Reversing the order of rosters in the batch changes
    none of the six merged counts. -/
theorem freshList_counts_flatten_reverse_eq
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount X.reverse.flatten
        = freshListOverlapCount X.flatten
    ∧ freshListSpanCount X.reverse.flatten
        = freshListSpanCount X.flatten
    ∧ freshListGapCount X.reverse.flatten
        = freshListGapCount X.flatten
    ∧ freshListLeftGapCount X.reverse.flatten
        = freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount X.reverse.flatten
        = freshListRightGapCount X.flatten
    ∧ freshListSeparationCount X.reverse.flatten
        = freshListSeparationCount X.flatten := by
  have hne' : X.reverse.flatten ≠ [] := by
    intro hempty
    apply hne
    cases hX : X.flatten with
    | nil => rfl
    | cons c cs =>
      exfalso
      have hc : c ∈ X.flatten := by rw [hX]; exact List.mem_cons_self
      rw [freshList_mem_flatten] at hc
      obtain ⟨xs, hxs, hcxs⟩ := hc
      have hc' : c ∈ X.reverse.flatten := by
        rw [freshList_mem_flatten]
        exact ⟨xs, List.mem_reverse.mpr hxs, hcxs⟩
      rw [hempty] at hc'
      cases hc'
  exact freshList_counts_flatten_eq_of_mutual hne'
    (fun c hc => by
      rw [freshList_mem_flatten] at hc ⊢
      obtain ⟨xs, hxs, hcxs⟩ := hc
      exact ⟨xs, List.mem_reverse.mp hxs, hcxs⟩)
    (fun c hc => by
      rw [freshList_mem_flatten] at hc ⊢
      obtain ⟨xs, hxs, hcxs⟩ := hc
      exact ⟨xs, List.mem_reverse.mpr hxs, hcxs⟩)

/-- Reversing every roster internally changes none of
    the six merged counts. -/
theorem freshList_counts_flatten_map_reverse_eq
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount (X.map List.reverse).flatten
        = freshListOverlapCount X.flatten
    ∧ freshListSpanCount (X.map List.reverse).flatten
        = freshListSpanCount X.flatten
    ∧ freshListGapCount (X.map List.reverse).flatten
        = freshListGapCount X.flatten
    ∧ freshListLeftGapCount (X.map List.reverse).flatten
        = freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount (X.map List.reverse).flatten
        = freshListRightGapCount X.flatten
    ∧ freshListSeparationCount (X.map List.reverse).flatten
        = freshListSeparationCount X.flatten := by
  have hne' : (X.map List.reverse).flatten ≠ [] := by
    intro hempty
    apply hne
    cases hX : X.flatten with
    | nil => rfl
    | cons c cs =>
      exfalso
      have hc : c ∈ X.flatten := by rw [hX]; exact List.mem_cons_self
      rw [freshList_mem_flatten] at hc
      obtain ⟨xs, hxs, hcxs⟩ := hc
      have hc' : c ∈ (X.map List.reverse).flatten := by
        rw [freshList_mem_flatten]
        exact ⟨xs.reverse, List.mem_map.mpr ⟨xs, hxs, rfl⟩,
          List.mem_reverse.mpr hcxs⟩
      rw [hempty] at hc'
      cases hc'
  exact freshList_counts_flatten_eq_of_mutual hne'
    (fun c hc => by
      rw [freshList_mem_flatten] at hc ⊢
      obtain ⟨ys, hys, hcys⟩ := hc
      obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hys
      exact ⟨xs, hxs, List.mem_reverse.mp hcys⟩)
    (fun c hc => by
      rw [freshList_mem_flatten] at hc ⊢
      obtain ⟨xs, hxs, hcxs⟩ := hc
      exact ⟨xs.reverse, List.mem_map.mpr ⟨xs, hxs, rfl⟩,
        List.mem_reverse.mpr hcxs⟩)

/-- Honest limits, concretely: doubling the batch and
    adding an empty roster leaves all six counts
    unchanged although the roster count grows from two
    to five, so the counts never certify how many
    reports were submitted. -/
theorem fresh_signer_list_flatten_normalisation_concrete :
    ([[(0, 5)], [(2, 5)]] : List (List (Nat × Nat))).length = 2
    ∧ (([] :: [[(0, 5)], [(2, 5)]]
        ++ [[(0, 5)], [(2, 5)]])
        : List (List (Nat × Nat))).length = 5
    ∧ freshListOverlapCount [[(0, 5)], [(2, 5)]].flatten = 3
    ∧ freshListSpanCount [[(0, 5)], [(2, 5)]].flatten = 7
    ∧ freshListGapCount [[(0, 5)], [(2, 5)]].flatten = 4
    ∧ freshListLeftGapCount [[(0, 5)], [(2, 5)]].flatten = 2
    ∧ freshListRightGapCount [[(0, 5)], [(2, 5)]].flatten = 2
    ∧ freshListSeparationCount [[(0, 5)], [(2, 5)]].flatten = 0
    ∧ freshListOverlapCount
        ([] :: [[(0, 5)], [(2, 5)]]
          ++ [[(0, 5)], [(2, 5)]]).flatten = 3
    ∧ freshListSpanCount
        ([] :: [[(0, 5)], [(2, 5)]]
          ++ [[(0, 5)], [(2, 5)]]).flatten = 7
    ∧ freshListGapCount
        ([] :: [[(0, 5)], [(2, 5)]]
          ++ [[(0, 5)], [(2, 5)]]).flatten = 4
    ∧ freshListLeftGapCount
        ([] :: [[(0, 5)], [(2, 5)]]
          ++ [[(0, 5)], [(2, 5)]]).flatten = 2
    ∧ freshListRightGapCount
        ([] :: [[(0, 5)], [(2, 5)]]
          ++ [[(0, 5)], [(2, 5)]]).flatten = 2
    ∧ freshListSeparationCount
        ([] :: [[(0, 5)], [(2, 5)]]
          ++ [[(0, 5)], [(2, 5)]]).flatten = 0 := by
  decide

#print axioms freshList_counts_flatten_append_self_eq
#print axioms freshList_counts_flatten_cons_nil_eq
#print axioms freshList_counts_flatten_reverse_eq
#print axioms freshList_counts_flatten_map_reverse_eq
#print axioms fresh_signer_list_flatten_normalisation_concrete
