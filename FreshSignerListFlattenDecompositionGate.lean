import FreshSignerListFlattenSandwichGate

/-! Phase 294: Fresh-signer list flatten decomposition
gate — Phase 286 split one roster's disagreement gap into
left shift, right extension, and separation, with the
exact identity `left + right = gap + separation`. Phase
294 lifts that decomposition to a whole batch of rosters:
the merged identity holds for the flatten
(`freshListLeft_add_right_flatten`), the clean form
`merged gap = merged left + merged right` holds iff the
merged separation is zero
(`freshListGapCount_flatten_eq_left_add_right_iff`), and
positive merged overlap forces that clean form
(`freshListGapCount_flatten_eq_left_add_right_of_overlap_pos`).
Merging can never hide any roster's components: each
roster's left shift, right extension, and separation all
sit below the merged ones
(`freshList_components_le_flatten_of_mem`), so a roster
that is already separated stays separated in every batch
containing it, and zero merged separation forces zero
separation on every roster
(`freshListSeparationCount_flatten_eq_zero`). Positive
merged separation means no common seat in the whole
batch and is witnessed by two committees, possibly in
different rosters, that do not even touch
(`freshListSeparationCount_flatten_pos_witness`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_decomposition_concrete`):
rosters at offsets 0,1,2 (size 5) merge to left 2,
right 2, gap 4, separation 0; adding an offset-10 roster
grows left and right to 10 each but gap only to 15, the
missing 5 being separation, so merged left plus right
overcounts the merged gap in general and per-roster
clean decompositions cannot certify a touching merge.
Exact seat arithmetic only: ids are deterministic from
the certificate, so a common id is a shared seat, not a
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

/-- Exact merged decomposition: merged left shift plus
    merged right extension equals merged gap plus merged
    separation, for every batch of rosters. -/
theorem freshListLeft_add_right_flatten
    {X : List (List (Nat × Nat))} :
    freshListLeftGapCount X.flatten
        + freshListRightGapCount X.flatten
      = freshListGapCount X.flatten
        + freshListSeparationCount X.flatten :=
  freshListLeft_add_right

/-- The clean merged decomposition holds iff the merged
    separation is zero, i.e. the batch's committees
    overlap or touch. -/
theorem freshListGapCount_flatten_eq_left_add_right_iff
    {X : List (List (Nat × Nat))} :
    freshListGapCount X.flatten
        = freshListLeftGapCount X.flatten
          + freshListRightGapCount X.flatten
      ↔ freshListSeparationCount X.flatten = 0 :=
  freshListGapCount_eq_left_add_right_iff

/-- Positive merged common-seat count forces zero merged
    separation and the clean decomposition of the merged
    gap into left shift plus right extension. -/
theorem freshListGapCount_flatten_eq_left_add_right_of_overlap_pos
    {X : List (List (Nat × Nat))}
    (h : 0 < freshListOverlapCount X.flatten) :
    freshListSeparationCount X.flatten = 0
    ∧ freshListGapCount X.flatten
        = freshListLeftGapCount X.flatten
          + freshListRightGapCount X.flatten :=
  freshListGapCount_eq_left_add_right_of_overlap_pos h

/-- Merging never hides a roster's components: every
    roster's left shift, right extension, and separation
    sit below the merged ones. -/
theorem freshList_components_le_flatten_of_mem
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hxs : xs ≠ []) (hmem : xs ∈ X) :
    freshListLeftGapCount xs
        ≤ freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount xs
        ≤ freshListRightGapCount X.flatten
    ∧ freshListSeparationCount xs
        ≤ freshListSeparationCount X.flatten :=
  ⟨freshListLeftGapCount_le_of_subset hxs
      (fun _ hc =>
        freshList_mem_flatten.mpr ⟨xs, hmem, hc⟩),
    freshListRightGapCount_le_of_subset hxs
      (fun _ hc =>
        freshList_mem_flatten.mpr ⟨xs, hmem, hc⟩),
    freshListSeparationCount_le_of_subset hxs
      (fun _ hc =>
        freshList_mem_flatten.mpr ⟨xs, hmem, hc⟩)⟩

/-- Zero merged separation forces zero separation on
    every roster: a touching merge contains only
    touching rosters. -/
theorem freshListSeparationCount_flatten_eq_zero
    {X : List (List (Nat × Nat))}
    (h : freshListSeparationCount X.flatten = 0) :
    ∀ xs ∈ X, xs ≠ []
      → freshListSeparationCount xs = 0 := by
  intro xs hmem hxs
  have hb :=
    (freshList_components_le_flatten_of_mem hxs hmem).2.2
  omega

/-- Positive merged separation means no common seat in
    the whole batch, witnessed by two committees,
    possibly in different rosters, whose intervals do
    not even touch, with the overshoot exactly the
    merged separation. -/
theorem freshListSeparationCount_flatten_pos_witness
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : 0 < freshListSeparationCount X.flatten) :
    freshListOverlapCount X.flatten = 0
    ∧ ∃ xs ∈ X, ∃ c ∈ xs, ∃ ys ∈ X, ∃ d ∈ ys,
      d.1 + d.2 + freshListSeparationCount X.flatten
        = c.1 := by
  obtain ⟨_, _, ⟨xs, hxs, c, hc, hceq⟩,
    ⟨ys, hys, d, hd, hdeq⟩⟩ :=
    exists_freshList_flatten_extrema hne
  refine ⟨freshListOverlapCount_eq_zero_of_separation_pos h,
    xs, hxs, c, hc, ys, hys, d, hd, ?_⟩
  simp only [freshListSeparationCount] at h ⊢
  omega

/-- Honest limits, concretely: offsets 0,1,2 merge to
    left 2, right 2, gap 4, separation 0; adding offset
    10 grows left and right to 10 each with gap 15 and
    separation 5, so merged left plus right overcounts
    the merged gap. -/
theorem fresh_signer_list_flatten_decomposition_concrete :
    freshListLeftGapCount [[(0, 5)], [(1, 5)],
        [(2, 5)]].flatten = 2
    ∧ freshListRightGapCount [[(0, 5)], [(1, 5)],
        [(2, 5)]].flatten = 2
    ∧ freshListSeparationCount [[(0, 5)], [(1, 5)],
        [(2, 5)]].flatten = 0
    ∧ freshListLeftGapCount [[(0, 5)], [(1, 5)], [(2, 5)],
        [(10, 5)]].flatten = 10
    ∧ freshListRightGapCount [[(0, 5)], [(1, 5)], [(2, 5)],
        [(10, 5)]].flatten = 10
    ∧ freshListGapCount [[(0, 5)], [(1, 5)], [(2, 5)],
        [(10, 5)]].flatten = 15
    ∧ freshListSeparationCount [[(0, 5)], [(1, 5)],
        [(2, 5)], [(10, 5)]].flatten = 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshListLeft_add_right_flatten
#print axioms freshListGapCount_flatten_eq_left_add_right_iff
#print axioms
  freshListGapCount_flatten_eq_left_add_right_of_overlap_pos
#print axioms freshList_components_le_flatten_of_mem
#print axioms freshListSeparationCount_flatten_eq_zero
#print axioms freshListSeparationCount_flatten_pos_witness
#print axioms
  fresh_signer_list_flatten_decomposition_concrete
