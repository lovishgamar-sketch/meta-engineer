import FreshSignerListFlattenInvarianceGate

/-! Phase 296: Fresh-signer list flatten subset gate —
Phase 295 proved all six merged counts are invariant
under regrouping. Phase 296 proves the complementary
direction package: enlarging a batch committee-wise
moves every count the honest way and never the flattering
way. If every committee of batch `X` appears somewhere in
batch `Y`, then the merged overlap of `Y` is at most that
of `X`, while span, gap, left shift, right extension, and
separation of `X` are each at most those of `Y`
(`freshList_counts_flatten_le_of_refines`). Corollaries:
a sub-batch (`freshList_counts_flatten_le_of_subset`),
consing one more roster
(`freshList_counts_flatten_cons`), and appending a whole
second batch (`freshList_counts_flatten_append`) can
never raise overlap or lower any of the other five, so
dropping rosters from a report is the only way to flatter
it — and Phase 295 says regrouping what remains cannot.
A zero separation or zero gap for the enlarged batch
forces the same zero on the smaller batch
(`freshList_zero_flatten_of_refines`): touching and
unanimity cannot be manufactured by adding committees.

Honest limits, proved concretely
(`fresh_signer_list_flatten_subset_concrete`): offsets
0, 1 (size 5) give overlap 4, span 6, gap 2, left 1,
right 1, separation 0; adding an offset-10 committee
drops overlap to 0 and raises span to 15, gap to 15,
left and right to 10 each, separation to 5 — every count
moves against the flattering direction at once. Exact
seat arithmetic only: ids are deterministic from the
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

/-- Enlarging a batch committee-wise moves all six merged
    counts the honest way: overlap never rises, and span,
    gap, left shift, right extension, and separation never
    fall. -/
theorem freshList_counts_flatten_le_of_refines
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : ∀ c ∈ X.flatten, c ∈ Y.flatten) :
    freshListOverlapCount Y.flatten
        ≤ freshListOverlapCount X.flatten
    ∧ freshListSpanCount X.flatten
        ≤ freshListSpanCount Y.flatten
    ∧ freshListGapCount X.flatten
        ≤ freshListGapCount Y.flatten
    ∧ freshListLeftGapCount X.flatten
        ≤ freshListLeftGapCount Y.flatten
    ∧ freshListRightGapCount X.flatten
        ≤ freshListRightGapCount Y.flatten
    ∧ freshListSeparationCount X.flatten
        ≤ freshListSeparationCount Y.flatten :=
  ⟨freshListOverlapCount_le_of_subset hne h,
    freshListSpanCount_le_of_subset hne h,
    freshListGapCount_le_of_subset hne h,
    freshListLeftGapCount_le_of_subset hne h,
    freshListRightGapCount_le_of_subset hne h,
    freshListSeparationCount_le_of_subset hne h⟩

/-- A sub-batch never beats the whole batch on any count:
    its overlap is at least the whole batch's, and its
    span, gap, left, right, and separation are at most. -/
theorem freshList_counts_flatten_le_of_subset
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : ∀ xs ∈ X, xs ∈ Y) :
    freshListOverlapCount Y.flatten
        ≤ freshListOverlapCount X.flatten
    ∧ freshListSpanCount X.flatten
        ≤ freshListSpanCount Y.flatten
    ∧ freshListGapCount X.flatten
        ≤ freshListGapCount Y.flatten
    ∧ freshListLeftGapCount X.flatten
        ≤ freshListLeftGapCount Y.flatten
    ∧ freshListRightGapCount X.flatten
        ≤ freshListRightGapCount Y.flatten
    ∧ freshListSeparationCount X.flatten
        ≤ freshListSeparationCount Y.flatten :=
  freshList_counts_flatten_le_of_refines hne
    (fun c hc => by
      obtain ⟨xs, hxs, hcxs⟩ :=
        freshList_mem_flatten.mp hc
      exact freshList_mem_flatten.mpr ⟨xs, h xs hxs, hcxs⟩)

/-- Consing one more roster onto a nonempty batch never
    raises overlap and never lowers the other five counts. -/
theorem freshList_counts_flatten_cons
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount (xs :: X).flatten
        ≤ freshListOverlapCount X.flatten
    ∧ freshListSpanCount X.flatten
        ≤ freshListSpanCount (xs :: X).flatten
    ∧ freshListGapCount X.flatten
        ≤ freshListGapCount (xs :: X).flatten
    ∧ freshListLeftGapCount X.flatten
        ≤ freshListLeftGapCount (xs :: X).flatten
    ∧ freshListRightGapCount X.flatten
        ≤ freshListRightGapCount (xs :: X).flatten
    ∧ freshListSeparationCount X.flatten
        ≤ freshListSeparationCount (xs :: X).flatten :=
  freshList_counts_flatten_le_of_subset hne
    (fun _ys hys => List.mem_cons_of_mem xs hys)

/-- Appending a whole second batch never raises overlap
    and never lowers the other five counts. -/
theorem freshList_counts_flatten_append
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount (X ++ Y).flatten
        ≤ freshListOverlapCount X.flatten
    ∧ freshListSpanCount X.flatten
        ≤ freshListSpanCount (X ++ Y).flatten
    ∧ freshListGapCount X.flatten
        ≤ freshListGapCount (X ++ Y).flatten
    ∧ freshListLeftGapCount X.flatten
        ≤ freshListLeftGapCount (X ++ Y).flatten
    ∧ freshListRightGapCount X.flatten
        ≤ freshListRightGapCount (X ++ Y).flatten
    ∧ freshListSeparationCount X.flatten
        ≤ freshListSeparationCount (X ++ Y).flatten :=
  freshList_counts_flatten_le_of_subset hne
    (fun _xs hxs => List.mem_append_left Y hxs)

/-- Touching and unanimity cannot be manufactured by
    adding committees: zero separation or zero gap for
    the enlarged batch forces the same zero on the
    smaller batch. -/
theorem freshList_zero_flatten_of_refines
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : ∀ c ∈ X.flatten, c ∈ Y.flatten)
    (hsep : freshListSeparationCount Y.flatten = 0)
    (hgap : freshListGapCount Y.flatten = 0) :
    freshListSeparationCount X.flatten = 0
    ∧ freshListGapCount X.flatten = 0 := by
  obtain ⟨-, -, hg, -, -, hs⟩ :=
    freshList_counts_flatten_le_of_refines hne h
  omega

/-- Honest limits, concretely: offsets 0, 1 give overlap
    4, span 6, gap 2, left 1, right 1, separation 0;
    adding offset 10 drops overlap to 0 and raises span
    and gap to 15, left and right to 10, separation to 5. -/
theorem fresh_signer_list_flatten_subset_concrete :
    freshListOverlapCount [[(0, 5), (1, 5)]].flatten = 4
    ∧ freshListSpanCount [[(0, 5), (1, 5)]].flatten = 6
    ∧ freshListGapCount [[(0, 5), (1, 5)]].flatten = 2
    ∧ freshListLeftGapCount [[(0, 5), (1, 5)]].flatten = 1
    ∧ freshListRightGapCount [[(0, 5), (1, 5)]].flatten = 1
    ∧ freshListSeparationCount [[(0, 5), (1, 5)]].flatten = 0
    ∧ freshListOverlapCount
        [[(0, 5), (1, 5)], [(10, 5)]].flatten = 0
    ∧ freshListSpanCount
        [[(0, 5), (1, 5)], [(10, 5)]].flatten = 15
    ∧ freshListGapCount
        [[(0, 5), (1, 5)], [(10, 5)]].flatten = 15
    ∧ freshListLeftGapCount
        [[(0, 5), (1, 5)], [(10, 5)]].flatten = 10
    ∧ freshListRightGapCount
        [[(0, 5), (1, 5)], [(10, 5)]].flatten = 10
    ∧ freshListSeparationCount
        [[(0, 5), (1, 5)], [(10, 5)]].flatten = 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshList_counts_flatten_le_of_refines
#print axioms freshList_counts_flatten_le_of_subset
#print axioms freshList_counts_flatten_cons
#print axioms freshList_counts_flatten_append
#print axioms freshList_zero_flatten_of_refines
#print axioms fresh_signer_list_flatten_subset_concrete
