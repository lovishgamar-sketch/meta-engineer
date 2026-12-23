import FreshSignerListTripleMergeGate

/-! Phase 291: Fresh-signer list flatten gate — Phases
288-290 gave exact merge laws for two and three rosters.
Phase 291 lifts them to any number of rosters merged at
once: the flatten of a list of rosters. Membership in the
flatten is exactly membership in some roster
(`freshList_mem_flatten`), so the merged gap depends only
on which committees appear somewhere, never on how they
are grouped into rosters, the order of rosters, or
duplicate rosters (`freshListGapCount_flatten_eq_of_mem_iff`,
`freshListGapCount_flatten_perm`,
`freshListGapCount_flatten_dup_roster`). Appending two
batches of rosters flattens to the append of the flattens
(`freshList_flatten_append`). Every roster's gap never
exceeds the merged gap
(`freshListGapCount_le_flatten_of_mem`): merging any
number of rosters cannot hide any roster's disagreement.
A zero merged gap forces zero gap on every roster
(`freshListGapCount_flatten_eq_zero`) and holds iff every
committee in every roster is identical
(`freshListGapCount_flatten_eq_zero_iff`) — per-roster
unanimity without cross-roster agreement is not enough,
for any roster count.

Honest limits, proved concretely
(`fresh_signer_list_flatten_concrete`): three zero-gap
singleton rosters at offsets 0, 1, 2 (size 5) flatten to
gap 4 in any roster order, offsets 0 and 10 flatten to
gap 15, and duplicating a roster changes nothing, so
per-roster zero-gap reports cannot certify a unanimous
merge at any scale; cross-roster agreement is needed.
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

/-- Membership in a flattened batch of rosters is exactly
    membership in some roster of the batch. -/
theorem freshList_mem_flatten
    {c : Nat × Nat} {X : List (List (Nat × Nat))} :
    c ∈ X.flatten ↔ ∃ xs ∈ X, c ∈ xs :=
  List.mem_flatten

/-- Flattening two batches of rosters is the append of
    the two flattens: batching never matters. -/
theorem freshList_flatten_append
    {X Y : List (List (Nat × Nat))} :
    (X ++ Y).flatten = X.flatten ++ Y.flatten :=
  List.flatten_append

/-- The merged gap depends only on which committees
    appear somewhere in the batch, never on grouping. -/
theorem freshListGapCount_flatten_eq_of_mem_iff
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : ∀ c, (∃ xs ∈ X, c ∈ xs)
      ↔ (∃ ys ∈ Y, c ∈ ys)) :
    freshListGapCount X.flatten
      = freshListGapCount Y.flatten :=
  freshListGapCount_eq_of_mem_iff hne
    (fun c => by
      rw [freshList_mem_flatten, freshList_mem_flatten]
      exact h c)

/-- Reordering the rosters never changes the merged gap. -/
theorem freshListGapCount_flatten_perm
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) (h : List.Perm X Y) :
    freshListGapCount X.flatten
      = freshListGapCount Y.flatten :=
  freshListGapCount_flatten_eq_of_mem_iff hne
    (fun c => by
      constructor
      · rintro ⟨xs, hxs, hc⟩
        exact ⟨xs, h.subset hxs, hc⟩
      · rintro ⟨ys, hys, hc⟩
        exact ⟨ys, h.symm.subset hys, hc⟩)

/-- Listing the same roster twice never changes the
    merged gap. -/
theorem freshListGapCount_flatten_dup_roster
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hne : (xs :: X).flatten ≠ []) :
    freshListGapCount (xs :: xs :: X).flatten
      = freshListGapCount (xs :: X).flatten := by
  have hne' : (xs :: xs :: X).flatten ≠ [] := by
    cases xs with
    | nil => simpa using hne
    | cons c cs => simp [List.flatten_cons]
  exact freshListGapCount_flatten_eq_of_mem_iff hne'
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

/-- Every roster's gap never exceeds the merged gap:
    merging any number of rosters cannot hide any
    roster's disagreement. -/
theorem freshListGapCount_le_flatten_of_mem
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hxs : xs ≠ []) (hmem : xs ∈ X) :
    freshListGapCount xs
      ≤ freshListGapCount X.flatten :=
  freshListGapCount_le_of_subset hxs
    (fun _ hc => freshList_mem_flatten.mpr ⟨xs, hmem, hc⟩)

/-- A zero merged gap forces zero gap on every roster. -/
theorem freshListGapCount_flatten_eq_zero
    {X : List (List (Nat × Nat))}
    (h : freshListGapCount X.flatten = 0) :
    ∀ xs ∈ X, xs ≠ [] → freshListGapCount xs = 0 := by
  intro xs hmem hxs
  have hb := freshListGapCount_le_flatten_of_mem hxs hmem
  omega

/-- Exact characterisation: the merged gap is zero iff
    every committee in every roster is identical.
    Per-roster unanimity alone is not enough; the rosters
    must also agree with each other. -/
theorem freshListGapCount_flatten_eq_zero_iff
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListGapCount X.flatten = 0
      ↔ ∀ c ∈ X.flatten, ∀ d ∈ X.flatten, c = d :=
  freshListGapCount_eq_zero_iff_all_eq hne

/-- Honest limits, concretely: three zero-gap singleton
    rosters at offsets 0, 1, 2 (size 5) flatten to gap 4
    in either roster order; offsets 0 and 10 flatten to
    gap 15; duplicating a roster changes nothing; three
    copies of one committee flatten to gap 0. -/
theorem fresh_signer_list_flatten_concrete :
    freshListGapCount [[(0, 5)], [(1, 5)], [(2, 5)]].flatten
      = 4
    ∧ freshListGapCount [[(2, 5)], [(0, 5)], [(1, 5)]].flatten
      = 4
    ∧ freshListGapCount [[(0, 5)], [(10, 5)]].flatten = 15
    ∧ freshListGapCount
        [[(0, 5)], [(0, 5)], [(1, 5)]].flatten
      = freshListGapCount [[(0, 5)], [(1, 5)]].flatten
    ∧ freshListGapCount [[(3, 5)], [(3, 5)]].flatten = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshList_mem_flatten
#print axioms freshList_flatten_append
#print axioms freshListGapCount_flatten_eq_of_mem_iff
#print axioms freshListGapCount_flatten_perm
#print axioms freshListGapCount_flatten_dup_roster
#print axioms freshListGapCount_le_flatten_of_mem
#print axioms freshListGapCount_flatten_eq_zero
#print axioms freshListGapCount_flatten_eq_zero_iff
#print axioms fresh_signer_list_flatten_concrete
