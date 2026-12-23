import FreshSignerListFlattenGate

/-! Phase 292: Fresh-signer list flatten monotonicity
gate — Phase 291 merged any number of rosters at once and
showed the merged gap depends only on which committees
appear somewhere. Phase 292 proves the merged gap is
monotone in the batch: refining a batch committee-wise
(`freshListGapCount_flatten_le_of_refines`), taking a
sub-batch (`freshListGapCount_flatten_le_of_subset`,
`freshListGapCount_flatten_le_of_sublist`), consing one
more roster on (`freshListGapCount_flatten_cons_ge`), or
appending a whole second batch
(`freshListGapCount_flatten_append_ge`) can never shrink
the merged gap. So disagreement cannot be hidden by
dropping rosters from a report, and a zero gap for a
combined batch forces zero gap on each part
(`freshListGapCount_flatten_append_eq_zero`). The one
addition that provably changes nothing is a roster whose
committees are already present
(`freshListGapCount_flatten_cons_eq_of_present`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_monotonicity_concrete`):
adding an offset-10 roster to an offset-0 roster grows
the gap from 0 to 15, adding an already-present roster
keeps it at 4, and a sub-batch chain runs 0 ≤ 4 ≤ 15, so
monotonicity is not equality in general and per-batch
zero-gap reports still cannot certify a unanimous merge.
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

/-- Refining a batch committee-wise never shrinks the
    merged gap: if every committee of the first batch
    appears somewhere in the second, its gap is at most
    the second batch's gap. -/
theorem freshListGapCount_flatten_le_of_refines
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : ∀ c ∈ X.flatten, c ∈ Y.flatten) :
    freshListGapCount X.flatten
      ≤ freshListGapCount Y.flatten :=
  freshListGapCount_le_of_subset hne h

/-- A sub-batch never has a larger merged gap than the
    whole batch: dropping rosters from a report cannot
    hide disagreement that is still reported, and the
    full batch's gap bounds every sub-batch's. -/
theorem freshListGapCount_flatten_le_of_subset
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : ∀ xs ∈ X, xs ∈ Y) :
    freshListGapCount X.flatten
      ≤ freshListGapCount Y.flatten :=
  freshListGapCount_flatten_le_of_refines hne
    (fun c hc => by
      obtain ⟨xs, hxs, hcxs⟩ :=
        freshList_mem_flatten.mp hc
      exact freshList_mem_flatten.mpr ⟨xs, h xs hxs, hcxs⟩)

/-- A sublist batch (same rosters, some dropped, order
    kept) never has a larger merged gap. -/
theorem freshListGapCount_flatten_le_of_sublist
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) (h : List.Sublist X Y) :
    freshListGapCount X.flatten
      ≤ freshListGapCount Y.flatten :=
  freshListGapCount_flatten_le_of_subset hne
    (fun _xs hxs => h.subset hxs)

/-- Consing one more roster onto a nonempty batch never
    shrinks the merged gap. -/
theorem freshListGapCount_flatten_cons_ge
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListGapCount X.flatten
      ≤ freshListGapCount (xs :: X).flatten :=
  freshListGapCount_flatten_le_of_subset hne
    (fun _ys hys => List.mem_cons_of_mem xs hys)

/-- Appending a whole second batch of rosters never
    shrinks the merged gap. -/
theorem freshListGapCount_flatten_append_ge
    {X Y : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListGapCount X.flatten
      ≤ freshListGapCount (X ++ Y).flatten :=
  freshListGapCount_flatten_le_of_subset hne
    (fun _xs hxs => List.mem_append_left Y hxs)

/-- Appending on the left is monotone too: the second
    batch's gap never exceeds the combined gap. -/
theorem freshListGapCount_flatten_append_ge_right
    {X Y : List (List (Nat × Nat))}
    (hne : Y.flatten ≠ []) :
    freshListGapCount Y.flatten
      ≤ freshListGapCount (X ++ Y).flatten :=
  freshListGapCount_flatten_le_of_subset hne
    (fun _xs hxs => List.mem_append_right X hxs)

/-- A zero gap for a combined batch forces zero gap on
    each part: unanimity of the merge cannot be faked by
    splitting a disagreeing batch in two. -/
theorem freshListGapCount_flatten_append_eq_zero
    {X Y : List (List (Nat × Nat))}
    (hneX : X.flatten ≠ []) (hneY : Y.flatten ≠ [])
    (h : freshListGapCount (X ++ Y).flatten = 0) :
    freshListGapCount X.flatten = 0
      ∧ freshListGapCount Y.flatten = 0 := by
  have h1 := freshListGapCount_flatten_append_ge hneX (Y := Y)
  have h2 :=
    freshListGapCount_flatten_append_ge_right hneY (X := X)
  omega

/-- The one addition that changes nothing: consing a
    roster whose committees are already present somewhere
    in the batch leaves the merged gap exactly unchanged. -/
theorem freshListGapCount_flatten_cons_eq_of_present
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : ∀ c ∈ xs, c ∈ X.flatten) :
    freshListGapCount (xs :: X).flatten
      = freshListGapCount X.flatten := by
  have hne' : (xs :: X).flatten ≠ [] := by
    cases hX : X.flatten with
    | nil => exact absurd hX hne
    | cons c cs =>
      simp [List.flatten_cons, hX]
  exact freshListGapCount_eq_of_mem_iff hne'
    (fun c => by
      simp only [List.flatten_cons, List.mem_append]
      constructor
      · rintro (hc | hc)
        · exact h c hc
        · exact hc
      · intro hc
        exact Or.inr hc)

/-- Honest limits, concretely: adding an offset-10 roster
    to an offset-0 roster grows the gap from 0 to 15;
    adding an already-present roster keeps the gap at 4;
    a sub-batch chain runs 0 ≤ 4 ≤ 15, so monotonicity is
    not equality in general. -/
theorem fresh_signer_list_flatten_monotonicity_concrete :
    freshListGapCount [[(0, 5)]].flatten = 0
    ∧ freshListGapCount [[(10, 5)], [(0, 5)]].flatten = 15
    ∧ freshListGapCount [[(1, 5)], [(0, 5)], [(1, 5)],
        [(2, 5)]].flatten = 4
    ∧ freshListGapCount [[(0, 5)], [(1, 5)],
        [(2, 5)]].flatten = 4
    ∧ freshListGapCount [[(0, 5)], [(10, 5)]].flatten
        = 15 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshListGapCount_flatten_le_of_refines
#print axioms freshListGapCount_flatten_le_of_subset
#print axioms freshListGapCount_flatten_le_of_sublist
#print axioms freshListGapCount_flatten_cons_ge
#print axioms freshListGapCount_flatten_append_ge
#print axioms freshListGapCount_flatten_append_ge_right
#print axioms freshListGapCount_flatten_append_eq_zero
#print axioms freshListGapCount_flatten_cons_eq_of_present
#print axioms fresh_signer_list_flatten_monotonicity_concrete
