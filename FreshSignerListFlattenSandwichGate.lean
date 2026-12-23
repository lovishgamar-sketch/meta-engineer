import FreshSignerListFlattenMonotonicityGate

/-! Phase 293: Fresh-signer list flatten sandwich gate —
Phases 291-292 merged any number of rosters and proved
the merged gap is monotone in the batch. Phase 293 gives
the two-sided sandwich for the whole batch: merging can
only shrink the common-seat overlap
(`freshListOverlapCount_flatten_le_of_mem`), only grow
the span (`freshListSpanCount_flatten_ge_of_mem`), and
only grow the gap, all three at once
(`freshList_flatten_sandwich_of_mem`). Every committee in
every roster has its size sandwiched between the merged
overlap and the merged span
(`freshList_size_sandwich_flatten`), and merged overlap
plus merged gap is exactly the merged span
(`freshListOverlap_add_gap_flatten`), so no seat is
double-counted or lost at batch scale. Finally each of
the four extrema that determine the merged counts is
attained by an actual committee in an actual roster of
the batch (`exists_freshList_flatten_extrema`): the
merged numbers are never phantom values no committee
realises.

Honest limits, proved concretely
(`fresh_signer_list_flatten_sandwich_concrete`): rosters
at offsets 0,1,2 (size 5) merge to overlap 3, span 7,
gap 4; adding an offset-10 roster drops overlap to 0
and grows span/gap to 15, so the sandwich bounds are
not equalities in general and per-roster reports still
cannot certify a unanimous merge. Exact seat arithmetic
only: ids are deterministic from the certificate, so a
common id is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. -/

/-- Merging a batch can only shrink the common-seat
    overlap: the merged overlap never exceeds any single
    roster's overlap. -/
theorem freshListOverlapCount_flatten_le_of_mem
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hxs : xs ≠ []) (hmem : xs ∈ X) :
    freshListOverlapCount X.flatten
      ≤ freshListOverlapCount xs :=
  freshListOverlapCount_le_of_subset hxs
    (fun _ hc => freshList_mem_flatten.mpr ⟨xs, hmem, hc⟩)

/-- Merging a batch can only grow the span: every
    roster's span never exceeds the merged span. -/
theorem freshListSpanCount_flatten_ge_of_mem
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hxs : xs ≠ []) (hmem : xs ∈ X) :
    freshListSpanCount xs
      ≤ freshListSpanCount X.flatten :=
  freshListSpanCount_le_of_subset hxs
    (fun _ hc => freshList_mem_flatten.mpr ⟨xs, hmem, hc⟩)

/-- The full sandwich for one roster inside a batch:
    merged overlap ≤ roster overlap, roster span ≤ merged
    span, roster gap ≤ merged gap. -/
theorem freshList_flatten_sandwich_of_mem
    {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hxs : xs ≠ []) (hmem : xs ∈ X) :
    freshListOverlapCount X.flatten
        ≤ freshListOverlapCount xs
    ∧ freshListSpanCount xs
        ≤ freshListSpanCount X.flatten
    ∧ freshListGapCount xs
        ≤ freshListGapCount X.flatten :=
  ⟨freshListOverlapCount_flatten_le_of_mem hxs hmem,
    freshListSpanCount_flatten_ge_of_mem hxs hmem,
    freshListGapCount_le_flatten_of_mem hxs hmem⟩

/-- Every committee in every roster has its size
    sandwiched between the merged overlap and the merged
    span. -/
theorem freshList_size_sandwich_flatten
    {c : Nat × Nat} {xs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hxs : xs ∈ X) (hc : c ∈ xs) :
    freshListOverlapCount X.flatten ≤ c.2
      ∧ c.2 ≤ freshListSpanCount X.flatten :=
  freshList_size_sandwich
    (freshList_mem_flatten.mpr ⟨xs, hxs, hc⟩)

/-- Merged overlap plus merged gap is exactly the merged
    span: batch accounting loses and double-counts
    nothing. -/
theorem freshListOverlap_add_gap_flatten
    {X : List (List (Nat × Nat))} :
    freshListOverlapCount X.flatten
        + freshListGapCount X.flatten
      = freshListSpanCount X.flatten :=
  freshListOverlap_add_gap

/-- Each merged extremum is attained by an actual
    committee in an actual roster of the batch: earliest
    start, latest end, latest start, and earliest end are
    all realised, never phantom values. -/
theorem exists_freshList_flatten_extrema
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    (∃ xs ∈ X, ∃ c ∈ xs,
      c.1 = freshListFirstStart X.flatten)
    ∧ (∃ xs ∈ X, ∃ c ∈ xs,
      c.1 + c.2 = freshListLastEnd X.flatten)
    ∧ (∃ xs ∈ X, ∃ c ∈ xs,
      c.1 = freshListStart X.flatten)
    ∧ (∃ xs ∈ X, ∃ c ∈ xs,
      c.1 + c.2 = freshListEnd X.flatten) := by
  obtain ⟨a, ha, haeq⟩ := exists_freshListFirstStart hne
  obtain ⟨b, hb, hbeq⟩ := exists_freshListLastEnd hne
  obtain ⟨d, hd, hdeq⟩ := exists_freshListStart hne
  obtain ⟨e, he, heeq⟩ := exists_freshListEnd hne
  obtain ⟨xs₁, hxs₁, ha'⟩ := freshList_mem_flatten.mp ha
  obtain ⟨xs₂, hxs₂, hb'⟩ := freshList_mem_flatten.mp hb
  obtain ⟨xs₃, hxs₃, hd'⟩ := freshList_mem_flatten.mp hd
  obtain ⟨xs₄, hxs₄, he'⟩ := freshList_mem_flatten.mp he
  exact ⟨⟨xs₁, hxs₁, a, ha', haeq⟩,
    ⟨xs₂, hxs₂, b, hb', hbeq⟩,
    ⟨xs₃, hxs₃, d, hd', hdeq⟩,
    ⟨xs₄, hxs₄, e, he', heeq⟩⟩

/-- A merged overlap of zero is witnessed inside the
    batch: some two committees (possibly in different
    rosters) already share no seat beyond the truncation,
    in the sense that the latest start reaches the
    earliest end. -/
theorem freshListOverlapCount_flatten_eq_zero_witness
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ [])
    (h : freshListOverlapCount X.flatten = 0) :
    ∃ xs ∈ X, ∃ c ∈ xs, ∃ ys ∈ X, ∃ d ∈ ys,
      d.1 + d.2 ≤ c.1 := by
  obtain ⟨_, _, ⟨xs, hxs, c, hc, hceq⟩,
    ⟨ys, hys, d, hd, hdeq⟩⟩ :=
    exists_freshList_flatten_extrema hne
  refine ⟨xs, hxs, c, hc, ys, hys, d, hd, ?_⟩
  simp only [freshListOverlapCount] at h
  omega

/-- Honest limits, concretely: offsets 0,1,2 merge to
    overlap 3, span 7, gap 4; adding offset 10 drops
    overlap to 0 and grows span and gap to 15, so the
    sandwich is not equality in general. -/
theorem fresh_signer_list_flatten_sandwich_concrete :
    freshListOverlapCount [[(0, 5)], [(1, 5)],
        [(2, 5)]].flatten = 3
    ∧ freshListSpanCount [[(0, 5)], [(1, 5)],
        [(2, 5)]].flatten = 7
    ∧ freshListGapCount [[(0, 5)], [(1, 5)],
        [(2, 5)]].flatten = 4
    ∧ freshListOverlapCount [[(0, 5)], [(1, 5)], [(2, 5)],
        [(10, 5)]].flatten = 0
    ∧ freshListSpanCount [[(0, 5)], [(1, 5)], [(2, 5)],
        [(10, 5)]].flatten = 15
    ∧ freshListGapCount [[(0, 5)], [(1, 5)], [(2, 5)],
        [(10, 5)]].flatten = 15 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshListOverlapCount_flatten_le_of_mem
#print axioms freshListSpanCount_flatten_ge_of_mem
#print axioms freshList_flatten_sandwich_of_mem
#print axioms freshList_size_sandwich_flatten
#print axioms freshListOverlap_add_gap_flatten
#print axioms exists_freshList_flatten_extrema
#print axioms freshListOverlapCount_flatten_eq_zero_witness
#print axioms fresh_signer_list_flatten_sandwich_concrete
