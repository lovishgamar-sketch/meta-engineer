import FreshSignerListOrderGate

/-! Phase 284: Fresh-signer list gap gate — Phases 280-283
gave the common-seat count (overlap), the containing span,
and order/duplicate invariance of both. Phase 284 names
their difference, the disagreement gap
(`freshListGapCount = span - overlap`): how much wider the
audited span is than the seats every committee shares.
Overlap plus gap is exactly the span
(`freshListOverlap_add_gap`). Adding a committee can only
shrink the overlap (Phase 281) and only grow the span
(Phase 282), so the gap never shrinks when a committee is
added (`freshListGapCount_cons_ge`) nor when the list is
enlarged to a superset (`freshListGapCount_le_of_subset`):
more committees can never make the roster look more
unanimous than it is. The gap inherits Phase 283's order
and duplicate invariance
(`freshListGapCount_eq_of_mem_iff`,
`freshListGapCount_dup`), and every committee's size is
sandwiched between overlap and span
(`freshList_size_sandwich`).

Honest limits, proved concretely
(`fresh_signer_list_gap_concrete`): offsets 0, 1, 2 of
size 5 have gap 4 (span 7, overlap 3); offsets 0 and 10
of size 5 have gap 15 with overlap 0; a zero gap does not
mean one committee — the same committee listed twice also
has gap 0 — and equal gaps do not mean equal rosters.
Exact seat arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a shared
person; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. -/

/-- Disagreement gap: seats in the span beyond those every
    committee shares. -/
def freshListGapCount (xs : List (Nat × Nat)) : Nat :=
  freshListSpanCount xs - freshListOverlapCount xs

/-- Overlap plus gap is exactly the span: no seat of the
    span is double-counted or lost. -/
theorem freshListOverlap_add_gap
    {xs : List (Nat × Nat)} :
    freshListOverlapCount xs + freshListGapCount xs
      = freshListSpanCount xs := by
  have h := freshListOverlapCount_le_span (xs := xs)
  simp only [freshListGapCount]
  omega

/-- Adding one committee to a nonempty list never shrinks
    the gap: overlap can only fall, span can only grow. -/
theorem freshListGapCount_cons_ge
    {c : Nat × Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) :
    freshListGapCount xs
      ≤ freshListGapCount (c :: xs) := by
  have h1 := freshListOverlapCount_cons_le (c := c) hxs
  have h2 := freshListSpanCount_cons_ge (c := c) (xs := xs)
  have h3 := freshListOverlapCount_le_span (xs := xs)
  have h4 := freshListOverlapCount_le_span (xs := c :: xs)
  simp only [freshListGapCount]
  omega

/-- Enlarging the committee list to a superset never
    shrinks the gap. -/
theorem freshListGapCount_le_of_subset
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hsub : ∀ c ∈ xs, c ∈ ys) :
    freshListGapCount xs ≤ freshListGapCount ys := by
  have h1 := freshListOverlapCount_le_of_subset hxs hsub
  have h2 := freshListSpanCount_le_of_subset hxs hsub
  have h3 := freshListOverlapCount_le_span (xs := xs)
  have h4 := freshListOverlapCount_le_span (xs := ys)
  simp only [freshListGapCount]
  omega

/-- The gap depends only on which committees are present,
    never on listing order or duplicate listings. -/
theorem freshListGapCount_eq_of_mem_iff
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (h : ∀ c, c ∈ xs ↔ c ∈ ys) :
    freshListGapCount xs = freshListGapCount ys := by
  simp only [freshListGapCount,
    freshListSpanCount_eq_of_mem_iff hxs h,
    freshListOverlapCount_eq_of_mem_iff hxs h]

/-- Listing the head committee twice does not change the
    gap. -/
theorem freshListGapCount_dup
    {c : Nat × Nat} {xs : List (Nat × Nat)} :
    freshListGapCount (c :: c :: xs)
      = freshListGapCount (c :: xs) := by
  simp only [freshListGapCount, freshListSpanCount_dup,
    freshListOverlapCount_dup]

/-- Every committee's size is sandwiched: at least the
    common count, at most the span. -/
theorem freshList_size_sandwich
    {c : Nat × Nat} {xs : List (Nat × Nat)} (hc : c ∈ xs) :
    freshListOverlapCount xs ≤ c.2
      ∧ c.2 ≤ freshListSpanCount xs :=
  ⟨freshListOverlapCount_le_of_mem hc,
    freshListSpanCount_ge_of_mem hc⟩

/-- A single committee has zero gap: its span and its
    common count are both its size. -/
theorem freshListGapCount_singleton
    {c : Nat × Nat} :
    freshListGapCount [c] = 0 := by
  obtain ⟨o, n⟩ := c
  simp [freshListGapCount, freshListSpanCount,
    freshListOverlapCount, freshListFirstStart,
    freshListLastEnd, freshListStart, freshListEnd,
    freshListEndFrom, freshListFirstStartFrom]

/-- Honest limits, concretely: offsets 0, 1, 2 of size 5
    have gap 4; offsets 0 and 10 of size 5 have gap 15;
    zero gap does not mean a single committee (the same
    committee twice also has gap 0); adding the offset-10
    committee to offset 0 grows the gap from 0 to 15. -/
theorem fresh_signer_list_gap_concrete :
    freshListGapCount [(0, 5), (1, 5), (2, 5)] = 4
    ∧ freshListGapCount [(0, 5), (10, 5)] = 15
    ∧ freshListGapCount [(3, 5), (3, 5)] = 0
    ∧ freshListGapCount [(0, 5)] = 0
    ∧ freshListGapCount ([] : List (Nat × Nat)) = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshListOverlap_add_gap
#print axioms freshListGapCount_cons_ge
#print axioms freshListGapCount_le_of_subset
#print axioms freshListGapCount_eq_of_mem_iff
#print axioms freshListGapCount_dup
#print axioms freshList_size_sandwich
#print axioms freshListGapCount_singleton
#print axioms fresh_signer_list_gap_concrete
