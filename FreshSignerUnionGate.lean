import FreshSignerIntersectionGate

/-! Phase 276: Fresh-signer union gate — Phase 275 gave
the exact shared-seat count, but a quorum claim needs the
opposite number: how many *distinct* seats two committees
hold between them. Phase 276 defines that count
(`freshUnionCount`, sizes summed minus the Phase 275
overlap, so no shared seat is counted twice) and proves
it exact from both sides: union + overlap = sum of sizes,
the union is trapped between the larger committee and the
sum, it equals the sum iff the Phase 274 disjointness
condition holds, it equals the larger committee iff one
committee is empty or contained in the other, and with
the gap between separated committees,
span = union + gap always — so distinct seats plus the
empty seats between them fill the whole span, no seat
invented and none lost.

Honest limits, proved concretely
(`fresh_signer_union_concrete`): on the empty certificate
at minimum 3 the size-3 committees at offsets 0 and 2 are
`[14, 15, 16]` and `[16, 17, 18]`, holding 5 distinct
seats, not 6; separated size-2 committees at offsets 0
and 5 hold 4 distinct seats across a span of 7 with a
gap of 3. Exact seat arithmetic only: ids are computed
deterministically from the certificate itself, so anyone
can compute every committee — distinct ids are separation
of seats, not separation of people, and this gate does
not prove the ids belong to independent, authentic
signers, that a signer really attested to its anchor, or
that the universe is complete. Signer authenticity and
independence, signature binding, anchor independence,
authenticity and completeness, timestamp authenticity,
identity authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against one,
and no lower-cost, margin, or superiority claim is
made. -/

/-- Exact number of distinct seats held by committees at
    offsets `o₁`, `o₂` of sizes `n₁`, `n₂`: sizes summed
    minus the Phase 275 shared-seat count. -/
def freshUnionCount (o₁ n₁ o₂ n₂ : Nat) : Nat :=
  n₁ + n₂ - freshOverlapCount o₁ n₁ o₂ n₂

/-- Empty seats between the committees: the distance from
    the earlier committee's end to the later committee's
    start, truncated to 0 when they touch or overlap. -/
def freshGapCount (o₁ n₁ o₂ n₂ : Nat) : Nat :=
  max o₁ o₂ - min (o₁ + n₁) (o₂ + n₂)

/-- Inclusion-exclusion, exactly: distinct seats plus
    shared seats is the sum of sizes. Counting distinct
    seats neither invents nor loses a seat. -/
theorem freshUnionCount_add_overlap
    (o₁ n₁ o₂ n₂ : Nat) :
    freshUnionCount o₁ n₁ o₂ n₂
        + freshOverlapCount o₁ n₁ o₂ n₂
      = n₁ + n₂ := by
  have h := freshOverlapCount_le o₁ n₁ o₂ n₂
  simp only [freshUnionCount]
  omega

/-- The distinct count is trapped: at least the larger
    committee (its seats are all distinct), at most the
    sum of sizes (sharing can only merge seats). -/
theorem freshUnionCount_bounds (o₁ n₁ o₂ n₂ : Nat) :
    max n₁ n₂ ≤ freshUnionCount o₁ n₁ o₂ n₂
    ∧ freshUnionCount o₁ n₁ o₂ n₂ ≤ n₁ + n₂ := by
  have h := freshOverlapCount_le o₁ n₁ o₂ n₂
  simp only [freshUnionCount]
  omega

/-- No seat is merged iff no seat is shared: the distinct
    count reaches the sum of sizes exactly under the
    Phase 274 disjointness condition. -/
theorem freshUnionCount_eq_sum_iff
    {o₁ n₁ o₂ n₂ : Nat} :
    freshUnionCount o₁ n₁ o₂ n₂ = n₁ + n₂
    ↔ n₁ = 0 ∨ n₂ = 0 ∨ o₁ + n₁ ≤ o₂ ∨ o₂ + n₂ ≤ o₁ := by
  have h := freshOverlapCount_le o₁ n₁ o₂ n₂
  rw [← freshOverlapCount_eq_zero_iff]
  simp only [freshUnionCount]
  omega

/-- Every seat merged into the larger committee iff one
    committee adds nothing: it is empty or contained in
    the other. A second committee cannot hide inside the
    first while claiming extra distinct seats. -/
theorem freshUnionCount_eq_max_iff
    {o₁ n₁ o₂ n₂ : Nat} :
    freshUnionCount o₁ n₁ o₂ n₂ = max n₁ n₂
    ↔ (n₁ = 0 ∨ (o₂ ≤ o₁ ∧ o₁ + n₁ ≤ o₂ + n₂))
      ∨ (n₂ = 0 ∨ (o₁ ≤ o₂ ∧ o₂ + n₂ ≤ o₁ + n₁)) := by
  simp only [freshUnionCount, freshOverlapCount]
  omega

/-- Distinct seats plus the empty gap fill the span,
    always: overlapping, touching, contained, separated,
    or empty, no seat in the span is unaccounted for. -/
theorem fresh_span_eq_union_add_gap
    (o₁ n₁ o₂ n₂ : Nat) :
    max (o₁ + n₁) (o₂ + n₂) - min o₁ o₂
      = freshUnionCount o₁ n₁ o₂ n₂
        + freshGapCount o₁ n₁ o₂ n₂ := by
  simp only [freshUnionCount, freshGapCount,
    freshOverlapCount]
  omega

/-- The gap is zero exactly when the committees touch or
    overlap (or one is empty inside the other's span):
    then distinct seats are the whole span. -/
theorem freshGapCount_eq_zero_iff
    {o₁ n₁ o₂ n₂ : Nat} :
    freshGapCount o₁ n₁ o₂ n₂ = 0
    ↔ o₁ ≤ o₂ + n₂ ∧ o₂ ≤ o₁ + n₁ := by
  simp only [freshGapCount]
  omega

/-- Union and gap are symmetric: swapping the committees
    changes neither the distinct seats nor the gap. -/
theorem freshUnionCount_symm (o₁ n₁ o₂ n₂ : Nat) :
    freshUnionCount o₁ n₁ o₂ n₂
      = freshUnionCount o₂ n₂ o₁ n₁
    ∧ freshGapCount o₁ n₁ o₂ n₂
      = freshGapCount o₂ n₂ o₁ n₁ := by
  constructor
  · simp only [freshUnionCount, freshOverlapCount_symm]
    omega
  · simp only [freshGapCount, Nat.max_comm, Nat.min_comm]

/-- Honest limits, concretely: on the empty certificate
    at minimum 3 the overlapping size-3 committees hold
    5 distinct seats with no gap, and separated size-2
    committees at offsets 0 and 5 hold 4 distinct seats
    across span 7 with gap 3 — exact seat arithmetic
    anyone can recompute from the certificate, not
    separation of people. -/
theorem fresh_signer_union_concrete :
    freshSignerCommitteeAt 3 0 1 2 3 4 [] [] [] [] [] []
        0 3 = [14, 15, 16]
    ∧ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] [] [] []
        [] 2 3 = [16, 17, 18]
    ∧ freshUnionCount 0 3 2 3 = 5
    ∧ freshGapCount 0 3 2 3 = 0
    ∧ freshUnionCount 0 2 5 2 = 4
    ∧ freshGapCount 0 2 5 2 = 3
    ∧ max (0 + 2) (5 + 2) - min 0 5
        = freshUnionCount 0 2 5 2
          + freshGapCount 0 2 5 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshUnionCount_add_overlap
#print axioms freshUnionCount_bounds
#print axioms freshUnionCount_eq_sum_iff
#print axioms freshUnionCount_eq_max_iff
#print axioms fresh_span_eq_union_add_gap
#print axioms freshGapCount_eq_zero_iff
#print axioms freshUnionCount_symm
#print axioms fresh_signer_union_concrete
