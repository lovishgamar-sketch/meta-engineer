import FreshSignerUnionGate

/-! Phase 277: Fresh-signer triple-union gate — Phase 276
counted distinct seats for two committees. A three-committee
quorum claim (e.g. proposer, reviewer, auditor committees)
needs the same count for three, and naive pairwise
subtraction double-subtracts the seats all three share.
Phase 277 defines the triple overlap (`freshTripleOverlapCount`,
seats in all three committees) and the triple distinct count
(`freshTripleUnionCount`: sizes summed, pairwise overlaps
subtracted, triple overlap added back exactly once) and proves
inclusion-exclusion exact, the count trapped between the
largest committee and the sum, equality with the sum iff every
pair is disjoint, the third committee's exact marginal seats
over the Phase 276 two-committee union, and permutation
symmetry.

Honest limits, proved concretely
(`fresh_signer_triple_union_concrete`): committees of size 3
at offsets 0, 2, 4 hold 7 distinct seats, not 9; nested
committees of sizes 5, 3, 1 at offsets 0, 1, 2 hold 5
distinct seats, not 9 — the inner committees add nothing.
Exact seat arithmetic only: ids are deterministic from the
certificate, so distinct ids are separation of seats, not
people; signer authenticity/independence, signature binding,
anchor independence/authenticity/completeness, timestamp/
identity authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic, not a
frontier LLM, no such trial has run, and no lower-cost,
margin, or superiority claim is made. -/

/-- Seats shared by all three committees: the common
    interval of the three seat ranges, truncated to 0. -/
def freshTripleOverlapCount (o₁ n₁ o₂ n₂ o₃ n₃ : Nat) : Nat :=
  min (min (o₁ + n₁) (o₂ + n₂)) (o₃ + n₃)
    - max (max o₁ o₂) o₃

/-- Exact distinct seats across three committees:
    inclusion-exclusion, triple-shared seats added back
    once after the three pairwise subtractions. -/
def freshTripleUnionCount (o₁ n₁ o₂ n₂ o₃ n₃ : Nat) : Nat :=
  n₁ + n₂ + n₃
    - freshOverlapCount o₁ n₁ o₂ n₂
    - freshOverlapCount o₁ n₁ o₃ n₃
    - freshOverlapCount o₂ n₂ o₃ n₃
    + freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃

/-- Inclusion-exclusion, exactly: distinct seats plus the
    three pairwise overlaps equals the sum of sizes plus
    the triple overlap. No seat invented, none lost, and
    the triple-shared seats are not subtracted thrice. -/
theorem freshTripleUnionCount_add_pairwise
    (o₁ n₁ o₂ n₂ o₃ n₃ : Nat) :
    freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃
        + freshOverlapCount o₁ n₁ o₂ n₂
        + freshOverlapCount o₁ n₁ o₃ n₃
        + freshOverlapCount o₂ n₂ o₃ n₃
      = n₁ + n₂ + n₃
        + freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃ := by
  simp only [freshTripleUnionCount, freshTripleOverlapCount,
    freshOverlapCount]
  omega

/-- The triple overlap never exceeds any pairwise overlap:
    seats in all three are seats in each pair. -/
theorem freshTripleOverlapCount_le_pairwise
    (o₁ n₁ o₂ n₂ o₃ n₃ : Nat) :
    freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃
        ≤ freshOverlapCount o₁ n₁ o₂ n₂
    ∧ freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃
        ≤ freshOverlapCount o₁ n₁ o₃ n₃
    ∧ freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃
        ≤ freshOverlapCount o₂ n₂ o₃ n₃ := by
  simp only [freshTripleOverlapCount, freshOverlapCount]
  omega

/-- The distinct count is trapped: at least the largest
    committee, at most the sum of sizes. -/
theorem freshTripleUnionCount_bounds
    (o₁ n₁ o₂ n₂ o₃ n₃ : Nat) :
    max (max n₁ n₂) n₃
        ≤ freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃
    ∧ freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃
        ≤ n₁ + n₂ + n₃ := by
  simp only [freshTripleUnionCount, freshTripleOverlapCount,
    freshOverlapCount]
  omega

/-- No seat merged iff no pair shares a seat: the distinct
    count reaches the sum exactly when all three pairwise
    Phase 274 disjointness conditions hold. -/
theorem freshTripleUnionCount_eq_sum_iff
    {o₁ n₁ o₂ n₂ o₃ n₃ : Nat} :
    freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃ = n₁ + n₂ + n₃
    ↔ (n₁ = 0 ∨ n₂ = 0 ∨ o₁ + n₁ ≤ o₂ ∨ o₂ + n₂ ≤ o₁)
      ∧ (n₁ = 0 ∨ n₃ = 0 ∨ o₁ + n₁ ≤ o₃ ∨ o₃ + n₃ ≤ o₁)
      ∧ (n₂ = 0 ∨ n₃ = 0 ∨ o₂ + n₂ ≤ o₃ ∨ o₃ + n₃ ≤ o₂) := by
  have h1 := freshTripleUnionCount_add_pairwise o₁ n₁ o₂ n₂ o₃ n₃
  have h2 := freshTripleOverlapCount_le_pairwise o₁ n₁ o₂ n₂ o₃ n₃
  rw [← freshOverlapCount_eq_zero_iff,
    ← freshOverlapCount_eq_zero_iff,
    ← freshOverlapCount_eq_zero_iff]
  omega

/-- The third committee's exact marginal contribution over
    the Phase 276 two-committee union: its size minus what
    it shares with each of the first two, plus back what
    all three share (subtracted twice, owned once). The
    marginal is also trapped between 0 and `n₃`, so a third
    committee can neither remove seats nor add more than
    its own size. -/
theorem freshTripleUnionCount_marginal
    (o₁ n₁ o₂ n₂ o₃ n₃ : Nat) :
    freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃
      = freshUnionCount o₁ n₁ o₂ n₂
        + (n₃ + freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃
            - freshOverlapCount o₁ n₁ o₃ n₃
            - freshOverlapCount o₂ n₂ o₃ n₃)
    ∧ freshUnionCount o₁ n₁ o₂ n₂
        ≤ freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃
    ∧ freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃
        ≤ freshUnionCount o₁ n₁ o₂ n₂ + n₃ := by
  have key : freshOverlapCount o₁ n₁ o₃ n₃
        + freshOverlapCount o₂ n₂ o₃ n₃
      ≤ n₃ + freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃ := by
    simp only [freshTripleOverlapCount, freshOverlapCount]
    omega
  have h1 := freshTripleUnionCount_add_pairwise o₁ n₁ o₂ n₂ o₃ n₃
  have h2 := freshUnionCount_add_overlap o₁ n₁ o₂ n₂
  have h3 := (freshOverlapCount_le o₁ n₁ o₃ n₃).2
  have h4 := (freshOverlapCount_le o₂ n₂ o₃ n₃).2
  have h5 := (freshTripleOverlapCount_le_pairwise
    o₁ n₁ o₂ n₂ o₃ n₃).2.1
  omega

/-- Permuting the committees changes neither the triple
    overlap nor the distinct count. -/
theorem freshTripleUnionCount_perm
    (o₁ n₁ o₂ n₂ o₃ n₃ : Nat) :
    freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃
        = freshTripleUnionCount o₂ n₂ o₃ n₃ o₁ n₁
    ∧ freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃
        = freshTripleUnionCount o₃ n₃ o₂ n₂ o₁ n₁
    ∧ freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃
        = freshTripleOverlapCount o₃ n₃ o₁ n₁ o₂ n₂ := by
  have ht : ∀ a b c d e f : Nat,
      freshTripleOverlapCount a b c d e f
        = freshTripleOverlapCount c d e f a b := by
    intro a b c d e f
    simp only [freshTripleOverlapCount]
    omega
  have ht' := ht o₁ n₁ o₂ n₂ o₃ n₃
  have ht'' := ht o₂ n₂ o₃ n₃ o₁ n₁
  have ht''' := ht o₃ n₃ o₁ n₁ o₂ n₂
  have hswap : ∀ a b c d e f : Nat,
      freshTripleOverlapCount a b c d e f
        = freshTripleOverlapCount c d a b e f := by
    intro a b c d e f
    simp only [freshTripleOverlapCount]
    omega
  have hswap' := hswap o₃ n₃ o₂ n₂ o₁ n₁
  have ha1 := freshTripleUnionCount_add_pairwise o₁ n₁ o₂ n₂ o₃ n₃
  have ha2 := freshTripleUnionCount_add_pairwise o₂ n₂ o₃ n₃ o₁ n₁
  have ha3 := freshTripleUnionCount_add_pairwise o₃ n₃ o₂ n₂ o₁ n₁
  have hs1 := freshOverlapCount_symm o₁ n₁ o₂ n₂
  have hs2 := freshOverlapCount_symm o₁ n₁ o₃ n₃
  have hs3 := freshOverlapCount_symm o₂ n₂ o₃ n₃
  omega

/-- Honest limits, concretely: size-3 committees at offsets
    0, 2, 4 hold 7 distinct seats with pairwise overlaps
    1, 0, 1 and no triple seat; nested committees of sizes
    5, 3, 1 at offsets 0, 1, 2 hold 5 distinct seats with
    triple overlap 1 — exact seat arithmetic anyone can
    recompute, not separation of people. -/
theorem fresh_signer_triple_union_concrete :
    freshTripleUnionCount 0 3 2 3 4 3 = 7
    ∧ freshOverlapCount 0 3 2 3 = 1
    ∧ freshOverlapCount 0 3 4 3 = 0
    ∧ freshOverlapCount 2 3 4 3 = 1
    ∧ freshTripleOverlapCount 0 3 2 3 4 3 = 0
    ∧ freshTripleUnionCount 0 5 1 3 2 1 = 5
    ∧ freshTripleOverlapCount 0 5 1 3 2 1 = 1
    ∧ freshUnionCount 0 5 1 3 = 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshTripleUnionCount_add_pairwise
#print axioms freshTripleOverlapCount_le_pairwise
#print axioms freshTripleUnionCount_bounds
#print axioms freshTripleUnionCount_eq_sum_iff
#print axioms freshTripleUnionCount_marginal
#print axioms freshTripleUnionCount_perm
#print axioms fresh_signer_triple_union_concrete
