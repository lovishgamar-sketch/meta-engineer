import FreshSignerTripleUnionGate

/-! Phase 278: Fresh-signer Helly gate — Phase 277 counted
the seats all three committees share, but a quorum claim
usually checks committees pairwise: proposer with reviewer,
proposer with auditor, reviewer with auditor. For arbitrary
sets pairwise sharing does not give a seat common to all
three; for seat intervals it does (the Helly property in
one dimension), and Phase 278 proves it exactly, in
quantitative form: the triple overlap equals the smallest
pairwise overlap (`freshTripleOverlapCount_eq_min_pairwise`),
so all three pairs sharing at least `t` seats is the same
statement as all three committees sharing at least `t`
seats (`freshTripleOverlapCount_ge_iff_pairwise`), and in
particular pairwise sharing holds iff a single seat sits in
all three committees (`freshBlockFrom_common_iff_pairwise`).
No pairwise audit can pass while the three-way quorum is
empty, and no three-way quorum can hide from a pairwise
audit. The Phase 277 distinct count also collapses to
sizes minus pairwise overlaps plus the smallest pairwise
overlap (`freshTripleUnionCount_eq_min_pairwise`).

Honest limits, proved concretely
(`fresh_signer_helly_concrete`): size-4 committees at
offsets 0, 2, 3 have pairwise overlaps 2, 1, 3 and exactly
1 seat common to all three — the smallest pairwise number,
not the largest; a chain of size-4 committees at offsets
0, 3, 6 has neighbour overlaps 1 and 1 but end overlap 0
and no common seat, so checking only neighbouring pairs is
not enough. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness, timestamp/identity
authenticity, minimum choice, coverage truth, sealed
tasks, honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic, not a
frontier LLM, no such trial has run, and no lower-cost,
margin, or superiority claim is made. -/

/-- Quantitative Helly: the seats common to all three
    committees are exactly the smallest pairwise overlap.
    The pair formed by the latest start and the earliest
    end already realises the triple count, and every other
    pair overlaps at least as much. -/
theorem freshTripleOverlapCount_eq_min_pairwise
    (o₁ n₁ o₂ n₂ o₃ n₃ : Nat) :
    freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃
      = min (min (freshOverlapCount o₁ n₁ o₂ n₂)
          (freshOverlapCount o₁ n₁ o₃ n₃))
        (freshOverlapCount o₂ n₂ o₃ n₃) := by
  simp only [freshTripleOverlapCount, freshOverlapCount]
  omega

/-- Threshold form: all three committees share at least
    `t` seats iff every pair shares at least `t` seats.
    A pairwise audit at threshold `t` and a three-way
    quorum at threshold `t` are the same check. -/
theorem freshTripleOverlapCount_ge_iff_pairwise
    {o₁ n₁ o₂ n₂ o₃ n₃ t : Nat} :
    t ≤ freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃
    ↔ t ≤ freshOverlapCount o₁ n₁ o₂ n₂
      ∧ t ≤ freshOverlapCount o₁ n₁ o₃ n₃
      ∧ t ≤ freshOverlapCount o₂ n₂ o₃ n₃ := by
  rw [freshTripleOverlapCount_eq_min_pairwise]
  omega

/-- Helly, qualitative form: the triple overlap is
    positive iff every pairwise overlap is positive. -/
theorem freshTripleOverlapCount_pos_iff_pairwise
    {o₁ n₁ o₂ n₂ o₃ n₃ : Nat} :
    0 < freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃
    ↔ 0 < freshOverlapCount o₁ n₁ o₂ n₂
      ∧ 0 < freshOverlapCount o₁ n₁ o₃ n₃
      ∧ 0 < freshOverlapCount o₂ n₂ o₃ n₃ := by
  have h := freshTripleOverlapCount_ge_iff_pairwise
    (o₁ := o₁) (n₁ := n₁) (o₂ := o₂) (n₂ := n₂)
    (o₃ := o₃) (n₃ := n₃) (t := 1)
  omega

/-- A single seat sits in all three committees iff every
    pair of committees shares a seat. Pairwise sharing
    cannot masquerade as a three-way quorum that is not
    there, and a real common seat shows up in every pair. -/
theorem freshBlockFrom_common_iff_pairwise
    {base o₁ n₁ o₂ n₂ o₃ n₃ : Nat} :
    (∃ x, x ∈ freshBlockFrom (base + o₁) n₁
      ∧ x ∈ freshBlockFrom (base + o₂) n₂
      ∧ x ∈ freshBlockFrom (base + o₃) n₃)
    ↔ 0 < freshOverlapCount o₁ n₁ o₂ n₂
      ∧ 0 < freshOverlapCount o₁ n₁ o₃ n₃
      ∧ 0 < freshOverlapCount o₂ n₂ o₃ n₃ := by
  constructor
  · rintro ⟨x, hx₁, hx₂, hx₃⟩
    rw [mem_freshBlockFrom] at hx₁ hx₂ hx₃
    simp only [freshOverlapCount]
    omega
  · intro h
    rw [← freshTripleOverlapCount_pos_iff_pairwise] at h
    refine ⟨base + max (max o₁ o₂) o₃, ?_, ?_, ?_⟩ <;>
      rw [mem_freshBlockFrom] <;>
      simp only [freshTripleOverlapCount] at h <;>
      omega

/-- The Phase 277 distinct count, restated through the
    pairwise numbers alone: sizes summed, pairwise
    overlaps subtracted, smallest pairwise overlap added
    back once. -/
theorem freshTripleUnionCount_eq_min_pairwise
    (o₁ n₁ o₂ n₂ o₃ n₃ : Nat) :
    freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃
      = n₁ + n₂ + n₃
        - freshOverlapCount o₁ n₁ o₂ n₂
        - freshOverlapCount o₁ n₁ o₃ n₃
        - freshOverlapCount o₂ n₂ o₃ n₃
        + min (min (freshOverlapCount o₁ n₁ o₂ n₂)
            (freshOverlapCount o₁ n₁ o₃ n₃))
          (freshOverlapCount o₂ n₂ o₃ n₃) := by
  rw [← freshTripleOverlapCount_eq_min_pairwise]
  rfl

/-- Honest limits, concretely: size-4 committees at
    offsets 0, 2, 3 overlap pairwise by 2, 1, 3 with
    exactly 1 seat in all three; the chain at offsets
    0, 3, 6 overlaps its neighbours by 1 each but its ends
    by 0, with no common seat — neighbouring-pair checks
    alone do not make a three-way quorum. -/
theorem fresh_signer_helly_concrete :
    freshOverlapCount 0 4 2 4 = 2
    ∧ freshOverlapCount 0 4 3 4 = 1
    ∧ freshOverlapCount 2 4 3 4 = 3
    ∧ freshTripleOverlapCount 0 4 2 4 3 4 = 1
    ∧ freshTripleUnionCount 0 4 2 4 3 4 = 7
    ∧ freshOverlapCount 0 4 3 4 = 1
    ∧ freshOverlapCount 3 4 6 4 = 1
    ∧ freshOverlapCount 0 4 6 4 = 0
    ∧ freshTripleOverlapCount 0 4 3 4 6 4 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshTripleOverlapCount_eq_min_pairwise
#print axioms freshTripleOverlapCount_ge_iff_pairwise
#print axioms freshTripleOverlapCount_pos_iff_pairwise
#print axioms freshBlockFrom_common_iff_pairwise
#print axioms freshTripleUnionCount_eq_min_pairwise
#print axioms fresh_signer_helly_concrete
