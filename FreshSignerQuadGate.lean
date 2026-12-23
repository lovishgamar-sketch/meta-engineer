import FreshSignerHellyGate

/-! Phase 279: Fresh-signer quad gate — Phase 278 proved
the Helly property for three committees. A four-committee
quorum claim (proposer, reviewer, auditor, witness) usually
also checks committees pairwise — six pairs. Phase 279
generalises: every pair sharing at least `t` seats is the
same statement as all four sharing at least `t`
(`freshQuadOverlapCount_ge_iff_pairwise`), the seats common
to all four equal the smallest of the six pairwise overlaps
(`freshQuadOverlapCount_eq_min_pairwise`), and a single seat
sits in all four iff every pair shares a seat
(`freshBlockFrom_common4_iff_pairwise`). It also counts
distinct seats across four committees by inclusion-exclusion
(`freshQuadUnionCount`): sizes summed, six pairwise overlaps
subtracted, four triple overlaps added back, quadruple
overlap subtracted once — proved exact
(`freshQuadUnionCount_add_pairwise`), trapped between the
largest committee and the sum, reaching the sum iff every
pair is disjoint. The union proof goes through the fourth
committee's marginal seats: the parts of the first three
committees inside the fourth are themselves three intervals
whose pairwise overlaps are the triple overlaps with the
fourth and whose triple overlap is the quadruple overlap,
so Phase 277 counts them exactly and they fit inside the
fourth committee.

Honest limits, proved concretely
(`fresh_signer_quad_concrete`): size-4 committees at offsets
0, 1, 2, 3 hold 7 distinct seats with exactly 1 seat in all
four; a chain at offsets 0, 3, 6, 9 overlaps neighbours by
1 each but has no seat common to all four, so
neighbouring-pair checks alone are not enough. Exact seat
arithmetic only: ids are deterministic from the certificate,
so a common id is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness, timestamp/identity
authenticity, minimum choice, coverage truth, sealed tasks,
honest spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain benchmark TCB.
The v1 proposer is still synthetic, not a frontier LLM, no
such trial has run, and no lower-cost, margin, or
superiority claim is made. -/

/-- Seats shared by all four committees: the common
    interval of the four seat ranges, truncated to 0. -/
def freshQuadOverlapCount
    (o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ : Nat) : Nat :=
  min (min (min (o₁ + n₁) (o₂ + n₂)) (o₃ + n₃)) (o₄ + n₄)
    - max (max (max o₁ o₂) o₃) o₄

/-- Exact distinct seats across four committees:
    inclusion-exclusion — triple overlaps added back
    before the pairwise overlaps and the quadruple
    overlap are subtracted, so truncated subtraction
    never bites (four identical committees would
    otherwise miscount). -/
def freshQuadUnionCount
    (o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ : Nat) : Nat :=
  n₁ + n₂ + n₃ + n₄
    + freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃
    + freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄
    + freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄
    + freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄
    - freshOverlapCount o₁ n₁ o₂ n₂
    - freshOverlapCount o₁ n₁ o₃ n₃
    - freshOverlapCount o₁ n₁ o₄ n₄
    - freshOverlapCount o₂ n₂ o₃ n₃
    - freshOverlapCount o₂ n₂ o₄ n₄
    - freshOverlapCount o₃ n₃ o₄ n₄
    - freshQuadOverlapCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄

/-- Threshold form for one pair: sharing at least `t`
    seats, for positive `t`, means the later start plus
    `t` still fits before the earlier end. -/
theorem freshOverlapCount_ge_iff
    {o₁ n₁ o₂ n₂ t : Nat} :
    t ≤ freshOverlapCount o₁ n₁ o₂ n₂
    ↔ t = 0 ∨ max o₁ o₂ + t ≤ min (o₁ + n₁) (o₂ + n₂) := by
  simp only [freshOverlapCount]
  omega

/-- Threshold Helly for four: all four committees share
    at least `t` seats iff every one of the six pairs
    shares at least `t` seats. A pairwise audit at
    threshold `t` and a four-way quorum at threshold `t`
    are the same check. -/
theorem freshQuadOverlapCount_ge_iff_pairwise
    {o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ t : Nat} :
    t ≤ freshQuadOverlapCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
    ↔ t ≤ freshOverlapCount o₁ n₁ o₂ n₂
      ∧ t ≤ freshOverlapCount o₁ n₁ o₃ n₃
      ∧ t ≤ freshOverlapCount o₁ n₁ o₄ n₄
      ∧ t ≤ freshOverlapCount o₂ n₂ o₃ n₃
      ∧ t ≤ freshOverlapCount o₂ n₂ o₄ n₄
      ∧ t ≤ freshOverlapCount o₃ n₃ o₄ n₄ := by
  have hquad : t ≤ freshQuadOverlapCount
        o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
      ↔ t = 0 ∨ max (max (max o₁ o₂) o₃) o₄ + t
          ≤ min (min (min (o₁ + n₁) (o₂ + n₂))
              (o₃ + n₃)) (o₄ + n₄) := by
    simp only [freshQuadOverlapCount]
    omega
  rw [hquad]
  constructor
  · intro h
    rcases h with rfl | h
    · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [freshOverlapCount_ge_iff] <;>
        exact Or.inr (by omega)
  · intro h
    by_cases ht : t = 0
    · exact Or.inl ht
    · right
      have key : ∀ a b c d : Nat,
          max a b + t ≤ min c d →
          a + t ≤ c ∧ a + t ≤ d ∧ b + t ≤ c ∧ b + t ≤ d := by
        intro a b c d hab
        omega
      have h₁₂ := key o₁ o₂ _ _
        ((freshOverlapCount_ge_iff.mp h.1).resolve_left ht)
      have h₁₃ := key o₁ o₃ _ _
        ((freshOverlapCount_ge_iff.mp h.2.1).resolve_left ht)
      have h₁₄ := key o₁ o₄ _ _
        ((freshOverlapCount_ge_iff.mp h.2.2.1).resolve_left ht)
      have h₂₃ := key o₂ o₃ _ _
        ((freshOverlapCount_ge_iff.mp h.2.2.2.1).resolve_left ht)
      have h₂₄ := key o₂ o₄ _ _
        ((freshOverlapCount_ge_iff.mp h.2.2.2.2.1).resolve_left ht)
      have h₃₄ := key o₃ o₄ _ _
        ((freshOverlapCount_ge_iff.mp h.2.2.2.2.2).resolve_left ht)
      omega

/-- Quantitative Helly for four: the seats common to all
    four committees are exactly the smallest of the six
    pairwise overlaps. -/
theorem freshQuadOverlapCount_eq_min_pairwise
    (o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ : Nat) :
    freshQuadOverlapCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
      = min (min (min (min (min
          (freshOverlapCount o₁ n₁ o₂ n₂)
          (freshOverlapCount o₁ n₁ o₃ n₃))
          (freshOverlapCount o₁ n₁ o₄ n₄))
          (freshOverlapCount o₂ n₂ o₃ n₃))
          (freshOverlapCount o₂ n₂ o₄ n₄))
          (freshOverlapCount o₃ n₃ o₄ n₄) := by
  apply Nat.le_antisymm
  · refine Nat.le_min.mpr ⟨Nat.le_min.mpr
      ⟨Nat.le_min.mpr ⟨Nat.le_min.mpr
      ⟨Nat.le_min.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      simp only [freshQuadOverlapCount, freshOverlapCount] <;>
      omega
  · rw [freshQuadOverlapCount_ge_iff_pairwise]
    exact ⟨by omega, by omega, by omega,
      by omega, by omega, by omega⟩

/-- A single seat sits in all four committees iff every
    pair of committees shares a seat. -/
theorem freshBlockFrom_common4_iff_pairwise
    {base o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ : Nat} :
    (∃ x, x ∈ freshBlockFrom (base + o₁) n₁
      ∧ x ∈ freshBlockFrom (base + o₂) n₂
      ∧ x ∈ freshBlockFrom (base + o₃) n₃
      ∧ x ∈ freshBlockFrom (base + o₄) n₄)
    ↔ 0 < freshOverlapCount o₁ n₁ o₂ n₂
      ∧ 0 < freshOverlapCount o₁ n₁ o₃ n₃
      ∧ 0 < freshOverlapCount o₁ n₁ o₄ n₄
      ∧ 0 < freshOverlapCount o₂ n₂ o₃ n₃
      ∧ 0 < freshOverlapCount o₂ n₂ o₄ n₄
      ∧ 0 < freshOverlapCount o₃ n₃ o₄ n₄ := by
  constructor
  · rintro ⟨x, hx₁, hx₂, hx₃, hx₄⟩
    rw [mem_freshBlockFrom] at hx₁ hx₂ hx₃ hx₄
    simp only [freshOverlapCount]
    omega
  · intro h
    have hq : 1 ≤ freshQuadOverlapCount
        o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ := by
      rw [freshQuadOverlapCount_ge_iff_pairwise]
      omega
    refine ⟨base + max (max (max o₁ o₂) o₃) o₄,
      ?_, ?_, ?_, ?_⟩ <;>
      rw [mem_freshBlockFrom] <;>
      simp only [freshQuadOverlapCount] at hq <;>
      omega

/-- Three intervals inside one committee, each empty or
    fitting inside it, hold at most that committee's
    seats between them. -/
private theorem freshTripleUnionCount_le_of_inside
    {o n s₁ a₁ s₂ a₂ s₃ a₃ : Nat}
    (h₁ : o ≤ s₁) (h₂ : o ≤ s₂) (h₃ : o ≤ s₃)
    (g₁ : a₁ = 0 ∨ s₁ + a₁ ≤ o + n)
    (g₂ : a₂ = 0 ∨ s₂ + a₂ ≤ o + n)
    (g₃ : a₃ = 0 ∨ s₃ + a₃ ≤ o + n) :
    freshTripleUnionCount s₁ a₁ s₂ a₂ s₃ a₃ ≤ n := by
  simp only [freshTripleUnionCount, freshOverlapCount,
    freshTripleOverlapCount]
  omega

/-- The overlap of the parts of two committees inside a
    third is exactly the three committees' triple overlap. -/
private theorem freshOverlapCount_inside_pair
    (a na b nb c nc : Nat) :
    freshOverlapCount (max a c) (freshOverlapCount a na c nc)
        (max b c) (freshOverlapCount b nb c nc)
      = freshTripleOverlapCount a na b nb c nc := by
  simp only [freshOverlapCount, freshTripleOverlapCount]
  omega

/-- The fourth committee's marginal accounting: the parts
    of the first three committees inside the fourth form
    three intervals whose distinct count, added to the
    four-committee distinct count, equals the first three
    committees' distinct count plus the fourth's size; and
    those parts fit inside the fourth committee. -/
private theorem freshQuadUnionCount_marginal_aux
    (o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ : Nat) :
    freshQuadUnionCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
        + freshTripleUnionCount
            (max o₁ o₄) (freshOverlapCount o₁ n₁ o₄ n₄)
            (max o₂ o₄) (freshOverlapCount o₂ n₂ o₄ n₄)
            (max o₃ o₄) (freshOverlapCount o₃ n₃ o₄ n₄)
      = freshTripleUnionCount o₁ n₁ o₂ n₂ o₃ n₃ + n₄
    ∧ freshTripleUnionCount
            (max o₁ o₄) (freshOverlapCount o₁ n₁ o₄ n₄)
            (max o₂ o₄) (freshOverlapCount o₂ n₂ o₄ n₄)
            (max o₃ o₄) (freshOverlapCount o₃ n₃ o₄ n₄)
        ≤ n₄
    ∧ freshTripleUnionCount
            (max o₁ o₄) (freshOverlapCount o₁ n₁ o₄ n₄)
            (max o₂ o₄) (freshOverlapCount o₂ n₂ o₄ n₄)
            (max o₃ o₄) (freshOverlapCount o₃ n₃ o₄ n₄)
          + freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄
          + freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄
          + freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄
        = freshOverlapCount o₁ n₁ o₄ n₄
          + freshOverlapCount o₂ n₂ o₄ n₄
          + freshOverlapCount o₃ n₃ o₄ n₄
          + freshQuadOverlapCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ := by
  have hpair₁₂ : freshOverlapCount
        (max o₁ o₄) (freshOverlapCount o₁ n₁ o₄ n₄)
        (max o₂ o₄) (freshOverlapCount o₂ n₂ o₄ n₄)
      = freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄ :=
    freshOverlapCount_inside_pair o₁ n₁ o₂ n₂ o₄ n₄
  have hpair₁₃ : freshOverlapCount
        (max o₁ o₄) (freshOverlapCount o₁ n₁ o₄ n₄)
        (max o₃ o₄) (freshOverlapCount o₃ n₃ o₄ n₄)
      = freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄ :=
    freshOverlapCount_inside_pair o₁ n₁ o₃ n₃ o₄ n₄
  have hpair₂₃ : freshOverlapCount
        (max o₂ o₄) (freshOverlapCount o₂ n₂ o₄ n₄)
        (max o₃ o₄) (freshOverlapCount o₃ n₃ o₄ n₄)
      = freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄ :=
    freshOverlapCount_inside_pair o₂ n₂ o₃ n₃ o₄ n₄
  have htriple : freshTripleOverlapCount
        (max o₁ o₄) (freshOverlapCount o₁ n₁ o₄ n₄)
        (max o₂ o₄) (freshOverlapCount o₂ n₂ o₄ n₄)
        (max o₃ o₄) (freshOverlapCount o₃ n₃ o₄ n₄)
      = freshQuadOverlapCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ := by
    rw [freshTripleOverlapCount_eq_min_pairwise,
      hpair₁₂, hpair₁₃, hpair₂₃,
      freshQuadOverlapCount_eq_min_pairwise]
    have e₁₂₄ := freshTripleOverlapCount_eq_min_pairwise
      o₁ n₁ o₂ n₂ o₄ n₄
    have e₁₃₄ := freshTripleOverlapCount_eq_min_pairwise
      o₁ n₁ o₃ n₃ o₄ n₄
    have e₂₃₄ := freshTripleOverlapCount_eq_min_pairwise
      o₂ n₂ o₃ n₃ o₄ n₄
    apply Nat.le_antisymm
    · refine Nat.le_min.mpr ⟨Nat.le_min.mpr
        ⟨Nat.le_min.mpr ⟨Nat.le_min.mpr
        ⟨Nat.le_min.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact Nat.le_trans (by omega : min (min
            (freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄)
            (freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄))
            (freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄)
          ≤ freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄)
          (by rw [e₁₂₄]; omega)
      · exact Nat.le_trans (by omega : min (min
            (freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄)
            (freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄))
            (freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄)
          ≤ freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄)
          (by rw [e₁₃₄]; omega)
      · exact Nat.le_trans (by omega : min (min
            (freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄)
            (freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄))
            (freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄)
          ≤ freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄)
          (by rw [e₁₂₄]; omega)
      · exact Nat.le_trans (by omega : min (min
            (freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄)
            (freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄))
            (freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄)
          ≤ freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄)
          (by rw [e₂₃₄]; omega)
      · exact Nat.le_trans (by omega : min (min
            (freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄)
            (freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄))
            (freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄)
          ≤ freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄)
          (by rw [e₁₂₄]; omega)
      · exact Nat.le_trans (by omega : min (min
            (freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄)
            (freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄))
            (freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄)
          ≤ freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄)
          (by rw [e₂₃₄]; omega)
    · refine Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [e₁₂₄]; omega
      · rw [e₁₃₄]; omega
      · rw [e₂₃₄]; omega
  have hA := freshTripleUnionCount_add_pairwise
    (max o₁ o₄) (freshOverlapCount o₁ n₁ o₄ n₄)
    (max o₂ o₄) (freshOverlapCount o₂ n₂ o₄ n₄)
    (max o₃ o₄) (freshOverlapCount o₃ n₃ o₄ n₄)
  rw [hpair₁₂, hpair₁₃, hpair₂₃, htriple] at hA
  have hbound : freshTripleUnionCount
        (max o₁ o₄) (freshOverlapCount o₁ n₁ o₄ n₄)
        (max o₂ o₄) (freshOverlapCount o₂ n₂ o₄ n₄)
        (max o₃ o₄) (freshOverlapCount o₃ n₃ o₄ n₄)
      ≤ n₄ := by
    apply freshTripleUnionCount_le_of_inside (o := o₄) <;>
      first | omega | (simp only [freshOverlapCount]; omega)
  have h₁₂₃ := freshTripleUnionCount_add_pairwise
    o₁ n₁ o₂ n₂ o₃ n₃
  refine ⟨?_, hbound, hA⟩
  simp only [freshQuadUnionCount]
  omega

/-- Inclusion-exclusion, exactly: distinct seats plus the
    six pairwise overlaps plus the quadruple overlap
    equals the sum of sizes plus the four triple overlaps.
    No seat invented, none lost. -/
theorem freshQuadUnionCount_add_pairwise
    (o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ : Nat) :
    freshQuadUnionCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
        + freshOverlapCount o₁ n₁ o₂ n₂
        + freshOverlapCount o₁ n₁ o₃ n₃
        + freshOverlapCount o₁ n₁ o₄ n₄
        + freshOverlapCount o₂ n₂ o₃ n₃
        + freshOverlapCount o₂ n₂ o₄ n₄
        + freshOverlapCount o₃ n₃ o₄ n₄
        + freshQuadOverlapCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
      = n₁ + n₂ + n₃ + n₄
        + freshTripleOverlapCount o₁ n₁ o₂ n₂ o₃ n₃
        + freshTripleOverlapCount o₁ n₁ o₂ n₂ o₄ n₄
        + freshTripleOverlapCount o₁ n₁ o₃ n₃ o₄ n₄
        + freshTripleOverlapCount o₂ n₂ o₃ n₃ o₄ n₄ := by
  have haux := freshQuadUnionCount_marginal_aux
    o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
  have h₁₂₃ := freshTripleUnionCount_add_pairwise
    o₁ n₁ o₂ n₂ o₃ n₃
  omega

/-- Rotating the committees changes neither the quadruple
    overlap nor the distinct count. -/
theorem freshQuadUnionCount_rotate
    (o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ : Nat) :
    freshQuadUnionCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
      = freshQuadUnionCount o₂ n₂ o₃ n₃ o₄ n₄ o₁ n₁
    ∧ freshQuadOverlapCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
      = freshQuadOverlapCount o₂ n₂ o₃ n₃ o₄ n₄ o₁ n₁ := by
  have hp₁ := freshOverlapCount_symm o₂ n₂ o₁ n₁
  have hp₂ := freshOverlapCount_symm o₃ n₃ o₁ n₁
  have hp₃ := freshOverlapCount_symm o₄ n₄ o₁ n₁
  have ht₁ := (freshTripleUnionCount_perm
    o₂ n₂ o₃ n₃ o₁ n₁).2.2
  have ht₂ := (freshTripleUnionCount_perm
    o₂ n₂ o₄ n₄ o₁ n₁).2.2
  have ht₃ := (freshTripleUnionCount_perm
    o₃ n₃ o₄ n₄ o₁ n₁).2.2
  have hq : freshQuadOverlapCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
      = freshQuadOverlapCount o₂ n₂ o₃ n₃ o₄ n₄ o₁ n₁ := by
    rw [freshQuadOverlapCount_eq_min_pairwise,
      freshQuadOverlapCount_eq_min_pairwise]
    omega
  refine ⟨?_, hq⟩
  have hadd := freshQuadUnionCount_add_pairwise
    o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
  have hadd' := freshQuadUnionCount_add_pairwise
    o₂ n₂ o₃ n₃ o₄ n₄ o₁ n₁
  omega

/-- The distinct count is trapped: at least the largest
    committee, at most the sum of sizes. -/
theorem freshQuadUnionCount_bounds
    (o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ : Nat) :
    max (max (max n₁ n₂) n₃) n₄
        ≤ freshQuadUnionCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
    ∧ freshQuadUnionCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
        ≤ n₁ + n₂ + n₃ + n₄ := by
  have hadd := freshQuadUnionCount_add_pairwise
    o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
  have ht₁₂₃ := freshTripleOverlapCount_le_pairwise
    o₁ n₁ o₂ n₂ o₃ n₃
  have ht₁₂₄ := freshTripleOverlapCount_le_pairwise
    o₁ n₁ o₂ n₂ o₄ n₄
  have ht₁₃₄ := freshTripleOverlapCount_le_pairwise
    o₁ n₁ o₃ n₃ o₄ n₄
  have ht₂₃₄ := freshTripleOverlapCount_le_pairwise
    o₂ n₂ o₃ n₃ o₄ n₄
  have haux := freshQuadUnionCount_marginal_aux
    o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
  have haux' := freshQuadUnionCount_marginal_aux
    o₂ n₂ o₃ n₃ o₄ n₄ o₁ n₁
  have hrot := (freshQuadUnionCount_rotate
    o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄).1
  have hb₁₂₃ := (freshTripleUnionCount_bounds
    o₁ n₁ o₂ n₂ o₃ n₃).1
  have hb₂₃₄ := (freshTripleUnionCount_bounds
    o₂ n₂ o₃ n₃ o₄ n₄).1
  omega

/-- No seat merged iff no pair shares a seat: the distinct
    count reaches the sum exactly when all six pairwise
    disjointness conditions hold. -/
theorem freshQuadUnionCount_eq_sum_iff
    {o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄ : Nat} :
    freshQuadUnionCount o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
        = n₁ + n₂ + n₃ + n₄
    ↔ (n₁ = 0 ∨ n₂ = 0 ∨ o₁ + n₁ ≤ o₂ ∨ o₂ + n₂ ≤ o₁)
      ∧ (n₁ = 0 ∨ n₃ = 0 ∨ o₁ + n₁ ≤ o₃ ∨ o₃ + n₃ ≤ o₁)
      ∧ (n₁ = 0 ∨ n₄ = 0 ∨ o₁ + n₁ ≤ o₄ ∨ o₄ + n₄ ≤ o₁)
      ∧ (n₂ = 0 ∨ n₃ = 0 ∨ o₂ + n₂ ≤ o₃ ∨ o₃ + n₃ ≤ o₂)
      ∧ (n₂ = 0 ∨ n₄ = 0 ∨ o₂ + n₂ ≤ o₄ ∨ o₄ + n₄ ≤ o₂)
      ∧ (n₃ = 0 ∨ n₄ = 0 ∨ o₃ + n₃ ≤ o₄ ∨ o₄ + n₄ ≤ o₃) := by
  have hadd := freshQuadUnionCount_add_pairwise
    o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
  have ht₁₂₃ := freshTripleOverlapCount_le_pairwise
    o₁ n₁ o₂ n₂ o₃ n₃
  have ht₁₂₄ := freshTripleOverlapCount_le_pairwise
    o₁ n₁ o₂ n₂ o₄ n₄
  have ht₁₃₄ := freshTripleOverlapCount_le_pairwise
    o₁ n₁ o₃ n₃ o₄ n₄
  have ht₂₃₄ := freshTripleOverlapCount_le_pairwise
    o₂ n₂ o₃ n₃ o₄ n₄
  have hq := freshQuadOverlapCount_eq_min_pairwise
    o₁ n₁ o₂ n₂ o₃ n₃ o₄ n₄
  rw [← freshOverlapCount_eq_zero_iff,
    ← freshOverlapCount_eq_zero_iff,
    ← freshOverlapCount_eq_zero_iff,
    ← freshOverlapCount_eq_zero_iff,
    ← freshOverlapCount_eq_zero_iff,
    ← freshOverlapCount_eq_zero_iff]
  omega

/-- Honest limits, concretely: size-4 committees at
    offsets 0, 1, 2, 3 hold 7 distinct seats with exactly
    1 seat in all four; the chain at offsets 0, 3, 6, 9
    overlaps neighbours by 1 each but its ends by 0, with
    no seat common to all four; four identical size-2
    committees hold 2 distinct seats, not 6 — the
    add-before-subtract order in the definition is what
    keeps truncated subtraction honest there. -/
theorem fresh_signer_quad_concrete :
    freshQuadUnionCount 0 4 1 4 2 4 3 4 = 7
    ∧ freshQuadOverlapCount 0 4 1 4 2 4 3 4 = 1
    ∧ freshOverlapCount 0 4 3 4 = 1
    ∧ freshQuadUnionCount 0 4 3 4 6 4 9 4 = 13
    ∧ freshOverlapCount 0 4 3 4 = 1
    ∧ freshOverlapCount 3 4 6 4 = 1
    ∧ freshOverlapCount 6 4 9 4 = 1
    ∧ freshOverlapCount 0 4 9 4 = 0
    ∧ freshQuadOverlapCount 0 4 3 4 6 4 9 4 = 0
    ∧ freshQuadUnionCount 0 2 0 2 0 2 0 2 = 2
    ∧ freshQuadOverlapCount 0 2 0 2 0 2 0 2 = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

#print axioms freshOverlapCount_ge_iff
#print axioms freshQuadOverlapCount_ge_iff_pairwise
#print axioms freshQuadOverlapCount_eq_min_pairwise
#print axioms freshBlockFrom_common4_iff_pairwise
#print axioms freshQuadUnionCount_add_pairwise
#print axioms freshQuadUnionCount_rotate
#print axioms freshQuadUnionCount_bounds
#print axioms freshQuadUnionCount_eq_sum_iff
#print axioms fresh_signer_quad_concrete
