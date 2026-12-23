import FreshSignerListFlattenAffineCompositionGate

/-! Phase 303: Fresh-signer list flatten affine monoid
gate — Phase 302 proved two affine changes compose into
one. Phase 303 proves the composition is a monoid action:
grouping a chain of three affine changes either way gives
the same change (`freshAffine_comp_assoc`), the identity
change `freshAffine 1 0` is a left and right identity for
composition (`freshAffine_id_comp`, `freshAffine_comp_id`),
a triple chain on a roster or a whole flattened batch
scales each of the six merged counts by exactly the
product `m₃*m₂*m₁` with all three shifts invisible
(`freshList_counts_map_affine_triple`,
`freshList_counts_flatten_map_affine_triple`), one zero
factor anywhere in the chain annihilates overlap and span
(`freshList_counts_map_affine_triple_zero`), and with all
three factors positive the chain cannot create or destroy
an overlap verdict
(`freshListOverlapCount_map_affine_triple_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_monoid_concrete` and
siblings): associativity is about grouping, not order —
Phase 302 already showed swapping order moves absolute
position; a zero factor is not injective, since distinct
committees collapse to the same image
(`freshAffine_zero_not_injective`), so a collapsed chain
can never be undone; and even a positive factor need not
be invertible over the naturals — doubling never reaches
offset 1 (`freshAffine_two_zero_ne_one`), so there is no
affine inverse change that recovers the original seats.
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

/-- Composition of affine changes is associative: grouping
    a chain of three either way gives the same change. -/
theorem freshAffine_comp_assoc (m₁ k₁ m₂ k₂ m₃ k₃ : Nat)
    (c : Nat × Nat) :
    freshAffine m₃ k₃
        (freshAffine (m₂ * m₁) (m₂ * k₁ + k₂) c)
      = freshAffine (m₃ * m₂) (m₃ * k₂ + k₃)
          (freshAffine m₁ k₁ c) := by
  rw [freshAffine_comp (m₂ * m₁) (m₂ * k₁ + k₂) m₃ k₃ c,
    freshAffine_comp m₁ k₁ (m₃ * m₂) (m₃ * k₂ + k₃) c]
  have hm : m₃ * (m₂ * m₁) = (m₃ * m₂) * m₁ :=
    (Nat.mul_assoc m₃ m₂ m₁).symm
  have hk : m₃ * (m₂ * k₁ + k₂) + k₃
      = (m₃ * m₂) * k₁ + (m₃ * k₂ + k₃) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  rw [hm, hk]

/-- The identity change composed after any change is that
    change. -/
theorem freshAffine_id_comp (m k : Nat) (c : Nat × Nat) :
    freshAffine 1 0 (freshAffine m k c)
      = freshAffine m k c := by
  rw [freshAffine_one_zero]

/-- The identity change composed before any change is that
    change. -/
theorem freshAffine_comp_id (m k : Nat) (c : Nat × Nat) :
    freshAffine m k (freshAffine 1 0 c)
      = freshAffine m k c := by
  rw [freshAffine_one_zero]

/-- A triple chain on a roster is the single affine change
    with scale `m₃*m₂*m₁` and the fully composed shift. -/
theorem map_map_map_freshAffine (m₁ k₁ m₂ k₂ m₃ k₃ : Nat)
    (xs : List (Nat × Nat)) :
    ((xs.map (freshAffine m₁ k₁)).map
        (freshAffine m₂ k₂)).map (freshAffine m₃ k₃)
      = xs.map (freshAffine ((m₃ * m₂) * m₁)
          ((m₃ * m₂) * k₁ + (m₃ * k₂ + k₃))) := by
  rw [map_map_freshAffine, map_map_freshAffine]

/-- Triple-chain law for one roster: three affine changes
    scale each of the six counts by exactly the product of
    their scale factors; all three shifts are invisible. -/
theorem freshList_counts_map_affine_triple
    {m₁ k₁ m₂ k₂ m₃ k₃ : Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) :
    freshListOverlapCount
          (((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)).map (freshAffine m₃ k₃))
        = ((m₃ * m₂) * m₁) * freshListOverlapCount xs
    ∧ freshListSpanCount
          (((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)).map (freshAffine m₃ k₃))
        = ((m₃ * m₂) * m₁) * freshListSpanCount xs
    ∧ freshListGapCount
          (((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)).map (freshAffine m₃ k₃))
        = ((m₃ * m₂) * m₁) * freshListGapCount xs
    ∧ freshListLeftGapCount
          (((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)).map (freshAffine m₃ k₃))
        = ((m₃ * m₂) * m₁) * freshListLeftGapCount xs
    ∧ freshListRightGapCount
          (((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)).map (freshAffine m₃ k₃))
        = ((m₃ * m₂) * m₁) * freshListRightGapCount xs
    ∧ freshListSeparationCount
          (((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)).map (freshAffine m₃ k₃))
        = ((m₃ * m₂) * m₁)
            * freshListSeparationCount xs := by
  rw [map_map_map_freshAffine]
  exact freshList_counts_map_affine hxs

private theorem flatten_map_map_map_affine_triple
    (m₁ k₁ m₂ k₂ m₃ k₃ : Nat)
    (X : List (List (Nat × Nat))) :
    (X.map (fun xs =>
      ((xs.map (freshAffine m₁ k₁)).map
        (freshAffine m₂ k₂)).map
          (freshAffine m₃ k₃))).flatten
      = (X.map (fun xs =>
          xs.map (freshAffine ((m₃ * m₂) * m₁)
            ((m₃ * m₂) * k₁
              + (m₃ * k₂ + k₃))))).flatten := by
  induction X with
  | nil => rfl
  | cons xs X ih =>
    simp only [List.map_cons, List.flatten_cons,
      map_map_map_freshAffine]

/-- Triple-chain law for a whole batch: three affine
    changes applied to every committee in every roster
    scale each of the six merged counts by exactly the
    product of their scale factors. -/
theorem freshList_counts_flatten_map_affine_triple
    {m₁ k₁ m₂ k₂ m₃ k₃ : Nat}
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount
          (X.map (fun xs =>
            ((xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂)).map
                (freshAffine m₃ k₃))).flatten
        = ((m₃ * m₂) * m₁)
            * freshListOverlapCount X.flatten
    ∧ freshListSpanCount
          (X.map (fun xs =>
            ((xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂)).map
                (freshAffine m₃ k₃))).flatten
        = ((m₃ * m₂) * m₁) * freshListSpanCount X.flatten
    ∧ freshListGapCount
          (X.map (fun xs =>
            ((xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂)).map
                (freshAffine m₃ k₃))).flatten
        = ((m₃ * m₂) * m₁) * freshListGapCount X.flatten
    ∧ freshListLeftGapCount
          (X.map (fun xs =>
            ((xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂)).map
                (freshAffine m₃ k₃))).flatten
        = ((m₃ * m₂) * m₁)
            * freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount
          (X.map (fun xs =>
            ((xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂)).map
                (freshAffine m₃ k₃))).flatten
        = ((m₃ * m₂) * m₁)
            * freshListRightGapCount X.flatten
    ∧ freshListSeparationCount
          (X.map (fun xs =>
            ((xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂)).map
                (freshAffine m₃ k₃))).flatten
        = ((m₃ * m₂) * m₁)
            * freshListSeparationCount X.flatten := by
  rw [flatten_map_map_map_affine_triple]
  exact freshList_counts_flatten_map_affine hne

/-- One zero factor anywhere in a triple chain annihilates
    overlap and span, wherever in the chain it sits. -/
theorem freshList_counts_map_affine_triple_zero
    {m₁ k₁ m₂ k₂ m₃ k₃ : Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) (hz : m₁ = 0 ∨ m₂ = 0 ∨ m₃ = 0) :
    freshListOverlapCount
          (((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)).map (freshAffine m₃ k₃))
        = 0
    ∧ freshListSpanCount
          (((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)).map (freshAffine m₃ k₃))
        = 0 := by
  have hp : (m₃ * m₂) * m₁ = 0 := by
    cases hz with
    | inl h => rw [h, Nat.mul_zero]
    | inr hz =>
      cases hz with
      | inl h => rw [h, Nat.mul_zero, Nat.zero_mul]
      | inr h => rw [h, Nat.zero_mul, Nat.zero_mul]
  have hc := freshList_counts_map_affine_triple
    (m₁ := m₁) (k₁ := k₁) (m₂ := m₂) (k₂ := k₂)
    (m₃ := m₃) (k₃ := k₃) hxs
  rw [hp] at hc
  exact ⟨by rw [hc.1, Nat.zero_mul],
    by rw [hc.2.1, Nat.zero_mul]⟩

/-- With all three factors positive, a triple chain cannot
    create or destroy an overlap verdict. -/
theorem freshListOverlapCount_map_affine_triple_eq_zero_iff
    {m₁ k₁ m₂ k₂ m₃ k₃ : Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm₃ : 0 < m₃) :
    freshListOverlapCount
          (((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)).map (freshAffine m₃ k₃))
        = 0
      ↔ freshListOverlapCount xs = 0 := by
  have hc := (freshList_counts_map_affine_triple
    (m₁ := m₁) (k₁ := k₁) (m₂ := m₂) (k₂ := k₂)
    (m₃ := m₃) (k₃ := k₃) hxs).1
  constructor
  · intro h
    rw [hc] at h
    cases Nat.mul_eq_zero.mp h with
    | inl hp =>
      exact absurd hp (Nat.ne_of_gt
        (Nat.mul_pos (Nat.mul_pos hm₃ hm₂) hm₁))
    | inr hc0 => exact hc0
  · intro h
    rw [hc, h, Nat.mul_zero]

/-- A zero factor is not injective: distinct committees
    collapse to the same image, so the collapse cannot be
    undone. -/
theorem freshAffine_zero_not_injective :
    freshAffine 0 7 (0, 5) = freshAffine 0 7 (100, 9)
    ∧ (0, 5) ≠ (100, 9) := by
  exact ⟨rfl, by decide⟩

/-- Even a positive factor need not be invertible over the
    naturals: doubling never reaches offset 1. -/
theorem freshAffine_two_zero_ne_one (c : Nat × Nat)
    (n : Nat) :
    freshAffine 2 0 c ≠ (1, n) := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [freshAffine] at h1
  omega

/-- Honest limits, concretely: both groupings of the chain
    (2,10) then (3,100) then (5,7) land at first start 657
    with overlap 90 (base 3 scaled by 5*3*2 = 30), and a
    zero middle factor collapses overlap and span to 0. -/
theorem fresh_signer_list_flatten_affine_monoid_concrete :
    freshListFirstStart
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          ((xs.map (freshAffine 2 10)).map
            (freshAffine 3 100)).map
              (freshAffine 5 7))).flatten = 657
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          ((xs.map (freshAffine 2 10)).map
            (freshAffine 3 100)).map
              (freshAffine 5 7))).flatten = 90
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          ((xs.map (freshAffine 2 10)).map
            (freshAffine 0 100)).map
              (freshAffine 5 7))).flatten = 0
    ∧ freshListSpanCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          ((xs.map (freshAffine 2 10)).map
            (freshAffine 0 100)).map
              (freshAffine 5 7))).flatten = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms freshAffine_comp_assoc
#print axioms freshAffine_id_comp
#print axioms freshAffine_comp_id
#print axioms map_map_map_freshAffine
#print axioms freshList_counts_map_affine_triple
#print axioms freshList_counts_flatten_map_affine_triple
#print axioms freshList_counts_map_affine_triple_zero
#print axioms freshListOverlapCount_map_affine_triple_eq_zero_iff
#print axioms freshAffine_zero_not_injective
#print axioms freshAffine_two_zero_ne_one
#print axioms fresh_signer_list_flatten_affine_monoid_concrete
