import FreshSignerListFlattenAffineGate

/-! Phase 302: Fresh-signer list flatten affine
composition gate — Phase 301 proved one affine change
`freshAffine m k` (offset `o ↦ m*o + k`, size
`n ↦ m*n`) scales each of the six merged counts by
exactly `m`, shift invisible. Phase 302 proves affine
changes compose into a single affine change:
`freshAffine m₂ k₂ ∘ freshAffine m₁ k₁`
`= freshAffine (m₂*m₁) (m₂*k₁ + k₂)`
(`freshAffine_comp`), so a chain of unit/origin changes
is itself one unit/origin change, its endpoints move by
the composed parameters
(`freshListStart_map_affine_comp` and siblings), and
each of the six counts is scaled by exactly the product
`m₂*m₁`, for one roster
(`freshList_counts_map_affine_comp`) and for a whole
flattened batch (`freshList_counts_flatten_map_affine_comp`).
The identity change `freshAffine 1 0` changes nothing
(`freshAffine_one_zero`, `map_freshAffine_one_zero`), and
when both factors are positive a composed change cannot
create or destroy an overlap or separation verdict
(`freshListOverlapCount_map_affine_comp_eq_zero_iff`,
`freshListSeparationCount_map_affine_comp_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_composition_concrete`):
composition is not commutative in absolute position —
`(m=3,k=100)` after `(m=2,k=10)` lands at offset 130
while the reverse order lands at 210, although both
scale overlap by the same product 6 (overlap 18 either
way), so counts certify the total unit factor but never
the order or the absolute position; and one zero factor
anywhere in the chain collapses overlap and span to 0
even if the other factor is positive, destroying all
information. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. -/

/-- Two affine changes compose into one affine change:
    scale factors multiply, and the first shift is scaled
    by the second factor before the second shift is added. -/
theorem freshAffine_comp (m₁ k₁ m₂ k₂ : Nat)
    (c : Nat × Nat) :
    freshAffine m₂ k₂ (freshAffine m₁ k₁ c)
      = freshAffine (m₂ * m₁) (m₂ * k₁ + k₂) c := by
  unfold freshAffine
  apply Prod.ext <;> simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The identity affine change changes no committee. -/
theorem freshAffine_one_zero (c : Nat × Nat) :
    freshAffine 1 0 c = c := by
  cases c with
  | mk o n => simp [freshAffine]

/-- The identity affine change changes no roster. -/
theorem map_freshAffine_one_zero (xs : List (Nat × Nat)) :
    xs.map (freshAffine 1 0) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, freshAffine_one_zero, ih]

/-- Composing affine changes on a roster is the single
    composed affine change on that roster. -/
theorem map_map_freshAffine (m₁ k₁ m₂ k₂ : Nat)
    (xs : List (Nat × Nat)) :
    (xs.map (freshAffine m₁ k₁)).map (freshAffine m₂ k₂)
      = xs.map (freshAffine (m₂ * m₁) (m₂ * k₁ + k₂)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  exact freshAffine_comp m₁ k₁ m₂ k₂ c

private theorem map_affine_ne_nil {m k : Nat}
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    xs.map (freshAffine m k) ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a xs => simp

/-- A composed affine change moves the latest start by
    the composed parameters. -/
theorem freshListStart_map_affine_comp
    {m₁ k₁ m₂ k₂ : Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) :
    freshListStart
        ((xs.map (freshAffine m₁ k₁)).map
          (freshAffine m₂ k₂))
      = (m₂ * m₁) * freshListStart xs + (m₂ * k₁ + k₂) := by
  rw [map_map_freshAffine,
    freshListStart_map_affine hxs]

/-- A composed affine change moves the latest end by
    the composed parameters. -/
theorem freshListLastEnd_map_affine_comp
    {m₁ k₁ m₂ k₂ : Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) :
    freshListLastEnd
        ((xs.map (freshAffine m₁ k₁)).map
          (freshAffine m₂ k₂))
      = (m₂ * m₁) * freshListLastEnd xs
        + (m₂ * k₁ + k₂) := by
  rw [map_map_freshAffine,
    freshListLastEnd_map_affine hxs]

/-- A composed affine change moves the earliest end by
    the composed parameters. -/
theorem freshListEnd_map_affine_comp
    {m₁ k₁ m₂ k₂ : Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) :
    freshListEnd
        ((xs.map (freshAffine m₁ k₁)).map
          (freshAffine m₂ k₂))
      = (m₂ * m₁) * freshListEnd xs + (m₂ * k₁ + k₂) := by
  rw [map_map_freshAffine,
    freshListEnd_map_affine hxs]

/-- A composed affine change moves the earliest start by
    the composed parameters. -/
theorem freshListFirstStart_map_affine_comp
    {m₁ k₁ m₂ k₂ : Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) :
    freshListFirstStart
        ((xs.map (freshAffine m₁ k₁)).map
          (freshAffine m₂ k₂))
      = (m₂ * m₁) * freshListFirstStart xs
        + (m₂ * k₁ + k₂) := by
  rw [map_map_freshAffine,
    freshListFirstStart_map_affine hxs]

/-- Composition law for one roster: two affine changes
    scale each of the six counts by exactly the product
    of their scale factors; both shifts are invisible. -/
theorem freshList_counts_map_affine_comp
    {m₁ k₁ m₂ k₂ : Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) :
    freshListOverlapCount
          ((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂))
        = (m₂ * m₁) * freshListOverlapCount xs
    ∧ freshListSpanCount
          ((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂))
        = (m₂ * m₁) * freshListSpanCount xs
    ∧ freshListGapCount
          ((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂))
        = (m₂ * m₁) * freshListGapCount xs
    ∧ freshListLeftGapCount
          ((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂))
        = (m₂ * m₁) * freshListLeftGapCount xs
    ∧ freshListRightGapCount
          ((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂))
        = (m₂ * m₁) * freshListRightGapCount xs
    ∧ freshListSeparationCount
          ((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂))
        = (m₂ * m₁) * freshListSeparationCount xs := by
  rw [map_map_freshAffine]
  exact freshList_counts_map_affine hxs

private theorem flatten_map_map_affine_comp
    (m₁ k₁ m₂ k₂ : Nat) (X : List (List (Nat × Nat))) :
    (X.map (fun xs =>
      (xs.map (freshAffine m₁ k₁)).map
        (freshAffine m₂ k₂))).flatten
      = (X.map (fun xs =>
          xs.map (freshAffine (m₂ * m₁)
            (m₂ * k₁ + k₂)))).flatten := by
  induction X with
  | nil => rfl
  | cons xs X ih =>
    simp only [List.map_cons, List.flatten_cons,
      map_map_freshAffine]

/-- Composition law for a whole batch: two affine changes
    applied to every committee in every roster scale each
    of the six merged counts by exactly the product of
    their scale factors. -/
theorem freshList_counts_flatten_map_affine_comp
    {m₁ k₁ m₂ k₂ : Nat} {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount
          (X.map (fun xs =>
            (xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂))).flatten
        = (m₂ * m₁) * freshListOverlapCount X.flatten
    ∧ freshListSpanCount
          (X.map (fun xs =>
            (xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂))).flatten
        = (m₂ * m₁) * freshListSpanCount X.flatten
    ∧ freshListGapCount
          (X.map (fun xs =>
            (xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂))).flatten
        = (m₂ * m₁) * freshListGapCount X.flatten
    ∧ freshListLeftGapCount
          (X.map (fun xs =>
            (xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂))).flatten
        = (m₂ * m₁) * freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount
          (X.map (fun xs =>
            (xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂))).flatten
        = (m₂ * m₁) * freshListRightGapCount X.flatten
    ∧ freshListSeparationCount
          (X.map (fun xs =>
            (xs.map (freshAffine m₁ k₁)).map
              (freshAffine m₂ k₂))).flatten
        = (m₂ * m₁) * freshListSeparationCount X.flatten := by
  rw [flatten_map_map_affine_comp]
  exact freshList_counts_flatten_map_affine hne

/-- With both factors positive, a composed affine change
    cannot create or destroy an overlap verdict. -/
theorem freshListOverlapCount_map_affine_comp_eq_zero_iff
    {m₁ k₁ m₂ k₂ : Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    freshListOverlapCount
          ((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)) = 0
      ↔ freshListOverlapCount xs = 0 := by
  constructor
  · intro h
    rw [(freshList_counts_map_affine_comp hxs).1] at h
    cases Nat.mul_eq_zero.mp h with
    | inl hp =>
      exact absurd hp
        (Nat.ne_of_gt (Nat.mul_pos hm₂ hm₁))
    | inr hc => exact hc
  · intro h
    rw [(freshList_counts_map_affine_comp hxs).1, h,
      Nat.mul_zero]

/-- With both factors positive, a composed affine change
    cannot create or destroy a separation verdict. -/
theorem freshListSeparationCount_map_affine_comp_eq_zero_iff
    {m₁ k₁ m₂ k₂ : Nat} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    freshListSeparationCount
          ((xs.map (freshAffine m₁ k₁)).map
            (freshAffine m₂ k₂)) = 0
      ↔ freshListSeparationCount xs = 0 := by
  constructor
  · intro h
    rw [(freshList_counts_map_affine_comp hxs).2.2.2.2.2]
      at h
    cases Nat.mul_eq_zero.mp h with
    | inl hp =>
      exact absurd hp
        (Nat.ne_of_gt (Nat.mul_pos hm₂ hm₁))
    | inr hc => exact hc
  · intro h
    rw [(freshList_counts_map_affine_comp hxs).2.2.2.2.2,
      h, Nat.mul_zero]

/-- Honest limits, concretely: composition order changes
    absolute position (130 vs 210) but not the product
    scaling (overlap 18 either way), and one zero factor
    in the chain collapses overlap and span to 0. -/
theorem fresh_signer_list_flatten_affine_composition_concrete :
    freshListFirstStart
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          (xs.map (freshAffine 2 10)).map
            (freshAffine 3 100))).flatten = 130
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          (xs.map (freshAffine 2 10)).map
            (freshAffine 3 100))).flatten = 18
    ∧ freshListSpanCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          (xs.map (freshAffine 2 10)).map
            (freshAffine 3 100))).flatten = 42
    ∧ freshListFirstStart
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          (xs.map (freshAffine 3 100)).map
            (freshAffine 2 10))).flatten = 210
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          (xs.map (freshAffine 3 100)).map
            (freshAffine 2 10))).flatten = 18
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          (xs.map (freshAffine 0 10)).map
            (freshAffine 3 100))).flatten = 0
    ∧ freshListSpanCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          (xs.map (freshAffine 0 10)).map
            (freshAffine 3 100))).flatten = 0
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          (xs.map (freshAffine 2 10)).map
            (freshAffine 0 100))).flatten = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshAffine_comp
#print axioms freshAffine_one_zero
#print axioms map_freshAffine_one_zero
#print axioms map_map_freshAffine
#print axioms freshListStart_map_affine_comp
#print axioms freshListLastEnd_map_affine_comp
#print axioms freshListEnd_map_affine_comp
#print axioms freshListFirstStart_map_affine_comp
#print axioms freshList_counts_map_affine_comp
#print axioms freshList_counts_flatten_map_affine_comp
#print axioms freshListOverlapCount_map_affine_comp_eq_zero_iff
#print axioms freshListSeparationCount_map_affine_comp_eq_zero_iff
#print axioms fresh_signer_list_flatten_affine_composition_concrete
