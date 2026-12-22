import OmissionBoundGate

/-! Phase 224: Judged omission gate — judging the
omitted part recovers exactly what it earned.

Phase 222 judged the omitted part only at the same
fraction as the reported part; Phase 223 did not
judge it at all and paid exact dilution. Phase 224
is the interpolation between those endpoints. If
the reported part meets at-least `p / q` and the
omitted part, judged on its own, meets at-least
`r / s`, with no accepted task shared across the
split, then the complete run meets at-least the
length-weighted average of the two fractions,
written exactly as
`(p * s * reported.length + r * q * omitted.length)
/ (q * s * complete.length)`
(`pairedFraction_complete_weighted`). The endpoints
are visible in the formula: an omitted part judged
at zero contributes nothing to the numerator and
the claim is Phase 223's dilution; an omitted part
judged at the reported fraction contributes in
proportion and no dilution is paid. Nothing between
the endpoints is lost or invented — the numerator
is exactly the two parts' earned wins, rescaled.

Strictness also interpolates. Both parts strict
(with positive denominators) give a strict weighted
claim (`pairedStrict_complete_weighted`), and one
strict part beside an at-least part already gives
a strict weighted claim
(`pairedStrict_complete_weighted_of_reported_strict`,
symmetrically
`pairedStrict_complete_weighted_of_omitted_strict`):
the strict part's slack survives rescaling, so a
judged omitted part cannot wash out strictness the
reported part earned, nor vice versa.

Honest limit, proved concretely: the weighted
average is sharp. One winning trial reported
(1/1) and one clean stall omitted and judged at
0/1 give a complete claim of exactly at-least
one-half — not strict one-half, not 100%
(`judged_omission_weighted_sharp_concrete`). So
judging the omitted part recovers precisely its
own fraction's worth and not a trial more; quoting
the reported fraction for the complete run remains
inflation whenever the omitted part earned less.
That the declared split really is every trial run,
the omitted part was judged on the same sealed
tasks, one honest spend unit, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim
is made. -/

/-- Judged omission, at-least: a reported at-least
    `p / q` and an omitted at-least `r / s`, sharing
    no accepted task, pool to the exact
    length-weighted average over the complete run.
    Phase 223's dilution and Phase 222's
    same-fraction pooling are its two endpoints. -/
theorem pairedFraction_complete_weighted
    {p q r s k : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete)
    (hrep : pairedFractionVerdict p q k tuning
      heldout reported)
    (homit : pairedFractionVerdict r s k tuning
      heldout omitted)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks) :
    pairedFractionVerdict
      (p * s * reported.length
        + r * q * omitted.length)
      (q * s * complete.length) k tuning heldout
      complete := by
  obtain ⟨wr, hsubr, hlenr, hwinr⟩ := hrep.2.2.2.2
  obtain ⟨wo, hsubo, hleno, hwino⟩ := homit.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    hrep.1 hrep.2.1 hrep.2.2.1 homit.2.2.1
    hrep.2.2.2.1 homit.2.2.2.1 hcross
  have hinner : p * s * reported.length
        + r * q * omitted.length
      ≤ q * s * (wr.length + wo.length) := by
    calc p * s * reported.length
          + r * q * omitted.length
        = s * (p * reported.length)
          + q * (r * omitted.length) := by ac_rfl
      _ ≤ s * (q * wr.length)
          + q * (s * wo.length) :=
        Nat.add_le_add
          (Nat.mul_le_mul_left s hlenr)
          (Nat.mul_le_mul_left q hleno)
      _ = q * s * (wr.length + wo.length) := by
          rw [Nat.mul_add]; ac_rfl
  rw [h]
  refine ⟨hne, hdisj, hnd, hclean, wr ++ wo,
    hsubr.append hsubo, ?_, ?_⟩
  · calc (p * s * reported.length
          + r * q * omitted.length)
        * (reported ++ omitted).length
        = (reported ++ omitted).length
          * (p * s * reported.length
            + r * q * omitted.length) := by ac_rfl
      _ ≤ (reported ++ omitted).length
          * (q * s * (wr.length + wo.length)) :=
        Nat.mul_le_mul_left _ hinner
      _ = (q * s * (reported ++ omitted).length)
          * (wr ++ wo).length := by
          simp only [List.length_append]; ac_rfl
  · intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl hm => exact hwinr tr hm
    | inr hm => exact hwino tr hm

/-- Judged omission, strict: both parts strict,
    with positive denominators, give a strict
    length-weighted average over the complete run.
    Positivity is what lets each part's slack
    survive rescaling by the other denominator. -/
theorem pairedStrict_complete_weighted
    {p q r s k : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (hq : 0 < q) (hs : 0 < s)
    (h : CompleteReport reported omitted complete)
    (hrep : pairedStrictFractionVerdict p q k tuning
      heldout reported)
    (homit : pairedStrictFractionVerdict r s k tuning
      heldout omitted)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks) :
    pairedStrictFractionVerdict
      (p * s * reported.length
        + r * q * omitted.length)
      (q * s * complete.length) k tuning heldout
      complete := by
  obtain ⟨wr, hsubr, hlenr, hwinr⟩ := hrep.2.2.2.2
  obtain ⟨wo, hsubo, hleno, hwino⟩ := homit.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    hrep.1 hrep.2.1 hrep.2.2.1 homit.2.2.1
    hrep.2.2.2.1 homit.2.2.2.1 hcross
  have hpos : 0 < (reported ++ omitted).length := by
    rw [List.length_append]
    have : 0 < reported.length := by
      cases reported with
      | nil => exact absurd rfl hrep.1
      | cons _ _ => simp
    omega
  have hinner : p * s * reported.length
        + r * q * omitted.length
      < q * s * (wr.length + wo.length) := by
    calc p * s * reported.length
          + r * q * omitted.length
        = s * (p * reported.length)
          + q * (r * omitted.length) := by ac_rfl
      _ < s * (q * wr.length)
          + q * (s * wo.length) :=
        Nat.add_lt_add
          ((Nat.mul_lt_mul_left hs).mpr hlenr)
          ((Nat.mul_lt_mul_left hq).mpr hleno)
      _ = q * s * (wr.length + wo.length) := by
          rw [Nat.mul_add]; ac_rfl
  rw [h]
  refine ⟨hne, hdisj, hnd, hclean, wr ++ wo,
    hsubr.append hsubo, ?_, ?_⟩
  · calc (p * s * reported.length
          + r * q * omitted.length)
        * (reported ++ omitted).length
        = (reported ++ omitted).length
          * (p * s * reported.length
            + r * q * omitted.length) := by ac_rfl
      _ < (reported ++ omitted).length
          * (q * s * (wr.length + wo.length)) :=
        (Nat.mul_lt_mul_left hpos).mpr hinner
      _ = (q * s * (reported ++ omitted).length)
          * (wr ++ wo).length := by
          simp only [List.length_append]; ac_rfl
  · intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl hm => exact hwinr tr hm
    | inr hm => exact hwino tr hm

/-- Mixed strictness, reported side: a strict
    reported part beside an at-least omitted part
    already gives a strict weighted claim, provided
    the omitted denominator is positive so the
    reported slack survives rescaling. Judging the
    omitted part cannot wash out earned strictness. -/
theorem pairedStrict_complete_weighted_of_reported_strict
    {p q r s k : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (hs : 0 < s)
    (h : CompleteReport reported omitted complete)
    (hrep : pairedStrictFractionVerdict p q k tuning
      heldout reported)
    (homit : pairedFractionVerdict r s k tuning
      heldout omitted)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks) :
    pairedStrictFractionVerdict
      (p * s * reported.length
        + r * q * omitted.length)
      (q * s * complete.length) k tuning heldout
      complete := by
  obtain ⟨wr, hsubr, hlenr, hwinr⟩ := hrep.2.2.2.2
  obtain ⟨wo, hsubo, hleno, hwino⟩ := homit.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    hrep.1 hrep.2.1 hrep.2.2.1 homit.2.2.1
    hrep.2.2.2.1 homit.2.2.2.1 hcross
  have hpos : 0 < (reported ++ omitted).length := by
    rw [List.length_append]
    have : 0 < reported.length := by
      cases reported with
      | nil => exact absurd rfl hrep.1
      | cons _ _ => simp
    omega
  have hinner : p * s * reported.length
        + r * q * omitted.length
      < q * s * (wr.length + wo.length) := by
    calc p * s * reported.length
          + r * q * omitted.length
        = s * (p * reported.length)
          + q * (r * omitted.length) := by ac_rfl
      _ < s * (q * wr.length)
          + q * (s * wo.length) :=
        Nat.add_lt_add_of_lt_of_le
          ((Nat.mul_lt_mul_left hs).mpr hlenr)
          (Nat.mul_le_mul_left q hleno)
      _ = q * s * (wr.length + wo.length) := by
          rw [Nat.mul_add]; ac_rfl
  rw [h]
  refine ⟨hne, hdisj, hnd, hclean, wr ++ wo,
    hsubr.append hsubo, ?_, ?_⟩
  · calc (p * s * reported.length
          + r * q * omitted.length)
        * (reported ++ omitted).length
        = (reported ++ omitted).length
          * (p * s * reported.length
            + r * q * omitted.length) := by ac_rfl
      _ < (reported ++ omitted).length
          * (q * s * (wr.length + wo.length)) :=
        (Nat.mul_lt_mul_left hpos).mpr hinner
      _ = (q * s * (reported ++ omitted).length)
          * (wr ++ wo).length := by
          simp only [List.length_append]; ac_rfl
  · intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl hm => exact hwinr tr hm
    | inr hm => exact hwino tr hm

/-- Mixed strictness, omitted side: an at-least
    reported part beside a strict omitted part
    gives a strict weighted claim, provided the
    reported denominator is positive. Strictness
    earned in the omitted part counts too — one
    more reason to judge it rather than hide it. -/
theorem pairedStrict_complete_weighted_of_omitted_strict
    {p q r s k : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (hq : 0 < q)
    (h : CompleteReport reported omitted complete)
    (hrep : pairedFractionVerdict p q k tuning
      heldout reported)
    (homit : pairedStrictFractionVerdict r s k tuning
      heldout omitted)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks) :
    pairedStrictFractionVerdict
      (p * s * reported.length
        + r * q * omitted.length)
      (q * s * complete.length) k tuning heldout
      complete := by
  obtain ⟨wr, hsubr, hlenr, hwinr⟩ := hrep.2.2.2.2
  obtain ⟨wo, hsubo, hleno, hwino⟩ := homit.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    hrep.1 hrep.2.1 hrep.2.2.1 homit.2.2.1
    hrep.2.2.2.1 homit.2.2.2.1 hcross
  have hpos : 0 < (reported ++ omitted).length := by
    rw [List.length_append]
    have : 0 < reported.length := by
      cases reported with
      | nil => exact absurd rfl hrep.1
      | cons _ _ => simp
    omega
  have hinner : p * s * reported.length
        + r * q * omitted.length
      < q * s * (wr.length + wo.length) := by
    calc p * s * reported.length
          + r * q * omitted.length
        = s * (p * reported.length)
          + q * (r * omitted.length) := by ac_rfl
      _ < s * (q * wr.length)
          + q * (s * wo.length) :=
        Nat.add_lt_add_of_le_of_lt
          (Nat.mul_le_mul_left s hlenr)
          ((Nat.mul_lt_mul_left hq).mpr hleno)
      _ = q * s * (wr.length + wo.length) := by
          rw [Nat.mul_add]; ac_rfl
  rw [h]
  refine ⟨hne, hdisj, hnd, hclean, wr ++ wo,
    hsubr.append hsubo, ?_, ?_⟩
  · calc (p * s * reported.length
          + r * q * omitted.length)
        * (reported ++ omitted).length
        = (reported ++ omitted).length
          * (p * s * reported.length
            + r * q * omitted.length) := by ac_rfl
      _ < (reported ++ omitted).length
          * (q * s * (wr.length + wo.length)) :=
        (Nat.mul_lt_mul_left hpos).mpr hinner
      _ = (q * s * (reported ++ omitted).length)
          * (wr ++ wo).length := by
          simp only [List.length_append]; ac_rfl
  · intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl hm => exact hwinr tr hm
    | inr hm => exact hwino tr hm

/-- Honest limit, concretely: the weighted average
    is sharp. A winning trial reported at 1/1 and
    a clean stall omitted and judged at 0/1 give a
    complete claim of exactly at-least one-half —
    the weighted formula's value — but not strict
    one-half and not 100%. Judging the omitted part
    recovers its own fraction's worth, no more. -/
theorem judged_omission_weighted_sharp_concrete :
    ∃ reported omitted : List Trial,
      pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] reported
      ∧ pairedFractionVerdict 0 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] omitted
      ∧ pairedFractionVerdict 1 2 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (reported ++ omitted)
      ∧ ¬ pairedStrictFractionVerdict 1 2 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (reported ++ omitted)
      ∧ ¬ pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (reported ++ omitted) := by
  have hrep : pairedFractionVerdict 1 1 8 [100]
      [1, 2, 3, 4, 5, 6, 7, 8]
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩] :=
    paired_imp_pairedFraction (Nat.le_refl 1)
      paired_not_pairedStrict11_concrete.1
  have homit : pairedFractionVerdict 0 1 8 [100]
      [1, 2, 3, 4, 5, 6, 7, 8]
      [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
          ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩] := by
    rw [pairedFraction_zero_numerator_iff]
    refine ⟨by simp, ?_, by simp, ?_⟩
    · intro t ht
      simp at ht
      subst ht
      simp
    · intro tr hm
      simp at hm
      subst hm
      exact ⟨rfl, Nat.le_refl 10⟩
  refine ⟨_, _, hrep, homit, ?_, ?_, ?_⟩
  · have h := pairedFraction_complete_weighted
      (complete :=
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]
        ++ [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
              ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩])
      rfl hrep homit (by simp)
    simpa using h
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    have hle := hsub.length_le
    simp at hle hlen
    have hwins : wins
        = [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩,
           ⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
              ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩] :=
      hsub.eq_of_length_le (by simp; omega)
    have hstall := hwin
      ⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
        ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩
      (by rw [hwins]; simp)
    exact strictlyBeats_irrefl _ hstall.2
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    have hle := hsub.length_le
    simp at hle hlen
    have hwins : wins
        = [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩,
           ⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
              ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩] :=
      hsub.eq_of_length_le (by simp; omega)
    have hstall := hwin
      ⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
        ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩
      (by rw [hwins]; simp)
    exact strictlyBeats_irrefl _ hstall.2

#print axioms pairedFraction_complete_weighted
#print axioms pairedStrict_complete_weighted
#print axioms pairedStrict_complete_weighted_of_reported_strict
#print axioms pairedStrict_complete_weighted_of_omitted_strict
#print axioms judged_omission_weighted_sharp_concrete
