import JudgedOmissionGate

/-! Phase 225: Staged omission gate — dropping
trials in stages cannot beat dropping them at once.

Phase 224 judged one omitted part beside the
reported part. Real cherry-picking is staged: a
first cut drops the worst batch, a second cut
reports a subset of what remains, and each stage
quotes its own fraction. Phase 225 proves the
three-part bookkeeping directly. A reported part
meeting at-least `p / q`, a first omitted part
meeting at-least `r / s` and a second omitted part
meeting at-least `t / u`, pairwise sharing no
accepted task, pool to the exact length-weighted
average of all three fractions over the complete
run, written as
`(p * s * u * a.length + r * q * u * b.length
  + t * q * s * c.length)
/ (q * s * u * (a ++ b ++ c).length)`
(`pairedFraction_staged_weighted`). The formula is
symmetric in the three parts up to the order they
are listed, so no staging order — which cut is
called "first" — changes the complete claim: the
complete run only ever earns the sum of what its
parts earned, rescaled. Setting either omitted
fraction to zero recovers Phase 223-style dilution
for that stage; judging a stage at the reported
fraction pays no dilution for it.

Strictness survives staging the same way. All
three parts strict, with positive denominators,
give a strict three-part claim
(`pairedStrict_staged_weighted`), and one strict
reported part beside two at-least omitted parts
already does
(`pairedStrict_staged_weighted_of_reported_strict`):
later cuts cannot wash out strictness the reported
part earned.

Honest limit, proved concretely: the three-part
average is sharp. One winning trial reported at
1/1, one clean stall dropped at the first stage
and judged at 0/1, and a second clean stall
dropped at the second stage and judged at 0/1
give a complete claim of exactly at-least
one-third — not strict one-third, and not
at-least one-half
(`staged_omission_weighted_sharp_concrete`). Two
stages of omission dilute exactly as much as the
trials dropped in them earned, no less. That the
three parts really are every trial run, each part
was judged on the same sealed tasks, one honest
spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost,
margin, or superiority claim is made. -/

/-- Hygiene for a three-part split, assembled from
    the two-part `pool_hygiene`: the two omitted
    parts pool first, then the reported part pools
    with them. Pairwise cross-disjointness of
    accepted tasks is exactly what is needed. -/
theorem staged_hygiene
    {tuning heldout : List Nat}
    {a b c : List Trial}
    (ha_ne : a ≠ [])
    (hdisj : disjointTasks tuning heldout)
    (ha_nd : (a.flatMap Trial.acceptedTasks).Nodup)
    (hb_nd : (b.flatMap Trial.acceptedTasks).Nodup)
    (hc_nd : (c.flatMap Trial.acceptedTasks).Nodup)
    (ha_clean : ∀ tr ∈ a, runClean tr.system)
    (hb_clean : ∀ tr ∈ b, runClean tr.system)
    (hc_clean : ∀ tr ∈ c, runClean tr.system)
    (hab : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ b.flatMap Trial.acceptedTasks)
    (hac : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ c.flatMap Trial.acceptedTasks)
    (hbc : ∀ x ∈ b.flatMap Trial.acceptedTasks,
      x ∉ c.flatMap Trial.acceptedTasks) :
    a ++ b ++ c ≠ []
    ∧ disjointTasks tuning heldout
    ∧ ((a ++ b ++ c).flatMap
        Trial.acceptedTasks).Nodup
    ∧ ∀ tr ∈ a ++ b ++ c, runClean tr.system := by
  have hab_nd :
      ((a ++ b).flatMap Trial.acceptedTasks).Nodup := by
    rw [List.flatMap_append]
    exact nodup_append_of_disjoint ha_nd hb_nd hab
  have hab_clean :
      ∀ tr ∈ a ++ b, runClean tr.system := by
    intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl hm => exact ha_clean tr hm
    | inr hm => exact hb_clean tr hm
  have hab_ne : a ++ b ≠ [] := by
    intro h
    apply ha_ne
    cases a with
    | nil => rfl
    | cons x xs => simp at h
  refine pool_hygiene hab_ne hdisj hab_nd hc_nd
    hab_clean hc_clean ?_
  intro x hx hmem
  rw [List.flatMap_append] at hx
  rw [List.mem_append] at hx
  cases hx with
  | inl hx => exact hac x hx hmem
  | inr hx => exact hbc x hx hmem

/-- Staged omission, at-least: reported `p / q`,
    first omitted `r / s`, second omitted `t / u`,
    pairwise sharing no accepted task, pool to
    the exact length-weighted average of the three
    fractions over the complete run. Staging the
    cuts changes nothing the complete run earned. -/
theorem pairedFraction_staged_weighted
    {p q r s t u k : Nat}
    {tuning heldout : List Nat}
    {a b c : List Trial}
    (ha : pairedFractionVerdict p q k tuning
      heldout a)
    (hb : pairedFractionVerdict r s k tuning
      heldout b)
    (hc : pairedFractionVerdict t u k tuning
      heldout c)
    (hab : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ b.flatMap Trial.acceptedTasks)
    (hac : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ c.flatMap Trial.acceptedTasks)
    (hbc : ∀ x ∈ b.flatMap Trial.acceptedTasks,
      x ∉ c.flatMap Trial.acceptedTasks) :
    pairedFractionVerdict
      (p * s * u * a.length
        + r * q * u * b.length
        + t * q * s * c.length)
      (q * s * u * (a ++ b ++ c).length) k tuning
      heldout (a ++ b ++ c) := by
  obtain ⟨wa, hsuba, hlena, hwina⟩ := ha.2.2.2.2
  obtain ⟨wb, hsubb, hlenb, hwinb⟩ := hb.2.2.2.2
  obtain ⟨wc, hsubc, hlenc, hwinc⟩ := hc.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := staged_hygiene
    ha.1 ha.2.1 ha.2.2.1 hb.2.2.1 hc.2.2.1
    ha.2.2.2.1 hb.2.2.2.1 hc.2.2.2.1 hab hac hbc
  have hinner : p * s * u * a.length
        + r * q * u * b.length
        + t * q * s * c.length
      ≤ q * s * u
        * (wa.length + wb.length + wc.length) := by
    calc p * s * u * a.length
          + r * q * u * b.length
          + t * q * s * c.length
        = (s * u) * (p * a.length)
          + (q * u) * (r * b.length)
          + (q * s) * (t * c.length) := by ac_rfl
      _ ≤ (s * u) * (q * wa.length)
          + (q * u) * (s * wb.length)
          + (q * s) * (u * wc.length) :=
        Nat.add_le_add
          (Nat.add_le_add
            (Nat.mul_le_mul_left _ hlena)
            (Nat.mul_le_mul_left _ hlenb))
          (Nat.mul_le_mul_left _ hlenc)
      _ = q * s * u
          * (wa.length + wb.length
            + wc.length) := by
          rw [Nat.mul_add, Nat.mul_add]; ac_rfl
  refine ⟨hne, hdisj, hnd, hclean,
    wa ++ wb ++ wc,
    (hsuba.append hsubb).append hsubc, ?_, ?_⟩
  · calc (p * s * u * a.length
          + r * q * u * b.length
          + t * q * s * c.length)
        * (a ++ b ++ c).length
        = (a ++ b ++ c).length
          * (p * s * u * a.length
            + r * q * u * b.length
            + t * q * s * c.length) := by ac_rfl
      _ ≤ (a ++ b ++ c).length
          * (q * s * u
            * (wa.length + wb.length
              + wc.length)) :=
        Nat.mul_le_mul_left _ hinner
      _ = (q * s * u * (a ++ b ++ c).length)
          * (wa ++ wb ++ wc).length := by
          simp only [List.length_append]; ac_rfl
  · intro tr hm
    rw [List.mem_append, List.mem_append] at hm
    cases hm with
    | inl hm =>
      cases hm with
      | inl hm => exact hwina tr hm
      | inr hm => exact hwinb tr hm
    | inr hm => exact hwinc tr hm

/-- Staged omission, strict: all three parts
    strict, with positive denominators, give a
    strict length-weighted average over the
    complete run. Positivity lets each part's
    slack survive rescaling by the other two
    denominators. -/
theorem pairedStrict_staged_weighted
    {p q r s t u k : Nat}
    {tuning heldout : List Nat}
    {a b c : List Trial}
    (hq : 0 < q) (hs : 0 < s) (hu : 0 < u)
    (ha : pairedStrictFractionVerdict p q k tuning
      heldout a)
    (hb : pairedStrictFractionVerdict r s k tuning
      heldout b)
    (hc : pairedStrictFractionVerdict t u k tuning
      heldout c)
    (hab : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ b.flatMap Trial.acceptedTasks)
    (hac : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ c.flatMap Trial.acceptedTasks)
    (hbc : ∀ x ∈ b.flatMap Trial.acceptedTasks,
      x ∉ c.flatMap Trial.acceptedTasks) :
    pairedStrictFractionVerdict
      (p * s * u * a.length
        + r * q * u * b.length
        + t * q * s * c.length)
      (q * s * u * (a ++ b ++ c).length) k tuning
      heldout (a ++ b ++ c) := by
  obtain ⟨wa, hsuba, hlena, hwina⟩ := ha.2.2.2.2
  obtain ⟨wb, hsubb, hlenb, hwinb⟩ := hb.2.2.2.2
  obtain ⟨wc, hsubc, hlenc, hwinc⟩ := hc.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := staged_hygiene
    ha.1 ha.2.1 ha.2.2.1 hb.2.2.1 hc.2.2.1
    ha.2.2.2.1 hb.2.2.2.1 hc.2.2.2.1 hab hac hbc
  have hpos : 0 < (a ++ b ++ c).length := by
    rw [List.length_append, List.length_append]
    have : 0 < a.length := by
      cases a with
      | nil => exact absurd rfl ha.1
      | cons _ _ => simp
    omega
  have hinner : p * s * u * a.length
        + r * q * u * b.length
        + t * q * s * c.length
      < q * s * u
        * (wa.length + wb.length + wc.length) := by
    calc p * s * u * a.length
          + r * q * u * b.length
          + t * q * s * c.length
        = (s * u) * (p * a.length)
          + (q * u) * (r * b.length)
          + (q * s) * (t * c.length) := by ac_rfl
      _ < (s * u) * (q * wa.length)
          + (q * u) * (s * wb.length)
          + (q * s) * (u * wc.length) :=
        Nat.add_lt_add
          (Nat.add_lt_add
            ((Nat.mul_lt_mul_left
              (Nat.mul_pos hs hu)).mpr hlena)
            ((Nat.mul_lt_mul_left
              (Nat.mul_pos hq hu)).mpr hlenb))
          ((Nat.mul_lt_mul_left
            (Nat.mul_pos hq hs)).mpr hlenc)
      _ = q * s * u
          * (wa.length + wb.length
            + wc.length) := by
          rw [Nat.mul_add, Nat.mul_add]; ac_rfl
  refine ⟨hne, hdisj, hnd, hclean,
    wa ++ wb ++ wc,
    (hsuba.append hsubb).append hsubc, ?_, ?_⟩
  · calc (p * s * u * a.length
          + r * q * u * b.length
          + t * q * s * c.length)
        * (a ++ b ++ c).length
        = (a ++ b ++ c).length
          * (p * s * u * a.length
            + r * q * u * b.length
            + t * q * s * c.length) := by ac_rfl
      _ < (a ++ b ++ c).length
          * (q * s * u
            * (wa.length + wb.length
              + wc.length)) :=
        (Nat.mul_lt_mul_left hpos).mpr hinner
      _ = (q * s * u * (a ++ b ++ c).length)
          * (wa ++ wb ++ wc).length := by
          simp only [List.length_append]; ac_rfl
  · intro tr hm
    rw [List.mem_append, List.mem_append] at hm
    cases hm with
    | inl hm =>
      cases hm with
      | inl hm => exact hwina tr hm
      | inr hm => exact hwinb tr hm
    | inr hm => exact hwinc tr hm

/-- Mixed strictness, reported side: a strict
    reported part beside two at-least omitted
    parts already gives a strict three-part claim,
    provided both omitted denominators are positive
    so the reported slack survives rescaling.
    Staging later cuts cannot wash out earned
    strictness. -/
theorem pairedStrict_staged_weighted_of_reported_strict
    {p q r s t u k : Nat}
    {tuning heldout : List Nat}
    {a b c : List Trial}
    (hs : 0 < s) (hu : 0 < u)
    (ha : pairedStrictFractionVerdict p q k tuning
      heldout a)
    (hb : pairedFractionVerdict r s k tuning
      heldout b)
    (hc : pairedFractionVerdict t u k tuning
      heldout c)
    (hab : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ b.flatMap Trial.acceptedTasks)
    (hac : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ c.flatMap Trial.acceptedTasks)
    (hbc : ∀ x ∈ b.flatMap Trial.acceptedTasks,
      x ∉ c.flatMap Trial.acceptedTasks) :
    pairedStrictFractionVerdict
      (p * s * u * a.length
        + r * q * u * b.length
        + t * q * s * c.length)
      (q * s * u * (a ++ b ++ c).length) k tuning
      heldout (a ++ b ++ c) := by
  obtain ⟨wa, hsuba, hlena, hwina⟩ := ha.2.2.2.2
  obtain ⟨wb, hsubb, hlenb, hwinb⟩ := hb.2.2.2.2
  obtain ⟨wc, hsubc, hlenc, hwinc⟩ := hc.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := staged_hygiene
    ha.1 ha.2.1 ha.2.2.1 hb.2.2.1 hc.2.2.1
    ha.2.2.2.1 hb.2.2.2.1 hc.2.2.2.1 hab hac hbc
  have hpos : 0 < (a ++ b ++ c).length := by
    rw [List.length_append, List.length_append]
    have : 0 < a.length := by
      cases a with
      | nil => exact absurd rfl ha.1
      | cons _ _ => simp
    omega
  have hinner : p * s * u * a.length
        + r * q * u * b.length
        + t * q * s * c.length
      < q * s * u
        * (wa.length + wb.length + wc.length) := by
    calc p * s * u * a.length
          + r * q * u * b.length
          + t * q * s * c.length
        = (s * u) * (p * a.length)
          + (q * u) * (r * b.length)
          + (q * s) * (t * c.length) := by ac_rfl
      _ < (s * u) * (q * wa.length)
          + (q * u) * (s * wb.length)
          + (q * s) * (u * wc.length) :=
        Nat.add_lt_add_of_lt_of_le
          (Nat.add_lt_add_of_lt_of_le
            ((Nat.mul_lt_mul_left
              (Nat.mul_pos hs hu)).mpr hlena)
            (Nat.mul_le_mul_left _ hlenb))
          (Nat.mul_le_mul_left _ hlenc)
      _ = q * s * u
          * (wa.length + wb.length
            + wc.length) := by
          rw [Nat.mul_add, Nat.mul_add]; ac_rfl
  refine ⟨hne, hdisj, hnd, hclean,
    wa ++ wb ++ wc,
    (hsuba.append hsubb).append hsubc, ?_, ?_⟩
  · calc (p * s * u * a.length
          + r * q * u * b.length
          + t * q * s * c.length)
        * (a ++ b ++ c).length
        = (a ++ b ++ c).length
          * (p * s * u * a.length
            + r * q * u * b.length
            + t * q * s * c.length) := by ac_rfl
      _ < (a ++ b ++ c).length
          * (q * s * u
            * (wa.length + wb.length
              + wc.length)) :=
        (Nat.mul_lt_mul_left hpos).mpr hinner
      _ = (q * s * u * (a ++ b ++ c).length)
          * (wa ++ wb ++ wc).length := by
          simp only [List.length_append]; ac_rfl
  · intro tr hm
    rw [List.mem_append, List.mem_append] at hm
    cases hm with
    | inl hm =>
      cases hm with
      | inl hm => exact hwina tr hm
      | inr hm => exact hwinb tr hm
    | inr hm => exact hwinc tr hm

/-- Honest limit, concretely: the three-part
    average is sharp. A winning trial reported at
    1/1, a clean stall dropped at the first stage
    and judged at 0/1, and a second clean stall
    dropped at the second stage and judged at 0/1
    give a complete claim of exactly at-least
    one-third — not strict one-third, not
    at-least one-half. Two stages of omission
    dilute exactly as much as the dropped trials
    earned, no less. -/
theorem staged_omission_weighted_sharp_concrete :
    ∃ a b c : List Trial,
      pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] a
      ∧ pairedFractionVerdict 0 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] b
      ∧ pairedFractionVerdict 0 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] c
      ∧ pairedFractionVerdict 1 3 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] (a ++ b ++ c)
      ∧ ¬ pairedStrictFractionVerdict 1 3 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] (a ++ b ++ c)
      ∧ ¬ pairedFractionVerdict 1 2 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] (a ++ b ++ c) := by
  have hrep : pairedFractionVerdict 1 1 8 [100]
      [1, 2, 3, 4, 5, 6, 7, 8]
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩] :=
    paired_imp_pairedFraction (Nat.le_refl 1)
      paired_not_pairedStrict11_concrete.1
  have hstall1 : pairedFractionVerdict 0 1 8 [100]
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
  have hstall2 : pairedFractionVerdict 0 1 8 [100]
      [1, 2, 3, 4, 5, 6, 7, 8]
      [⟨⟨0, 8, 0, 0, 100, 11, 11⟩,
          ⟨0, 8, 0, 0, 100, 11, 11⟩, []⟩] := by
    rw [pairedFraction_zero_numerator_iff]
    refine ⟨by simp, ?_, by simp, ?_⟩
    · intro t ht
      simp at ht
      subst ht
      simp
    · intro tr hm
      simp at hm
      subst hm
      exact ⟨rfl, Nat.le_refl 11⟩
  -- At most one trial in the complete run wins:
  -- the two stalls cannot strictly beat themselves.
  have hwins_le : ∀ wins : List Trial,
      List.Sublist wins
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩,
         ⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
            ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩,
         ⟨⟨0, 8, 0, 0, 100, 11, 11⟩,
            ⟨0, 8, 0, 0, 100, 11, 11⟩, []⟩]
      → (∀ tr ∈ wins,
          strictlyBeats tr.system tr.baseline)
      → wins.length ≤ 1 := by
    intro wins hsub hwin
    have hnd : wins.Nodup :=
      hsub.nodup (by decide)
    have hsubset : wins ⊆
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩] := by
      intro tr hm
      have hmem := hsub.subset hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      cases hmem with
      | inl h => exact h
      | inr h =>
        cases h with
        | inl h =>
          subst h
          exact absurd (hwin _ hm)
            (strictlyBeats_irrefl _)
        | inr h =>
          subst h
          exact absurd (hwin _ hm)
            (strictlyBeats_irrefl _)
    have hle := List.Nodup.length_le_of_subset
      hnd hsubset
    simpa using hle
  refine ⟨_, _, _, hrep, hstall1, hstall2, ?_, ?_,
    ?_⟩
  · have h := pairedFraction_staged_weighted
      hrep hstall1 hstall2 (by simp) (by simp)
      (by simp)
    simpa using h
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    have hle := hwins_le wins hsub
      (fun tr hm => (hwin tr hm).2)
    simp at hlen
    omega
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    have hle := hwins_le wins hsub
      (fun tr hm => (hwin tr hm).2)
    simp at hlen
    omega

#print axioms staged_hygiene
#print axioms pairedFraction_staged_weighted
#print axioms pairedStrict_staged_weighted
#print axioms pairedStrict_staged_weighted_of_reported_strict
#print axioms staged_omission_weighted_sharp_concrete
