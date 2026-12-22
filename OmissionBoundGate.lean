import CompleteReportGate

/-! Phase 223: Omission bound gate — how much can
omission inflate a headline, exactly?

Phase 222 proved omission can inflate (a reported
100% can be a complete one-half) but left the size
of the inflation unquantified. Phase 223 quantifies
it. Restoring omitted trials can only dilute the
reported wins over a larger denominator, and the
dilution is exact: a reported at-least `p / q`
becomes a complete at-least
`(p * reported.length) / (q * complete.length)`
(`pairedFraction_complete_diluted_exact`, strict
likewise), provided the omitted part is itself
hygienic — duplicate-free, clean, sharing no
accepted task with the reported part. A dirty or
reusing omitted part gets no diluted claim at all;
it kills the complete claim outright, as Phase 222
showed hygiene splits back out.

If the omitted part is also bounded in size —
at most `m` times the reported part — the diluted
fraction has a clean floor: the complete run meets
at-least `p / (q * (m + 1))`
(`pairedFraction_complete_of_omission_le`, strict
likewise). The case that matters in reporting,
omitted no larger than reported, halves the quoted
fraction at worst: `p / (2 * q)`
(`pairedFraction_complete_of_omission_le_reported`).
So "we omitted at most as many trials as we
reported" is a checkable promise with a proved
price, not a reassurance.

Honest limit, proved concretely: the bound is
sharp. One winning trial reported, one clean stall
omitted, meets at-least one-half over the complete
run but not strict one-half and not at-least 100%
(`omission_bound_sharp_concrete`), so no better
floor than `p / (2 * q)` exists at `m = 1` without
judging the omitted trials themselves. Without any
size bound there is no floor at all beyond the
exact dilution formula, whose denominator grows
with every omitted trial. That the declared split
really is every trial run, the omitted count is
honest, same sealed tasks per pairing, one honest
spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost,
margin, or superiority claim is made. -/

/-- Exact dilution: restoring a hygienic omitted
    part turns a reported at-least `p / q` into a
    complete at-least
    `(p * reported.length) / (q * complete.length)`.
    The reported wins are unchanged; only the
    denominator grows, by exactly the complete
    length. -/
theorem pairedFraction_complete_diluted_exact
    {p q k : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete)
    (hrep : pairedFractionVerdict p q k tuning
      heldout reported)
    (homit_nd : (omitted.flatMap
      Trial.acceptedTasks).Nodup)
    (homit_clean : ∀ tr ∈ omitted, runClean tr.system)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks) :
    pairedFractionVerdict (p * reported.length)
      (q * complete.length) k tuning heldout
      complete := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := hrep.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    hrep.1 hrep.2.1 hrep.2.2.1 homit_nd
    hrep.2.2.2.1 homit_clean hcross
  rw [h]
  refine ⟨hne, hdisj, hnd, hclean, wins,
    by simpa using hsub.append (List.nil_sublist omitted),
    ?_, hwin⟩
  calc (p * reported.length) * (reported ++ omitted).length
      = (reported ++ omitted).length
          * (p * reported.length) := by ac_rfl
    _ ≤ (reported ++ omitted).length
          * (q * wins.length) :=
        Nat.mul_le_mul_left _ hlen
    _ = (q * (reported ++ omitted).length)
          * wins.length := by ac_rfl

/-- Strict exact dilution: a reported strict
    `p / q` becomes a complete strict
    `(p * reported.length) / (q * complete.length)`
    once a hygienic omitted part is restored. The
    complete length is positive because the
    reported part is non-empty, so the strict
    inequality survives the rescaling. -/
theorem pairedStrict_complete_diluted_exact
    {p q k : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete)
    (hrep : pairedStrictFractionVerdict p q k tuning
      heldout reported)
    (homit_nd : (omitted.flatMap
      Trial.acceptedTasks).Nodup)
    (homit_clean : ∀ tr ∈ omitted, runClean tr.system)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks) :
    pairedStrictFractionVerdict (p * reported.length)
      (q * complete.length) k tuning heldout
      complete := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := hrep.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    hrep.1 hrep.2.1 hrep.2.2.1 homit_nd
    hrep.2.2.2.1 homit_clean hcross
  have hpos : 0 < (reported ++ omitted).length := by
    rw [List.length_append]
    have : 0 < reported.length := by
      cases reported with
      | nil => exact absurd rfl hrep.1
      | cons _ _ => simp
    omega
  rw [h]
  refine ⟨hne, hdisj, hnd, hclean, wins,
    by simpa using hsub.append (List.nil_sublist omitted),
    ?_, hwin⟩
  calc (p * reported.length) * (reported ++ omitted).length
      = (reported ++ omitted).length
          * (p * reported.length) := by ac_rfl
    _ < (reported ++ omitted).length
          * (q * wins.length) :=
        (Nat.mul_lt_mul_left hpos).mpr hlen
    _ = (q * (reported ++ omitted).length)
          * wins.length := by ac_rfl

/-- Bounded omission, at-least: if the omitted
    part is hygienic and at most `m` times the
    reported part, the complete run meets at-least
    `p / (q * (m + 1))`. The size bound is the
    whole price of omission. -/
theorem pairedFraction_complete_of_omission_le
    {p q k m : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete)
    (hrep : pairedFractionVerdict p q k tuning
      heldout reported)
    (homit_nd : (omitted.flatMap
      Trial.acceptedTasks).Nodup)
    (homit_clean : ∀ tr ∈ omitted, runClean tr.system)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks)
    (hbound : omitted.length ≤ m * reported.length) :
    pairedFractionVerdict p (q * (m + 1)) k tuning
      heldout complete := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := hrep.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    hrep.1 hrep.2.1 hrep.2.2.1 homit_nd
    hrep.2.2.2.1 homit_clean hcross
  rw [h]
  refine ⟨hne, hdisj, hnd, hclean, wins,
    by simpa using hsub.append (List.nil_sublist omitted),
    ?_, hwin⟩
  calc p * (reported ++ omitted).length
      = p * reported.length + p * omitted.length := by
        rw [List.length_append, Nat.mul_add]
    _ ≤ p * reported.length
          + p * (m * reported.length) :=
        Nat.add_le_add_left
          (Nat.mul_le_mul_left p hbound) _
    _ = (m + 1) * (p * reported.length) := by
        rw [Nat.add_mul, Nat.one_mul,
          show p * (m * reported.length)
              = m * (p * reported.length) from by ac_rfl,
          Nat.add_comm]
    _ ≤ (m + 1) * (q * wins.length) :=
        Nat.mul_le_mul_left _ hlen
    _ = (q * (m + 1)) * wins.length := by ac_rfl

/-- Bounded omission, strict: a reported strict
    `p / q` with a hygienic omitted part at most
    `m` times the reported part is a complete
    strict `p / (q * (m + 1))`. -/
theorem pairedStrict_complete_of_omission_le
    {p q k m : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete)
    (hrep : pairedStrictFractionVerdict p q k tuning
      heldout reported)
    (homit_nd : (omitted.flatMap
      Trial.acceptedTasks).Nodup)
    (homit_clean : ∀ tr ∈ omitted, runClean tr.system)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks)
    (hbound : omitted.length ≤ m * reported.length) :
    pairedStrictFractionVerdict p (q * (m + 1)) k
      tuning heldout complete := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := hrep.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    hrep.1 hrep.2.1 hrep.2.2.1 homit_nd
    hrep.2.2.2.1 homit_clean hcross
  rw [h]
  refine ⟨hne, hdisj, hnd, hclean, wins,
    by simpa using hsub.append (List.nil_sublist omitted),
    ?_, hwin⟩
  calc p * (reported ++ omitted).length
      = p * reported.length + p * omitted.length := by
        rw [List.length_append, Nat.mul_add]
    _ ≤ p * reported.length
          + p * (m * reported.length) :=
        Nat.add_le_add_left
          (Nat.mul_le_mul_left p hbound) _
    _ = (m + 1) * (p * reported.length) := by
        rw [Nat.add_mul, Nat.one_mul,
          show p * (m * reported.length)
              = m * (p * reported.length) from by ac_rfl,
          Nat.add_comm]
    _ < (m + 1) * (q * wins.length) :=
        (Nat.mul_lt_mul_left (Nat.succ_pos m)).mpr hlen
    _ = (q * (m + 1)) * wins.length := by ac_rfl

/-- The reporting case: omitting no more trials
    than were reported at worst halves the quoted
    fraction. A reported at-least `p / q` is a
    complete at-least `p / (2 * q)`. -/
theorem pairedFraction_complete_of_omission_le_reported
    {p q k : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete)
    (hrep : pairedFractionVerdict p q k tuning
      heldout reported)
    (homit_nd : (omitted.flatMap
      Trial.acceptedTasks).Nodup)
    (homit_clean : ∀ tr ∈ omitted, runClean tr.system)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks)
    (hbound : omitted.length ≤ reported.length) :
    pairedFractionVerdict p (2 * q) k tuning
      heldout complete := by
  have h1 := pairedFraction_complete_of_omission_le
    (m := 1) h hrep homit_nd homit_clean hcross
    (by simpa using hbound)
  rwa [show q * (1 + 1) = 2 * q by ac_rfl] at h1

/-- Honest limit, concretely: the `m = 1` bound is
    sharp. One winning trial reported and one
    clean stall omitted — omitted no larger than
    reported — meets at-least one-half over the
    complete run, but not strict one-half and not
    at-least 100%. No better floor exists without
    judging the omitted trials themselves. -/
theorem omission_bound_sharp_concrete :
    ∃ reported omitted : List Trial,
      omitted.length ≤ reported.length
      ∧ pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] reported
      ∧ pairedFractionVerdict 1 2 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (reported ++ omitted)
      ∧ ¬ pairedStrictFractionVerdict 1 2 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (reported ++ omitted)
      ∧ ¬ pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (reported ++ omitted) := by
  refine ⟨[⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩],
    [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
        ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩],
    by simp,
    paired_imp_pairedFraction (Nat.le_refl 1)
      paired_not_pairedStrict11_concrete.1,
    by simpa [poolTrials] using
      hetero_pool_not_upgrade_concrete.1,
    ?_,
    by simpa [poolTrials] using
      hetero_pool_not_upgrade_concrete.2⟩
  intro h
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

#print axioms pairedFraction_complete_diluted_exact
#print axioms pairedStrict_complete_diluted_exact
#print axioms pairedFraction_complete_of_omission_le
#print axioms pairedStrict_complete_of_omission_le
#print axioms pairedFraction_complete_of_omission_le_reported
#print axioms omission_bound_sharp_concrete
