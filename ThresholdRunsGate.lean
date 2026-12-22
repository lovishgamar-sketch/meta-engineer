import SupermajorityRunsGate

/-! Phase 215: Threshold runs gate — one exact
fraction claim for every repetition strength.

Phases 212-214 fixed majority (over 1/2) and
supermajority (over 2/3) as separate definitions.
Left there, every quoted strength — three
quarters, nine tenths, 99% — would need its own
phase and its own ad-hoc definition, and nothing
would stop a weaker fraction being quoted in a
stronger fraction's language. Phase 215 defines
the general claim once:
`thresholdRunsVerdict p q k l` is
`p * l.length < q * passing count`, i.e. the
passing fraction strictly exceeds `p / q`, with
no division and no rounding. Majority and
supermajority are proved to be exactly the
`1/2` and `2/3` instances, not approximations.

What is proved. The ladder is exact at every
fraction: per-run pass implies every threshold
with `p < q`
(`allRunsVerdict_imp_thresholdRunsVerdict`), and
thresholds are ordered by their fraction —
if `p₁ / q₁ ≤ p₂ / q₂` (cross-multiplied,
`p₁ * q₂ ≤ p₂ * q₁`, both denominators positive)
then meeting the higher threshold meets the
lower one (`thresholdRunsVerdict_mono`), so
fraction language can never be upgraded.
A threshold at or above 100% (`q ≤ p`) is
unattainable by any batch, however clean
(`thresholdRunsVerdict_impossible`), and a zero
denominator is unattainable too: unanimity is
the per-run claim, not a fraction. Every
threshold claim is non-empty with a witnessed
passing run, failure is exact
(`not_thresholdRunsVerdict_iff`), and both the
plain and clean (`cleanThresholdVerdict`) forms
are reorder-invariant, compose over both halves,
and only get easier as the floor drops. Clean
threshold pools cleanly in the one column it
controls: aggregate violations are exactly zero.

Honest limits, proved concretely. Clean
supermajority is not three-quarters: three
passes plus a clean stall is a clean
supermajority that fails the `3/4` threshold
(`cleanSupermajority_not_threshold34_concrete`).
And a clean `3/4` threshold still tolerates a
clean stalling minority, so it is weaker than
per-run pass
(`cleanThreshold34_stall_minority_concrete`).
Bookkeeping over score records: a complete trial
list, same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- Strictly more than the fraction `p / q` of
    listed runs pass at floor `k`, stated
    cross-multiplied: no division, no rounding.
    The empty batch fails every threshold. -/
def thresholdRunsVerdict (p q k : Nat)
    (l : List BenchScore) : Prop :=
  p * l.length < q * (passingRuns k l).length

/-- Threshold pass at floor `k`, and every listed
    run clean: no dirty minority, however small. -/
def cleanThresholdVerdict (p q k : Nat)
    (l : List BenchScore) : Prop :=
  thresholdRunsVerdict p q k l
    ∧ ∀ a ∈ l, runClean a

/-- Majority is exactly the `1/2` threshold. -/
theorem threshold12_iff_majority (k : Nat)
    (l : List BenchScore) :
    thresholdRunsVerdict 1 2 k l
      ↔ majorityRunsVerdict k l := by
  unfold thresholdRunsVerdict majorityRunsVerdict
  omega

/-- Supermajority is exactly the `2/3` threshold,
    not a rounded percentage of it. -/
theorem threshold23_iff_supermajority (k : Nat)
    (l : List BenchScore) :
    thresholdRunsVerdict 2 3 k l
      ↔ supermajorityRunsVerdict k l := by
  unfold thresholdRunsVerdict
    supermajorityRunsVerdict
  omega

/-- The per-run claim tops every proper fraction:
    every run passing meets any threshold with
    `p < q`. -/
theorem allRunsVerdict_imp_thresholdRunsVerdict
    {p q k : Nat} {l : List BenchScore}
    (hpq : p < q) (hall : allRunsVerdict k l) :
    thresholdRunsVerdict p q k l := by
  unfold thresholdRunsVerdict
  rw [passingRuns_eq_self_of_all hall.2]
  have hpos : 0 < l.length := by
    cases l with
    | nil => exact absurd rfl hall.1
    | cons a rest => simp
  exact (Nat.mul_lt_mul_right hpos).mpr hpq

/-- Thresholds are ordered by their fraction:
    meeting a higher fraction meets every lower
    one. Fraction language cannot be upgraded. -/
theorem thresholdRunsVerdict_mono
    {p₁ q₁ p₂ q₂ k : Nat} {l : List BenchScore}
    (hq₁ : 0 < q₁) (_hq₂ : 0 < q₂)
    (hfrac : p₁ * q₂ ≤ p₂ * q₁)
    (h : thresholdRunsVerdict p₂ q₂ k l) :
    thresholdRunsVerdict p₁ q₁ k l := by
  unfold thresholdRunsVerdict at *
  have key : q₂ * (p₁ * l.length)
      < q₂ * (q₁ * (passingRuns k l).length) := by
    calc q₂ * (p₁ * l.length)
        = (p₁ * q₂) * l.length := by ac_rfl
      _ ≤ (p₂ * q₁) * l.length :=
          Nat.mul_le_mul hfrac (Nat.le_refl _)
      _ = q₁ * (p₂ * l.length) := by ac_rfl
      _ < q₁ * (q₂ * (passingRuns k l).length) :=
          (Nat.mul_lt_mul_left hq₁).mpr h
      _ = q₂ * (q₁ * (passingRuns k l).length) := by
          ac_rfl
  exact Nat.lt_of_mul_lt_mul_left key

/-- A threshold at or above 100% is unattainable:
    no batch, however clean, meets `q ≤ p`.
    Unanimity is the per-run claim, not a
    fraction. -/
theorem thresholdRunsVerdict_impossible
    {p q k : Nat} {l : List BenchScore}
    (hpq : q ≤ p) :
    ¬ thresholdRunsVerdict p q k l := by
  unfold thresholdRunsVerdict
  have hle := passingRuns_length_le k l
  have h1 : q * (passingRuns k l).length
      ≤ q * l.length :=
    Nat.mul_le_mul (Nat.le_refl q) hle
  have h2 : q * l.length ≤ p * l.length :=
    Nat.mul_le_mul hpq (Nat.le_refl _)
  omega

/-- A zero denominator is unattainable too: the
    fraction `p / 0` is not a claim any batch can
    meet. -/
theorem thresholdRunsVerdict_zero_denominator
    {p k : Nat} {l : List BenchScore} :
    ¬ thresholdRunsVerdict p 0 k l := by
  unfold thresholdRunsVerdict
  simp

theorem thresholdRunsVerdict_nonempty
    {p q k : Nat} {l : List BenchScore}
    (h : thresholdRunsVerdict p q k l) :
    l ≠ [] := by
  intro hnil
  subst hnil
  unfold thresholdRunsVerdict passingRuns at h
  simp at h

theorem thresholdRunsVerdict_exists_passing
    {p q k : Nat} {l : List BenchScore}
    (h : thresholdRunsVerdict p q k l) :
    ∃ a ∈ l, benchVerdict k a := by
  by_cases hpass : passingRuns k l = []
  · unfold thresholdRunsVerdict at h
    rw [hpass] at h
    simp at h
  · cases hpr : passingRuns k l with
    | nil => exact absurd hpr hpass
    | cons a rest =>
      have ha : a ∈ passingRuns k l := by
        rw [hpr]; simp
      exact ⟨a, (mem_passingRuns.mp ha).1,
        (mem_passingRuns.mp ha).2⟩

/-- Failure is exact: not meeting the threshold
    iff `q` times the passing count does not
    exceed `p` times the batch size. -/
theorem not_thresholdRunsVerdict_iff
    (p q k : Nat) (l : List BenchScore) :
    ¬ thresholdRunsVerdict p q k l
      ↔ q * (passingRuns k l).length
          ≤ p * l.length := by
  unfold thresholdRunsVerdict
  omega

/-- Reordering the trial list cannot change the
    threshold claim. -/
theorem thresholdRunsVerdict_perm {p q k : Nat}
    {l₁ l₂ : List BenchScore}
    (h : List.Perm l₁ l₂) :
    thresholdRunsVerdict p q k l₁
      ↔ thresholdRunsVerdict p q k l₂ := by
  unfold thresholdRunsVerdict passingRuns
  rw [h.length_eq, (h.filter _).length_eq]

/-- Thresholds of both halves compose: neither
    half's fraction is diluted by the other. -/
theorem thresholdRunsVerdict_append
    {p q k : Nat} {l₁ l₂ : List BenchScore}
    (h₁ : thresholdRunsVerdict p q k l₁)
    (h₂ : thresholdRunsVerdict p q k l₂) :
    thresholdRunsVerdict p q k (l₁ ++ l₂) := by
  unfold thresholdRunsVerdict passingRuns at *
  rw [List.filter_append, List.length_append,
    List.length_append, Nat.mul_add, Nat.mul_add]
  omega

/-- Lowering the floor can only help: the passing
    count grows. -/
theorem thresholdRunsVerdict_floor_mono
    {p q k₁ k₂ : Nat} {l : List BenchScore}
    (h : thresholdRunsVerdict p q k₂ l)
    (hk : k₁ ≤ k₂) :
    thresholdRunsVerdict p q k₁ l := by
  unfold thresholdRunsVerdict at *
  have hmono := passingRuns_length_floor_mono hk l
  have hq : q * (passingRuns k₂ l).length
      ≤ q * (passingRuns k₁ l).length :=
    Nat.mul_le_mul (Nat.le_refl q) hmono
  omega

/-- The per-run claim implies clean threshold at
    every proper fraction. -/
theorem allRunsVerdict_imp_cleanThresholdVerdict
    {p q k : Nat} {l : List BenchScore}
    (hpq : p < q) (hall : allRunsVerdict k l) :
    cleanThresholdVerdict p q k l :=
  ⟨allRunsVerdict_imp_thresholdRunsVerdict hpq hall,
    fun a ha =>
      benchVerdict_imp_runClean (hall.2 a ha)⟩

/-- Clean thresholds inherit the fraction order:
    a clean higher fraction is a clean lower one. -/
theorem cleanThresholdVerdict_mono
    {p₁ q₁ p₂ q₂ k : Nat} {l : List BenchScore}
    (hq₁ : 0 < q₁) (_hq₂ : 0 < q₂)
    (hfrac : p₁ * q₂ ≤ p₂ * q₁)
    (h : cleanThresholdVerdict p₂ q₂ k l) :
    cleanThresholdVerdict p₁ q₁ k l :=
  ⟨thresholdRunsVerdict_mono hq₁ _hq₂ hfrac h.1, h.2⟩

theorem cleanThresholdVerdict_mem_clean
    {p q k : Nat} {l : List BenchScore}
    {a : BenchScore}
    (h : cleanThresholdVerdict p q k l)
    (ha : a ∈ l) : runClean a :=
  h.2 a ha

/-- One dirty listed run kills the clean claim,
    however high the fraction met. -/
theorem dirty_member_kills_cleanThreshold
    {p q k : Nat} {l : List BenchScore}
    {a : BenchScore}
    (ha : a ∈ l) (hd : ¬ runClean a) :
    ¬ cleanThresholdVerdict p q k l :=
  fun h => hd (h.2 a ha)

/-- Failure is exact: not clean threshold iff the
    threshold fails or some listed run is dirty.
    No third way to fail. -/
theorem not_cleanThresholdVerdict_iff
    (p q k : Nat) (l : List BenchScore) :
    ¬ cleanThresholdVerdict p q k l
      ↔ ¬ thresholdRunsVerdict p q k l
        ∨ ∃ a ∈ l, ¬ runClean a := by
  constructor
  · intro h
    by_cases hs : thresholdRunsVerdict p q k l
    · right
      by_cases hd : ∃ a ∈ l, ¬ runClean a
      · exact hd
      · exfalso
        apply h
        refine ⟨hs, fun a ha => ?_⟩
        by_cases hc : runClean a
        · exact hc
        · exact absurd ⟨a, ha, hc⟩ hd
    · exact Or.inl hs
  · intro h hc
    cases h with
    | inl hs => exact hs hc.1
    | inr hd =>
      obtain ⟨a, ha, hda⟩ := hd
      exact hda (hc.2 a ha)

/-- Reordering cannot change the clean threshold
    claim. -/
theorem cleanThresholdVerdict_perm {p q k : Nat}
    {l₁ l₂ : List BenchScore}
    (h : List.Perm l₁ l₂) :
    cleanThresholdVerdict p q k l₁
      ↔ cleanThresholdVerdict p q k l₂ := by
  constructor
  · intro hc
    exact ⟨(thresholdRunsVerdict_perm h).mp hc.1,
      fun a ha => hc.2 a (h.mem_iff.mpr ha)⟩
  · intro hc
    exact ⟨(thresholdRunsVerdict_perm h).mpr hc.1,
      fun a ha => hc.2 a (h.mem_iff.mp ha)⟩

/-- Clean thresholds of both halves compose. -/
theorem cleanThresholdVerdict_append
    {p q k : Nat} {l₁ l₂ : List BenchScore}
    (h₁ : cleanThresholdVerdict p q k l₁)
    (h₂ : cleanThresholdVerdict p q k l₂) :
    cleanThresholdVerdict p q k (l₁ ++ l₂) :=
  ⟨thresholdRunsVerdict_append h₁.1 h₂.1,
    fun a ha => by
      cases List.mem_append.mp ha with
      | inl h => exact h₁.2 a h
      | inr h => exact h₂.2 a h⟩

/-- Lowering the floor can only help; cleanliness
    does not depend on the floor. -/
theorem cleanThresholdVerdict_floor_mono
    {p q k₁ k₂ : Nat} {l : List BenchScore}
    (h : cleanThresholdVerdict p q k₂ l)
    (hk : k₁ ≤ k₂) :
    cleanThresholdVerdict p q k₁ l :=
  ⟨thresholdRunsVerdict_floor_mono h.1 hk, h.2⟩

/-- The one pooled column clean threshold
    controls: aggregate violations are exactly
    zero. -/
theorem cleanThresholdVerdict_aggregate_violations
    {p q k : Nat} {l : List BenchScore}
    (h : cleanThresholdVerdict p q k l) :
    (aggregateList l).violations = 0 := by
  rw [(aggregateList_columns l).2.2.1]
  exact sum_violations_eq_zero_of_all_clean h.2

/-- Clean supermajority is not three-quarters:
    three passes plus a clean stall is a clean
    supermajority at floor 8 that fails the `3/4`
    threshold. Supermajority language cannot be
    upgraded to three-quarters language. -/
theorem cleanSupermajority_not_threshold34_concrete :
    cleanSupermajorityVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨0, 0, 0, 0, 100, 10, 18⟩]
      ∧ ¬ cleanThresholdVerdict 3 4 8
          [⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩] := by
  constructor
  · refine ⟨?_, ?_⟩
    · unfold supermajorityRunsVerdict passingRuns
        verdictBool
      decide
    · intro a ha
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by decide⟩
  · intro h
    have hs := h.1
    revert hs
    unfold thresholdRunsVerdict passingRuns
      verdictBool
    decide

/-- A clean `3/4` threshold still tolerates a
    clean stalling minority: seven passes plus a
    clean stall meets it at floor 8, yet fails
    the per-run claim. -/
theorem cleanThreshold34_stall_minority_concrete :
    cleanThresholdVerdict 3 4 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨0, 0, 0, 0, 100, 10, 18⟩]
      ∧ ¬ allRunsVerdict 8
          [⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩] := by
  constructor
  · refine ⟨?_, ?_⟩
    · unfold thresholdRunsVerdict passingRuns
        verdictBool
      decide
    · intro a ha
      simp at ha
      rcases ha with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by decide⟩
  · exact failing_member_kills_allRuns
      (sc := ⟨0, 0, 0, 0, 100, 10, 18⟩) (by simp)
      (by unfold benchVerdict; decide)

#print axioms threshold12_iff_majority
#print axioms threshold23_iff_supermajority
#print axioms allRunsVerdict_imp_thresholdRunsVerdict
#print axioms thresholdRunsVerdict_mono
#print axioms thresholdRunsVerdict_impossible
#print axioms thresholdRunsVerdict_zero_denominator
#print axioms thresholdRunsVerdict_nonempty
#print axioms thresholdRunsVerdict_exists_passing
#print axioms not_thresholdRunsVerdict_iff
#print axioms thresholdRunsVerdict_perm
#print axioms thresholdRunsVerdict_append
#print axioms thresholdRunsVerdict_floor_mono
#print axioms allRunsVerdict_imp_cleanThresholdVerdict
#print axioms cleanThresholdVerdict_mono
#print axioms dirty_member_kills_cleanThreshold
#print axioms not_cleanThresholdVerdict_iff
#print axioms cleanThresholdVerdict_perm
#print axioms cleanThresholdVerdict_append
#print axioms cleanThresholdVerdict_floor_mono
#print axioms cleanThresholdVerdict_aggregate_violations
#print axioms cleanSupermajority_not_threshold34_concrete
#print axioms cleanThreshold34_stall_minority_concrete
