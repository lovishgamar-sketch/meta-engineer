import ThresholdRunsGate

/-! Phase 216: At-least threshold gate — the
non-strict fraction claim and its exact boundary.

Phase 215 defined the strict claim: strictly more
than `p / q` of listed runs pass. Real benchmark
language also says "at least 90%", and the two are
not interchangeable: exactly three passes in four
runs is at least three-quarters but is not over
three-quarters, and a tie is at least half but is
not a majority. Left unstated, an at-least result
can be quoted in strict language (or a strict
result demanded where at-least was promised) with
nothing in the kernel objecting. Phase 216 defines
`atLeastThresholdVerdict p q k l`: the batch is
non-empty (without that clause the empty batch
would satisfy every at-least claim vacuously,
`0 ≤ 0`) and `p * l.length ≤ q * passing count`,
cross-multiplied, no division, no rounding.

What is proved. The boundary between the two
claims is exact: at-least holds iff the strict
threshold holds or the batch sits exactly on the
fraction (`atLeastThresholdVerdict_iff_strict_or_boundary`),
so the only daylight between "at least" and "over"
is the equality case, named. Strict implies
at-least, clean strict implies clean at-least, and
the converse fails concretely at the boundary
(`cleanAtLeast34_not_cleanThreshold_concrete`,
`atLeast12_tie_not_majority_concrete`). At-least
fractions are ordered by their fraction
(`atLeastThresholdVerdict_mono`), invariant under
positive rescaling of numerator and denominator
(`atLeastThresholdVerdict_scale_iff`), compose over
both halves, are reorder-invariant, and only get
easier as the floor drops. Above 100% (`q < p`) is
unattainable, a zero denominator with a positive
numerator is unattainable, and "at least 0" is
exactly non-emptiness — a vacuous claim, fenced as
one (`atLeastThresholdVerdict_zero_numerator_iff`).
Unlike the strict claim, at-least 100% is
attainable and is exactly the per-run claim:
`atLeastThresholdVerdict 1 1 k l ↔ allRunsVerdict k l`
(`atLeast11_iff_allRunsVerdict`), while strict
`1 / 1` remains impossible even when every run
passes (`atLeast11_not_threshold11_concrete`).
Failure is exact for both the plain and clean
forms, one dirty run kills the clean form however
high the fraction, and clean at-least pools
cleanly in the one column it controls: aggregate
violations are exactly zero.

Honest limits, proved concretely: the boundary
batch (three passes, one clean stall) meets clean
at-least three-quarters while failing clean strict
three-quarters, and tolerates that stalling
minority, so at-least language is weaker than both
strict language at the same fraction and the
per-run claim. Bookkeeping over score records: a
complete trial list, same sealed tasks, one honest
spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost,
margin, or superiority claim is made. -/

/-- At least the fraction `p / q` of listed runs
    pass at floor `k`, stated cross-multiplied.
    The non-emptiness clause is load-bearing:
    without it the empty batch satisfies every
    at-least claim vacuously. -/
def atLeastThresholdVerdict (p q k : Nat)
    (l : List BenchScore) : Prop :=
  l ≠ [] ∧ p * l.length
    ≤ q * (passingRuns k l).length

/-- At-least threshold pass at floor `k`, and
    every listed run clean: no dirty minority,
    however small. -/
def cleanAtLeastThresholdVerdict (p q k : Nat)
    (l : List BenchScore) : Prop :=
  atLeastThresholdVerdict p q k l
    ∧ ∀ a ∈ l, runClean a

/-- The exact boundary: at-least holds iff the
    strict threshold holds, or the batch sits
    exactly on the fraction. The equality case is
    the whole difference between the two claims. -/
theorem atLeastThresholdVerdict_iff_strict_or_boundary
    (p q k : Nat) (l : List BenchScore) :
    atLeastThresholdVerdict p q k l
      ↔ thresholdRunsVerdict p q k l
        ∨ (l ≠ [] ∧ p * l.length
            = q * (passingRuns k l).length) := by
  unfold atLeastThresholdVerdict thresholdRunsVerdict
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le h.2 with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨h.1, heq⟩
  · intro h
    cases h with
    | inl hlt =>
      exact ⟨thresholdRunsVerdict_nonempty hlt,
        Nat.le_of_lt hlt⟩
    | inr hbd => exact ⟨hbd.1, Nat.le_of_eq hbd.2⟩

/-- Strict implies at-least at the same fraction:
    "over" may always be quoted as "at least". -/
theorem thresholdRunsVerdict_imp_atLeast
    {p q k : Nat} {l : List BenchScore}
    (h : thresholdRunsVerdict p q k l) :
    atLeastThresholdVerdict p q k l :=
  ⟨thresholdRunsVerdict_nonempty h,
    Nat.le_of_lt h⟩

theorem cleanThreshold_imp_cleanAtLeast
    {p q k : Nat} {l : List BenchScore}
    (h : cleanThresholdVerdict p q k l) :
    cleanAtLeastThresholdVerdict p q k l :=
  ⟨thresholdRunsVerdict_imp_atLeast h.1, h.2⟩

/-- At-least thresholds are ordered by their
    fraction: meeting a higher fraction meets
    every lower one. Fraction language cannot be
    upgraded. -/
theorem atLeastThresholdVerdict_mono
    {p₁ q₁ p₂ q₂ k : Nat} {l : List BenchScore}
    (hq₁ : 0 < q₁) (_hq₂ : 0 < q₂)
    (hfrac : p₁ * q₂ ≤ p₂ * q₁)
    (h : atLeastThresholdVerdict p₂ q₂ k l) :
    atLeastThresholdVerdict p₁ q₁ k l := by
  refine ⟨h.1, ?_⟩
  have key : q₂ * (p₁ * l.length)
      ≤ q₂ * (q₁ * (passingRuns k l).length) := by
    calc q₂ * (p₁ * l.length)
        = (p₁ * q₂) * l.length := by ac_rfl
      _ ≤ (p₂ * q₁) * l.length :=
          Nat.mul_le_mul hfrac (Nat.le_refl _)
      _ = q₁ * (p₂ * l.length) := by ac_rfl
      _ ≤ q₁ * (q₂ * (passingRuns k l).length) :=
          Nat.mul_le_mul (Nat.le_refl q₁) h.2
      _ = q₂ * (q₁ * (passingRuns k l).length) := by
          ac_rfl
  exact Nat.le_of_mul_le_mul_left key _hq₂

/-- Rescaling numerator and denominator by a
    positive factor changes nothing: `6 / 8` and
    `3 / 4` are the same claim, exactly. -/
theorem atLeastThresholdVerdict_scale_iff
    {c p q k : Nat} {l : List BenchScore}
    (hc : 0 < c) :
    atLeastThresholdVerdict (c * p) (c * q) k l
      ↔ atLeastThresholdVerdict p q k l := by
  unfold atLeastThresholdVerdict
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    have h2 : c * (p * l.length)
        ≤ c * (q * (passingRuns k l).length) := by
      calc c * (p * l.length)
          = (c * p) * l.length := by ac_rfl
        _ ≤ (c * q) * (passingRuns k l).length := h.2
        _ = c * (q * (passingRuns k l).length) := by
            ac_rfl
    exact Nat.le_of_mul_le_mul_left h2 hc
  · intro h
    refine ⟨h.1, ?_⟩
    calc (c * p) * l.length
        = c * (p * l.length) := by ac_rfl
      _ ≤ c * (q * (passingRuns k l).length) :=
          Nat.mul_le_mul (Nat.le_refl c) h.2
      _ = (c * q) * (passingRuns k l).length := by
          ac_rfl

/-- Above 100% is unattainable: no batch meets
    `q < p`, however clean. At exactly 100% the
    at-least claim becomes attainable (below);
    the strict claim never is. -/
theorem atLeastThresholdVerdict_impossible_above
    {p q k : Nat} {l : List BenchScore}
    (hpq : q < p) :
    ¬ atLeastThresholdVerdict p q k l := by
  intro h
  have hpos : 0 < l.length := by
    cases l with
    | nil => exact absurd rfl h.1
    | cons a rest => simp
  have hle := passingRuns_length_le k l
  have h1 : q * (passingRuns k l).length
      ≤ q * l.length :=
    Nat.mul_le_mul (Nat.le_refl q) hle
  have h2 : q * l.length < p * l.length :=
    (Nat.mul_lt_mul_right hpos).mpr hpq
  have h3 := h.2
  omega

/-- A zero denominator with a positive numerator
    is unattainable: `p / 0` is not a claim any
    batch can meet, at-least or strict. -/
theorem atLeastThresholdVerdict_zero_denominator
    {p k : Nat} {l : List BenchScore}
    (hp : 0 < p) :
    ¬ atLeastThresholdVerdict p 0 k l := by
  intro h
  have h2 := h.2
  simp at h2
  have hpos : 0 < l.length := by
    cases l with
    | nil => exact absurd rfl h.1
    | cons a rest => simp
  have h3 : 0 < p * l.length :=
    Nat.mul_pos hp hpos
  omega

/-- "At least 0" is exactly non-emptiness: a
    vacuous claim, fenced as one. It certifies
    that trials exist and nothing about them. -/
theorem atLeastThresholdVerdict_zero_numerator_iff
    (q k : Nat) (l : List BenchScore) :
    atLeastThresholdVerdict 0 q k l ↔ l ≠ [] := by
  unfold atLeastThresholdVerdict
  simp

/-- Every listed run passing, from the passing
    count equalling the batch size. -/
theorem all_pass_of_passingRuns_length_eq
    {k : Nat} {l : List BenchScore}
    (h : (passingRuns k l).length = l.length) :
    ∀ a ∈ l, benchVerdict k a := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons a rest ih =>
    intro b hb
    by_cases ha : verdictBool k a = true
    · have hrest : (passingRuns k rest).length
          = rest.length := by
        unfold passingRuns at h
        simp [ha] at h
        have hall : ∀ x ∈ rest, benchVerdict k x :=
          fun x hx =>
            (verdictBool_iff k x).mp (h x hx)
        rw [passingRuns_eq_self_of_all hall]
      simp at hb
      cases hb with
      | inl hba =>
        rw [hba]
        exact (verdictBool_iff k a).mp ha
      | inr hbr => exact ih hrest b hbr
    · exfalso
      have hle := passingRuns_length_le k rest
      unfold passingRuns at h hle
      simp [ha] at h
      omega

/-- At-least 100% is exactly the per-run claim.
    This is where the at-least ladder tops out:
    unanimity, stated as a fraction, with the
    non-emptiness clause doing its work. -/
theorem atLeast11_iff_allRunsVerdict
    (k : Nat) (l : List BenchScore) :
    atLeastThresholdVerdict 1 1 k l
      ↔ allRunsVerdict k l := by
  unfold atLeastThresholdVerdict allRunsVerdict
  constructor
  · intro h
    have hle := passingRuns_length_le k l
    simp at h
    exact ⟨h.1,
      all_pass_of_passingRuns_length_eq
        (Nat.le_antisymm hle h.2)⟩
  · intro h
    rw [passingRuns_eq_self_of_all h.2]
    simp [h.1]

/-- The per-run claim meets every at-least
    fraction up to and including 100%. -/
theorem allRunsVerdict_imp_atLeast
    {p q k : Nat} {l : List BenchScore}
    (hpq : p ≤ q) (hall : allRunsVerdict k l) :
    atLeastThresholdVerdict p q k l := by
  unfold atLeastThresholdVerdict
  rw [passingRuns_eq_self_of_all hall.2]
  exact ⟨hall.1,
    Nat.mul_le_mul hpq (Nat.le_refl _)⟩

/-- A positive at-least claim is witnessed: some
    listed run actually passes. Only the vacuous
    zero-numerator claim can hold with no passes. -/
theorem atLeastThresholdVerdict_exists_passing
    {p q k : Nat} {l : List BenchScore}
    (hp : 0 < p)
    (h : atLeastThresholdVerdict p q k l) :
    ∃ a ∈ l, benchVerdict k a := by
  have hpos : 0 < l.length := by
    cases l with
    | nil => exact absurd rfl h.1
    | cons a rest => simp
  have hpass : 0 < (passingRuns k l).length := by
    by_cases hzero : 0 < (passingRuns k l).length
    · exact hzero
    · exfalso
      have hlen : (passingRuns k l).length = 0 := by
        omega
      have h2 := h.2
      rw [hlen] at h2
      simp at h2
      have h3 : 0 < p * l.length :=
        Nat.mul_pos hp hpos
      omega
  cases hpr : passingRuns k l with
  | nil => simp [hpr] at hpass
  | cons a rest =>
    have ha : a ∈ passingRuns k l := by
      rw [hpr]; simp
    exact ⟨a, (mem_passingRuns.mp ha).1,
      (mem_passingRuns.mp ha).2⟩

/-- Failure is exact: not at-least iff the batch
    is empty or the passing fraction falls
    strictly below `p / q`. No third way. -/
theorem not_atLeastThresholdVerdict_iff
    (p q k : Nat) (l : List BenchScore) :
    ¬ atLeastThresholdVerdict p q k l
      ↔ l = [] ∨ q * (passingRuns k l).length
          < p * l.length := by
  unfold atLeastThresholdVerdict
  constructor
  · intro h
    by_cases hne : l = []
    · exact Or.inl hne
    · by_cases hlt : q * (passingRuns k l).length
          < p * l.length
      · exact Or.inr hlt
      · exfalso
        have hle : p * l.length
            ≤ q * (passingRuns k l).length := by
          omega
        exact h ⟨hne, hle⟩
  · intro h hat
    cases h with
    | inl he => exact hat.1 he
    | inr hlt =>
      have h2 := hat.2
      omega

/-- Reordering the trial list cannot change the
    at-least claim. -/
theorem atLeastThresholdVerdict_perm {p q k : Nat}
    {l₁ l₂ : List BenchScore}
    (h : List.Perm l₁ l₂) :
    atLeastThresholdVerdict p q k l₁
      ↔ atLeastThresholdVerdict p q k l₂ := by
  unfold atLeastThresholdVerdict passingRuns
  rw [h.length_eq, (h.filter _).length_eq]
  constructor
  · intro hat
    exact ⟨fun he => hat.1 (by
      cases l₁ with
      | nil => rfl
      | cons a rest =>
        have hmem : a ∈ l₂ := h.subset (by simp)
        rw [he] at hmem
        simp at hmem), hat.2⟩
  · intro hat
    exact ⟨fun he => hat.1 (by
      cases l₂ with
      | nil => rfl
      | cons a rest =>
        have hmem : a ∈ l₁ := h.symm.subset (by simp)
        rw [he] at hmem
        simp at hmem), hat.2⟩

/-- At-least thresholds of both halves compose:
    neither half's fraction is diluted. -/
theorem atLeastThresholdVerdict_append
    {p q k : Nat} {l₁ l₂ : List BenchScore}
    (h₁ : atLeastThresholdVerdict p q k l₁)
    (h₂ : atLeastThresholdVerdict p q k l₂) :
    atLeastThresholdVerdict p q k (l₁ ++ l₂) := by
  refine ⟨fun he => h₁.1 ?_, ?_⟩
  · cases l₁ with
    | nil => rfl
    | cons a rest => simp at he
  · unfold atLeastThresholdVerdict passingRuns at *
    rw [List.filter_append, List.length_append,
      List.length_append, Nat.mul_add, Nat.mul_add]
    omega

/-- Lowering the floor can only help: the passing
    count grows. -/
theorem atLeastThresholdVerdict_floor_mono
    {p q k₁ k₂ : Nat} {l : List BenchScore}
    (h : atLeastThresholdVerdict p q k₂ l)
    (hk : k₁ ≤ k₂) :
    atLeastThresholdVerdict p q k₁ l := by
  refine ⟨h.1, ?_⟩
  have hmono := passingRuns_length_floor_mono hk l
  have hq : q * (passingRuns k₂ l).length
      ≤ q * (passingRuns k₁ l).length :=
    Nat.mul_le_mul (Nat.le_refl q) hmono
  have h2 := h.2
  omega

theorem cleanAtLeastThresholdVerdict_mono
    {p₁ q₁ p₂ q₂ k : Nat} {l : List BenchScore}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hfrac : p₁ * q₂ ≤ p₂ * q₁)
    (h : cleanAtLeastThresholdVerdict p₂ q₂ k l) :
    cleanAtLeastThresholdVerdict p₁ q₁ k l :=
  ⟨atLeastThresholdVerdict_mono hq₁ hq₂ hfrac h.1,
    h.2⟩

/-- One dirty listed run kills the clean claim,
    however high the fraction met. -/
theorem dirty_member_kills_cleanAtLeast
    {p q k : Nat} {l : List BenchScore}
    {a : BenchScore}
    (ha : a ∈ l) (hd : ¬ runClean a) :
    ¬ cleanAtLeastThresholdVerdict p q k l :=
  fun h => hd (h.2 a ha)

/-- Failure is exact: not clean at-least iff the
    at-least claim fails or some listed run is
    dirty. -/
theorem not_cleanAtLeastThresholdVerdict_iff
    (p q k : Nat) (l : List BenchScore) :
    ¬ cleanAtLeastThresholdVerdict p q k l
      ↔ ¬ atLeastThresholdVerdict p q k l
        ∨ ∃ a ∈ l, ¬ runClean a := by
  constructor
  · intro h
    by_cases hs : atLeastThresholdVerdict p q k l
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

theorem cleanAtLeastThresholdVerdict_perm
    {p q k : Nat} {l₁ l₂ : List BenchScore}
    (h : List.Perm l₁ l₂) :
    cleanAtLeastThresholdVerdict p q k l₁
      ↔ cleanAtLeastThresholdVerdict p q k l₂ := by
  constructor
  · intro hc
    exact ⟨(atLeastThresholdVerdict_perm h).mp hc.1,
      fun a ha => hc.2 a (h.mem_iff.mpr ha)⟩
  · intro hc
    exact ⟨(atLeastThresholdVerdict_perm h).mpr hc.1,
      fun a ha => hc.2 a (h.mem_iff.mp ha)⟩

theorem cleanAtLeastThresholdVerdict_append
    {p q k : Nat} {l₁ l₂ : List BenchScore}
    (h₁ : cleanAtLeastThresholdVerdict p q k l₁)
    (h₂ : cleanAtLeastThresholdVerdict p q k l₂) :
    cleanAtLeastThresholdVerdict p q k (l₁ ++ l₂) :=
  ⟨atLeastThresholdVerdict_append h₁.1 h₂.1,
    fun a ha => by
      cases List.mem_append.mp ha with
      | inl h => exact h₁.2 a h
      | inr h => exact h₂.2 a h⟩

theorem cleanAtLeastThresholdVerdict_floor_mono
    {p q k₁ k₂ : Nat} {l : List BenchScore}
    (h : cleanAtLeastThresholdVerdict p q k₂ l)
    (hk : k₁ ≤ k₂) :
    cleanAtLeastThresholdVerdict p q k₁ l :=
  ⟨atLeastThresholdVerdict_floor_mono h.1 hk, h.2⟩

/-- The one pooled column clean at-least controls:
    aggregate violations are exactly zero. -/
theorem cleanAtLeast_aggregate_violations
    {p q k : Nat} {l : List BenchScore}
    (h : cleanAtLeastThresholdVerdict p q k l) :
    (aggregateList l).violations = 0 := by
  rw [(aggregateList_columns l).2.2.1]
  exact sum_violations_eq_zero_of_all_clean h.2

/-- The boundary, concretely: three passes plus a
    clean stall is clean at-least three-quarters
    at floor 8 but not clean over three-quarters.
    At-least language cannot be quoted as strict. -/
theorem cleanAtLeast34_not_cleanThreshold_concrete :
    cleanAtLeastThresholdVerdict 3 4 8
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
  · refine ⟨⟨by simp, ?_⟩, ?_⟩
    · unfold passingRuns verdictBool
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

/-- A tie is at-least half, never a majority: one
    pass plus a clean stall meets at-least `1 / 2`
    at floor 8 and fails the majority claim. -/
theorem atLeast12_tie_not_majority_concrete :
    atLeastThresholdVerdict 1 2 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨0, 0, 0, 0, 100, 10, 18⟩]
      ∧ ¬ majorityRunsVerdict 8
          [⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩] := by
  constructor
  · refine ⟨by simp, ?_⟩
    unfold passingRuns verdictBool
    decide
  · unfold majorityRunsVerdict passingRuns
      verdictBool
    decide

/-- At-least 100% is attainable where strict 100%
    is not: two passes meet at-least `1 / 1` at
    floor 8, and no batch meets strict `1 / 1`. -/
theorem atLeast11_not_threshold11_concrete :
    atLeastThresholdVerdict 1 1 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩]
      ∧ ¬ thresholdRunsVerdict 1 1 8
          [⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩] := by
  constructor
  · refine ⟨by simp, ?_⟩
    unfold passingRuns verdictBool
    decide
  · exact thresholdRunsVerdict_impossible
      (Nat.le_refl 1)

#print axioms atLeastThresholdVerdict_iff_strict_or_boundary
#print axioms thresholdRunsVerdict_imp_atLeast
#print axioms cleanThreshold_imp_cleanAtLeast
#print axioms atLeastThresholdVerdict_mono
#print axioms atLeastThresholdVerdict_scale_iff
#print axioms atLeastThresholdVerdict_impossible_above
#print axioms atLeastThresholdVerdict_zero_denominator
#print axioms atLeastThresholdVerdict_zero_numerator_iff
#print axioms all_pass_of_passingRuns_length_eq
#print axioms atLeast11_iff_allRunsVerdict
#print axioms allRunsVerdict_imp_atLeast
#print axioms atLeastThresholdVerdict_exists_passing
#print axioms not_atLeastThresholdVerdict_iff
#print axioms atLeastThresholdVerdict_perm
#print axioms atLeastThresholdVerdict_append
#print axioms atLeastThresholdVerdict_floor_mono
#print axioms cleanAtLeastThresholdVerdict_mono
#print axioms dirty_member_kills_cleanAtLeast
#print axioms not_cleanAtLeastThresholdVerdict_iff
#print axioms cleanAtLeastThresholdVerdict_perm
#print axioms cleanAtLeastThresholdVerdict_append
#print axioms cleanAtLeastThresholdVerdict_floor_mono
#print axioms cleanAtLeast_aggregate_violations
#print axioms cleanAtLeast34_not_cleanThreshold_concrete
#print axioms atLeast12_tie_not_majority_concrete
#print axioms atLeast11_not_threshold11_concrete
