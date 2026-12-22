import PairedFractionGate

/-! Phase 218: Paired strict fraction gate — the
strict comparative claim Phase 217 left undefined.

Phase 217 defined the at-least comparative fraction:
at least `p / q` of listed trials are held-out
passes strictly beating their baselines, hygiene
clauses kept over the whole batch. Real benchmark
language also says "over `p / q` beat the baseline"
— a strict majority of trials winning, more than
three-quarters winning. Phase 216 showed for
system runs that at-least and strict differ exactly
on the boundary, and that strict 100% is
unattainable while at-least 100% is the per-run
claim. None of that was proved for the comparative
claim, so "over three-quarters beat the baseline"
could be quoted from an at-least three-quarters
result sitting exactly on the boundary.

Phase 218 defines `pairedStrictFractionVerdict p q
k tuning heldout trials` with the same hygiene
clauses as Phase 217 (non-empty, disjoint
tuning/held-out, no accepted task reused anywhere,
every system run clean) and a winning sublist of
length strictly over the fraction `p / q` of the
batch, cross-multiplied. It also defines the exact
boundary claim `pairedFractionBoundary`, the same
shape with equality.

What is proved. The boundary between the two
comparative claims is exact: at-least holds iff
strict holds or the batch sits exactly on the
fraction (`pairedFraction_iff_strict_or_boundary`),
so an at-least result is a strict result only off
the boundary. Strict implies at-least at the same
fraction, and an at-least result at a strictly
higher fraction implies strict at the lower one
(`pairedFraction_imp_pairedStrict_of_lt`) — the
only sound upgrade path, and it costs fraction.
Strict fractions are ordered by their fraction
(`pairedStrictFractionVerdict_mono`), invariant
under positive rescaling, and a paired result
meets strict at every fraction below 100%
(`paired_imp_pairedStrict`). At or above 100%
strict is unattainable
(`pairedStrictFractionVerdict_impossible_at_or_above`):
"over 100% of trials beat the baseline" is not a
claim any batch can meet, paired or not, and a
zero denominator is unattainable at every
numerator. Unlike at-least zero, strict zero is
not vacuous: `pairedStrictFraction_zero_numerator_iff`
says it is exactly the hygiene clauses plus an
actual winning trial. Every strict claim, at any
numerator, is witnessed by a winning trial
(`pairedStrictFraction_exists_winning`). Lowering
the floor can only help; one dirty system run, one
overlap, or one reused task kills strict at every
fraction; and strict comparative implies strict
system-only over the same batch
(`pairedStrict_imp_cleanThreshold_systemRuns`).

Honest limits, proved concretely. The Phase 217
batch of three winning trials plus a clean stall
meets strict one-half but is not a paired result
(`pairedStrict12_not_paired_concrete`): strict
fraction language still tolerates a non-winning
minority. And a single winning trial is a paired
result meeting at-least 100% while strict 100%
remains impossible for it
(`paired_not_pairedStrict11_concrete`), so strict
language can never be quoted at 100%. A complete
trial list, same sealed tasks per pairing, one
honest spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost,
margin, or superiority claim is made. -/

/-- Strictly over the fraction `p / q` of listed
    trials are held-out passes strictly beating
    their baselines, with the Phase 217 hygiene
    clauses kept over the whole batch. -/
def pairedStrictFractionVerdict (p q k : Nat)
    (tuning heldout : List Nat)
    (trials : List Trial) : Prop :=
  trials ≠ []
  ∧ disjointTasks tuning heldout
  ∧ (trials.flatMap Trial.acceptedTasks).Nodup
  ∧ (∀ tr ∈ trials, runClean tr.system)
  ∧ ∃ wins : List Trial,
      List.Sublist wins trials
      ∧ p * trials.length < q * wins.length
      ∧ ∀ tr ∈ wins,
          heldoutVerdict k tuning heldout
            tr.acceptedTasks tr.system
          ∧ strictlyBeats tr.system tr.baseline

/-- Exactly on the fraction `p / q`: the Phase 217
    shape with equality in place of the at-least
    inequality. This is the whole gap between the
    at-least and strict comparative claims. -/
def pairedFractionBoundary (p q k : Nat)
    (tuning heldout : List Nat)
    (trials : List Trial) : Prop :=
  trials ≠ []
  ∧ disjointTasks tuning heldout
  ∧ (trials.flatMap Trial.acceptedTasks).Nodup
  ∧ (∀ tr ∈ trials, runClean tr.system)
  ∧ ∃ wins : List Trial,
      List.Sublist wins trials
      ∧ p * trials.length = q * wins.length
      ∧ ∀ tr ∈ wins,
          heldoutVerdict k tuning heldout
            tr.acceptedTasks tr.system
          ∧ strictlyBeats tr.system tr.baseline

/-- Strict implies at-least at the same fraction:
    over `p / q` winning is at least `p / q`
    winning. The converse needs the boundary
    excluded, below. -/
theorem pairedStrict_imp_pairedFraction
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedStrictFractionVerdict p q k tuning
      heldout trials) :
    pairedFractionVerdict p q k tuning heldout
      trials := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, wins,
    hsub, Nat.le_of_lt hlen, hwin⟩

/-- The boundary between the comparative claims is
    exact: at-least `p / q` holds iff strict
    `p / q` holds or the batch sits exactly on the
    fraction. An at-least result quoted as "over"
    is sound only off the boundary. -/
theorem pairedFraction_iff_strict_or_boundary
    (p q k : Nat) (tuning heldout : List Nat)
    (trials : List Trial) :
    pairedFractionVerdict p q k tuning heldout trials
      ↔ pairedStrictFractionVerdict p q k tuning
          heldout trials
        ∨ pairedFractionBoundary p q k tuning
          heldout trials := by
  constructor
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    by_cases hlt :
        p * trials.length < q * wins.length
    · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        wins, hsub, hlt, hwin⟩
    · exact Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        wins, hsub, by omega, hwin⟩
  · intro h
    cases h with
    | inl hs => exact pairedStrict_imp_pairedFraction hs
    | inr hb =>
      obtain ⟨wins, hsub, hlen, hwin⟩ := hb.2.2.2.2
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
        wins, hsub, Nat.le_of_eq hlen, hwin⟩

/-- The only sound upgrade from at-least to strict
    costs fraction: at-least at a strictly higher
    fraction implies strict at the lower one. -/
theorem pairedFraction_imp_pairedStrict_of_lt
    {p₁ q₁ p₂ q₂ k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (hq₂ : 0 < q₂)
    (hfrac : p₁ * q₂ < p₂ * q₁)
    (h : pairedFractionVerdict p₂ q₂ k tuning
      heldout trials) :
    pairedStrictFractionVerdict p₁ q₁ k tuning
      heldout trials := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, wins,
    hsub, ?_, hwin⟩
  have hpos : 0 < trials.length := by
    cases trials with
    | nil => exact absurd rfl h.1
    | cons a rest => simp
  have key : q₂ * (p₁ * trials.length)
      < q₂ * (q₁ * wins.length) := by
    calc q₂ * (p₁ * trials.length)
        = (p₁ * q₂) * trials.length := by ac_rfl
      _ < (p₂ * q₁) * trials.length :=
          (Nat.mul_lt_mul_right hpos).mpr hfrac
      _ = q₁ * (p₂ * trials.length) := by ac_rfl
      _ ≤ q₁ * (q₂ * wins.length) :=
          Nat.mul_le_mul (Nat.le_refl q₁) hlen
      _ = q₂ * (q₁ * wins.length) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left key

/-- Strict comparative fractions are ordered by
    their fraction: over a higher fraction is over
    every lower one. -/
theorem pairedStrictFractionVerdict_mono
    {p₁ q₁ p₂ q₂ k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (hq₁ : 0 < q₁) (_hq₂ : 0 < q₂)
    (hfrac : p₁ * q₂ ≤ p₂ * q₁)
    (h : pairedStrictFractionVerdict p₂ q₂ k tuning
      heldout trials) :
    pairedStrictFractionVerdict p₁ q₁ k tuning
      heldout trials := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, wins,
    hsub, ?_, hwin⟩
  have key : q₂ * (p₁ * trials.length)
      < q₂ * (q₁ * wins.length) := by
    calc q₂ * (p₁ * trials.length)
        = (p₁ * q₂) * trials.length := by ac_rfl
      _ ≤ (p₂ * q₁) * trials.length :=
          Nat.mul_le_mul hfrac (Nat.le_refl _)
      _ = q₁ * (p₂ * trials.length) := by ac_rfl
      _ < q₁ * (q₂ * wins.length) :=
          (Nat.mul_lt_mul_left hq₁).mpr hlen
      _ = q₂ * (q₁ * wins.length) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left key

/-- Rescaling numerator and denominator by a
    positive factor changes nothing: over `6 / 8`
    and over `3 / 4` are the same claim, exactly. -/
theorem pairedStrictFractionVerdict_scale_iff
    {c p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hc : 0 < c) :
    pairedStrictFractionVerdict (c * p) (c * q) k
        tuning heldout trials
      ↔ pairedStrictFractionVerdict p q k tuning
        heldout trials := by
  constructor
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, wins,
      hsub, ?_, hwin⟩
    have h2 : c * (p * trials.length)
        < c * (q * wins.length) := by
      calc c * (p * trials.length)
          = (c * p) * trials.length := by ac_rfl
        _ < (c * q) * wins.length := hlen
        _ = c * (q * wins.length) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left h2
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, wins,
      hsub, ?_, hwin⟩
    calc (c * p) * trials.length
        = c * (p * trials.length) := by ac_rfl
      _ < c * (q * wins.length) :=
          (Nat.mul_lt_mul_left hc).mpr hlen
      _ = (c * q) * wins.length := by ac_rfl

/-- A paired result meets strict at every fraction
    below 100%: every trial wins, so the whole
    batch is strictly over any proper fraction of
    itself. -/
theorem paired_imp_pairedStrict
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hpq : p < q)
    (h : pairedVerdict k tuning heldout trials) :
    pairedStrictFractionVerdict p q k tuning
      heldout trials := by
  refine ⟨h.1, h.2.1, h.2.2.2, ?_, trials,
    List.Sublist.refl trials, ?_, h.2.2.1⟩
  · intro tr hm
    have hv := (h.2.2.1 tr hm).1.1
    exact ⟨hv.2.1, hv.2.2.2.2⟩
  · have hpos : 0 < trials.length := by
      cases trials with
      | nil => exact absurd rfl h.1
      | cons a rest => simp
    exact (Nat.mul_lt_mul_right hpos).mpr hpq

/-- Strict at or above 100% is unattainable: no
    batch wins strictly more trials than it lists.
    "Over 100% beat the baseline" is never a
    quotable claim, however clean the batch. -/
theorem pairedStrictFractionVerdict_impossible_at_or_above
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hpq : q ≤ p) :
    ¬ pairedStrictFractionVerdict p q k tuning
      heldout trials := by
  intro h
  obtain ⟨wins, hsub, hlen, -⟩ := h.2.2.2.2
  have hpos : 0 < trials.length := by
    cases trials with
    | nil => exact absurd rfl h.1
    | cons a rest => simp
  have h1 : q * wins.length ≤ q * trials.length :=
    Nat.mul_le_mul (Nat.le_refl q) hsub.length_le
  have h2 : q * trials.length
      ≤ p * trials.length :=
    Nat.mul_le_mul hpq (Nat.le_refl _)
  omega

/-- A zero denominator is unattainable at every
    numerator, zero included: strict `p / 0` asks
    for a positive count below zero. -/
theorem pairedStrictFractionVerdict_zero_denominator
    {p k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} :
    ¬ pairedStrictFractionVerdict p 0 k tuning
      heldout trials := by
  intro h
  obtain ⟨wins, -, hlen, -⟩ := h.2.2.2.2
  simp at hlen

/-- A singleton of a listed trial is a sublist of
    the batch. -/
theorem singleton_sublist_of_mem {tr : Trial}
    {trials : List Trial} (hm : tr ∈ trials) :
    List.Sublist [tr] trials := by
  induction trials with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | htail
    · exact List.Sublist.cons_cons tr
        (List.nil_sublist rest)
    · exact List.Sublist.cons a (ih htail)

/-- Unlike at-least zero, strict zero is not
    vacuous: over `0 / q` (positive `q`) is exactly
    the hygiene clauses plus an actual winning
    trial. -/
theorem pairedStrictFraction_zero_numerator_iff
    {q k : Nat} (hq : 0 < q)
    (tuning heldout : List Nat)
    (trials : List Trial) :
    pairedStrictFractionVerdict 0 q k tuning
        heldout trials
      ↔ trials ≠ []
        ∧ disjointTasks tuning heldout
        ∧ (trials.flatMap
            Trial.acceptedTasks).Nodup
        ∧ (∀ tr ∈ trials, runClean tr.system)
        ∧ ∃ tr ∈ trials,
            heldoutVerdict k tuning heldout
              tr.acceptedTasks tr.system
            ∧ strictlyBeats tr.system tr.baseline := by
  constructor
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    have hwpos : 0 < wins.length := by
      by_cases hz : 0 < wins.length
      · exact hz
      · exfalso
        have hzero : wins.length = 0 := by omega
        rw [hzero] at hlen
        simp at hlen
    cases wins with
    | nil => simp at hwpos
    | cons tr rest =>
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, tr,
        hsub.subset (by simp), hwin tr (by simp)⟩
  · intro h
    obtain ⟨tr, hm, hwin⟩ := h.2.2.2.2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, [tr],
      singleton_sublist_of_mem hm, ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil,
        Nat.zero_mul, Nat.zero_add, Nat.mul_one]
      exact hq
    · intro a ha
      simp at ha
      rw [ha]
      exact hwin

/-- Every strict comparative claim is witnessed,
    at any numerator including zero: some listed
    trial actually is a held-out pass strictly
    beating its baseline. -/
theorem pairedStrictFraction_exists_winning
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedStrictFractionVerdict p q k tuning
      heldout trials) :
    ∃ tr ∈ trials,
      heldoutVerdict k tuning heldout
        tr.acceptedTasks tr.system
      ∧ strictlyBeats tr.system tr.baseline := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  have hwpos : 0 < wins.length := by
    by_cases hz : 0 < wins.length
    · exact hz
    · exfalso
      have hzero : wins.length = 0 := by omega
      rw [hzero] at hlen
      simp at hlen
  cases wins with
  | nil => simp at hwpos
  | cons tr rest =>
    exact ⟨tr, hsub.subset (by simp),
      hwin tr (by simp)⟩

/-- Lowering the floor can only help: strict met
    at a higher floor is met at every lower one,
    hygiene clauses unchanged. -/
theorem pairedStrictFractionVerdict_floor_mono
    {p q k₁ k₂ : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hk : k₁ ≤ k₂)
    (h : pairedStrictFractionVerdict p q k₂ tuning
      heldout trials) :
    pairedStrictFractionVerdict p q k₁ tuning
      heldout trials := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, wins,
    hsub, hlen, ?_⟩
  intro tr hm
  have hw := hwin tr hm
  refine ⟨⟨verdict_floor_monotone k₁ k₂ hk tr.system
    hw.1.1, hw.1.2.1, hw.1.2.2.1, hw.1.2.2.2.1,
    hw.1.2.2.2.2⟩, hw.2⟩

/-- One dirty system run kills strict at every
    fraction: dirt cannot hide in the non-winning
    minority. -/
theorem dirty_system_kills_pairedStrictFraction
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} {tr : Trial}
    (hm : tr ∈ trials)
    (hd : ¬ runClean tr.system) :
    ¬ pairedStrictFractionVerdict p q k tuning
      heldout trials :=
  fun h => dirty_system_kills_pairedFraction hm hd
    (pairedStrict_imp_pairedFraction h)

/-- Tuning/held-out overlap kills strict exactly
    as it killed the paired claim. -/
theorem overlap_kills_pairedStrictFraction
    {p q k t : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (ht : t ∈ tuning) (hh : t ∈ heldout) :
    ¬ pairedStrictFractionVerdict p q k tuning
      heldout trials :=
  fun h => overlap_kills_pairedFraction ht hh
    (pairedStrict_imp_pairedFraction h)

/-- One reused accepted task anywhere kills
    strict: reuse cannot hide in a losing trial. -/
theorem reused_tasks_kill_pairedStrictFraction
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (hd : ¬ (trials.flatMap
      Trial.acceptedTasks).Nodup) :
    ¬ pairedStrictFractionVerdict p q k tuning
      heldout trials :=
  fun h => reused_tasks_kill_pairedFraction hd
    (pairedStrict_imp_pairedFraction h)

/-- Strict comparative implies strict system-only
    over the same batch: winning trials pass, so
    the passing count is at least the winning
    count, with every system run clean. -/
theorem pairedStrict_imp_cleanThreshold_systemRuns
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedStrictFractionVerdict p q k tuning
      heldout trials) :
    cleanThresholdVerdict p q k
      (systemRuns trials) := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  have hcount : wins.length
      ≤ (passingRuns k (systemRuns trials)).length := by
    have hmap : List.Sublist (wins.map Trial.system)
        (systemRuns trials) :=
      hsub.map Trial.system
    have hfilter : List.Sublist
        ((wins.map Trial.system).filter
          (verdictBool k))
        ((systemRuns trials).filter
          (verdictBool k)) :=
      hmap.filter (verdictBool k)
    have hself : (wins.map Trial.system).filter
        (verdictBool k) = wins.map Trial.system := by
      rw [List.filter_eq_self]
      intro a ha
      obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp ha
      exact (verdictBool_iff k tr.system).mpr
        (hwin tr htr).1.1
    rw [hself] at hfilter
    have := hfilter.length_le
    simp [passingRuns] at this ⊢
    exact this
  refine ⟨?_, ?_⟩
  · unfold thresholdRunsVerdict
    calc p * (systemRuns trials).length
        = p * trials.length := by
          simp [systemRuns]
      _ < q * wins.length := hlen
      _ ≤ q * (passingRuns k
            (systemRuns trials)).length :=
          Nat.mul_le_mul (Nat.le_refl q) hcount
  · intro a ha
    obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp ha
    exact h.2.2.2.1 tr htr

/-- Honest limit, concretely: the Phase 217 batch
    of three winning trials plus a clean stall
    meets strict one-half — a strict majority of
    trials beat the baseline — but is not a paired
    result. Strict fraction language still
    tolerates a non-winning minority. -/
theorem pairedStrict12_not_paired_concrete :
    pairedStrictFractionVerdict 1 2 8 [100]
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
         14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩,
         ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [9, 10, 11, 12, 13, 14, 15, 16]⟩,
         ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [17, 18, 19, 20, 21, 22, 23, 24]⟩,
         ⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
          ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩]
      ∧ ¬ pairedVerdict 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
           14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
          [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩,
           ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [9, 10, 11, 12, 13, 14, 15, 16]⟩,
           ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [17, 18, 19, 20, 21, 22, 23, 24]⟩,
           ⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
            ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩] :=
  ⟨pairedFraction_imp_pairedStrict_of_lt (by decide)
      (by decide)
      pairedFraction34_not_paired_concrete.1,
    pairedFraction34_not_paired_concrete.2⟩

/-- Honest limit, concretely: a single winning
    trial is a paired result, meeting at-least
    100%, while strict 100% remains impossible for
    it. Strict language can never be quoted at
    100%. -/
theorem paired_not_pairedStrict11_concrete :
    pairedVerdict 8 [100] [1, 2, 3, 4, 5, 6, 7, 8]
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩]
      ∧ ¬ pairedStrictFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩] := by
  refine ⟨⟨by simp, ?_, ?_, by decide⟩,
    pairedStrictFractionVerdict_impossible_at_or_above
      (Nat.le_refl 1)⟩
  · intro t ht
    simp at ht
    rw [ht]
    decide
  · intro tr hm
    simp at hm
    rw [hm]
    refine ⟨⟨⟨by decide, rfl, by decide, by decide,
      by decide⟩, ?_, by decide, by decide, rfl⟩,
      ⟨⟨rfl, rfl, by decide, by decide, by decide,
        by decide, by decide⟩,
        Or.inl (by decide)⟩⟩
    intro t ht
    simp at ht
    rw [ht]
    decide

#print axioms pairedStrict_imp_pairedFraction
#print axioms pairedFraction_iff_strict_or_boundary
#print axioms pairedFraction_imp_pairedStrict_of_lt
#print axioms pairedStrictFractionVerdict_mono
#print axioms pairedStrictFractionVerdict_scale_iff
#print axioms paired_imp_pairedStrict
#print axioms pairedStrictFractionVerdict_impossible_at_or_above
#print axioms pairedStrictFractionVerdict_zero_denominator
#print axioms singleton_sublist_of_mem
#print axioms pairedStrictFraction_zero_numerator_iff
#print axioms pairedStrictFraction_exists_winning
#print axioms pairedStrictFractionVerdict_floor_mono
#print axioms dirty_system_kills_pairedStrictFraction
#print axioms overlap_kills_pairedStrictFraction
#print axioms reused_tasks_kill_pairedStrictFraction
#print axioms pairedStrict_imp_cleanThreshold_systemRuns
#print axioms pairedStrict12_not_paired_concrete
#print axioms paired_not_pairedStrict11_concrete
