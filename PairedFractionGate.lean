import AtLeastThresholdGate
import PairedTrialGate

/-! Phase 217: Paired fraction gate — the bridge
between the Phase 130 paired claim and the Phase
212-216 fraction language, which were never
connected.

Phase 130 defined the quotable comparative claim
`pairedVerdict`: EVERY listed trial is a held-out
pass strictly beating its baseline, no accepted
task reused. Phases 212-216 then built fraction
language over system runs alone — majority,
supermajority, strict and at-least thresholds of
`passingRuns`. Two quotations were left unguarded.
First, a paired result could be reported in
fraction language ("at least three-quarters of
trials beat the baseline") with nothing stating
what that weaker claim keeps or drops. Second, a
system-only fraction ("at least 90% of runs
passed") could be quoted as if it were comparative,
when it says nothing about any baseline at all.

Phase 217 defines the comparative fraction claim
directly. `pairedFractionVerdict p q k tuning
heldout trials`: the trial list is non-empty,
tuning is disjoint from held-out, no accepted task
is reused across ALL listed trials (not only the
winning ones — reuse cannot hide in the losing
minority), every listed system run is clean (no
dirty minority), and some sublist `wins` of the
trials, of length at least the fraction `p / q` of
the batch cross-multiplied, consists entirely of
trials that are held-out passes strictly beating
their baselines. The sublist formulation counts
trials with multiplicity, so listing the same
winning trial twice cannot double-count one win
unless it was genuinely run twice.

What is proved. The ladder tops out exactly at the
paired claim: `pairedFractionVerdict 1 1` is
`pairedVerdict` itself
(`pairedFraction11_iff_paired`), and a paired
result meets every fraction up to 100%
(`paired_imp_pairedFraction`). Fractions are
ordered by their fraction
(`pairedFractionVerdict_mono`), invariant under
positive rescaling (`pairedFractionVerdict_scale_iff`),
above 100% and a zero denominator with positive
numerator are unattainable, "at least 0" is exactly
the hygiene clauses with no win required — a vacuous
comparative claim, fenced as one
(`pairedFraction_zero_numerator_iff`) — and a
positive fraction is witnessed by an actual winning
trial (`pairedFraction_exists_winning`). Lowering
the floor can only help. One dirty system run, one
tuning/held-out overlap, or one reused accepted
task kills the claim at every fraction, however
many trials win. And the comparative fraction
implies the system-only clean fraction over the
same batch (`pairedFraction_imp_cleanAtLeast_systemRuns`):
winning trials pass, so the passing count is at
least the winning count, with every system run
clean — comparative language may be quoted as
system language, never the reverse.

Honest limits, proved concretely. Three winning
trials plus one clean stall meet paired
three-quarters but are not a paired result
(`pairedFraction34_not_paired_concrete`): fraction
language tolerates a non-winning minority the
paired claim forbids. And a system run passing
cleanly at at-least 100% while its baseline is
stronger meets no positive paired fraction at all
(`cleanAtLeast11_not_pairedFraction_concrete`):
system-only fraction language certifies nothing
comparative. Bookkeeping over labels and score
records: a complete trial list, same sealed tasks
per pairing, one honest spend unit, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim is
made. -/

/-- At least the fraction `p / q` of listed trials
    are held-out passes strictly beating their
    baselines, with the Phase 130 hygiene clauses
    kept over the whole batch: non-empty, disjoint
    tuning/held-out, no accepted task reused
    anywhere, every system run clean. The winning
    trials form a sublist, so wins are counted with
    multiplicity and cannot be double-counted. -/
def pairedFractionVerdict (p q k : Nat)
    (tuning heldout : List Nat)
    (trials : List Trial) : Prop :=
  trials ≠ []
  ∧ disjointTasks tuning heldout
  ∧ (trials.flatMap Trial.acceptedTasks).Nodup
  ∧ (∀ tr ∈ trials, runClean tr.system)
  ∧ ∃ wins : List Trial,
      List.Sublist wins trials
      ∧ p * trials.length ≤ q * wins.length
      ∧ ∀ tr ∈ wins,
          heldoutVerdict k tuning heldout
            tr.acceptedTasks tr.system
          ∧ strictlyBeats tr.system tr.baseline

/-- The paired claim meets every fraction up to
    and including 100%: every trial wins, so the
    whole batch is its own winning sublist. -/
theorem paired_imp_pairedFraction
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hpq : p ≤ q)
    (h : pairedVerdict k tuning heldout trials) :
    pairedFractionVerdict p q k tuning heldout
      trials := by
  refine ⟨h.1, h.2.1, h.2.2.2, ?_, trials,
    List.Sublist.refl trials,
    Nat.mul_le_mul hpq (Nat.le_refl _), h.2.2.1⟩
  intro tr hm
  have hv := (h.2.2.1 tr hm).1.1
  exact ⟨hv.2.1, hv.2.2.2.2⟩

/-- At 100% the comparative fraction claim IS the
    paired claim: a winning sublist as long as the
    batch is the batch. This is where the fraction
    ladder tops out. -/
theorem pairedFraction11_iff_paired
    (k : Nat) (tuning heldout : List Nat)
    (trials : List Trial) :
    pairedFractionVerdict 1 1 k tuning heldout trials
      ↔ pairedVerdict k tuning heldout trials := by
  constructor
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    simp at hlen
    have hwins : wins = trials :=
      hsub.eq_of_length_le hlen
    refine ⟨h.1, h.2.1, ?_, h.2.2.1⟩
    intro tr hm
    exact hwin tr (hwins ▸ hm)
  · intro h
    exact paired_imp_pairedFraction (Nat.le_refl 1) h

/-- Comparative fractions are ordered by their
    fraction: meeting a higher fraction meets
    every lower one. Fraction language cannot be
    upgraded, comparative or not. -/
theorem pairedFractionVerdict_mono
    {p₁ q₁ p₂ q₂ k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (_hq₁ : 0 < q₁) (_hq₂ : 0 < q₂)
    (hfrac : p₁ * q₂ ≤ p₂ * q₁)
    (h : pairedFractionVerdict p₂ q₂ k tuning
      heldout trials) :
    pairedFractionVerdict p₁ q₁ k tuning heldout
      trials := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, wins,
    hsub, ?_, hwin⟩
  have key : q₂ * (p₁ * trials.length)
      ≤ q₂ * (q₁ * wins.length) := by
    calc q₂ * (p₁ * trials.length)
        = (p₁ * q₂) * trials.length := by ac_rfl
      _ ≤ (p₂ * q₁) * trials.length :=
          Nat.mul_le_mul hfrac (Nat.le_refl _)
      _ = q₁ * (p₂ * trials.length) := by ac_rfl
      _ ≤ q₁ * (q₂ * wins.length) :=
          Nat.mul_le_mul (Nat.le_refl q₁) hlen
      _ = q₂ * (q₁ * wins.length) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left key _hq₂

/-- Rescaling numerator and denominator by a
    positive factor changes nothing: paired
    `6 / 8` and paired `3 / 4` are the same claim,
    exactly. -/
theorem pairedFractionVerdict_scale_iff
    {c p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hc : 0 < c) :
    pairedFractionVerdict (c * p) (c * q) k tuning
        heldout trials
      ↔ pairedFractionVerdict p q k tuning heldout
        trials := by
  constructor
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, wins,
      hsub, ?_, hwin⟩
    have h2 : c * (p * trials.length)
        ≤ c * (q * wins.length) := by
      calc c * (p * trials.length)
          = (c * p) * trials.length := by ac_rfl
        _ ≤ (c * q) * wins.length := hlen
        _ = c * (q * wins.length) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h2 hc
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, wins,
      hsub, ?_, hwin⟩
    calc (c * p) * trials.length
        = c * (p * trials.length) := by ac_rfl
      _ ≤ c * (q * wins.length) :=
          Nat.mul_le_mul (Nat.le_refl c) hlen
      _ = (c * q) * wins.length := by ac_rfl

/-- Above 100% is unattainable: no batch wins
    more trials than it lists, however clean. -/
theorem pairedFractionVerdict_impossible_above
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hpq : q < p) :
    ¬ pairedFractionVerdict p q k tuning heldout
      trials := by
  intro h
  obtain ⟨wins, hsub, hlen, -⟩ := h.2.2.2.2
  have hpos : 0 < trials.length := by
    cases trials with
    | nil => exact absurd rfl h.1
    | cons a rest => simp
  have h1 : q * wins.length ≤ q * trials.length :=
    Nat.mul_le_mul (Nat.le_refl q) hsub.length_le
  have h2 : q * trials.length
      < p * trials.length :=
    (Nat.mul_lt_mul_right hpos).mpr hpq
  omega

/-- A zero denominator with a positive numerator
    is unattainable: paired `p / 0` is not a claim
    any batch can meet. -/
theorem pairedFractionVerdict_zero_denominator
    {p k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hp : 0 < p) :
    ¬ pairedFractionVerdict p 0 k tuning heldout
      trials := by
  intro h
  obtain ⟨wins, -, hlen, -⟩ := h.2.2.2.2
  simp at hlen
  have hpos : 0 < trials.length := by
    cases trials with
    | nil => exact absurd rfl h.1
    | cons a rest => simp
  have h3 : 0 < p * trials.length :=
    Nat.mul_pos hp hpos
  omega

/-- "At least 0 of trials beat the baseline" is
    exactly the hygiene clauses: non-empty,
    disjoint, no reuse, all system runs clean, and
    no win required. A vacuous comparative claim,
    fenced as one. -/
theorem pairedFraction_zero_numerator_iff
    (q k : Nat) (tuning heldout : List Nat)
    (trials : List Trial) :
    pairedFractionVerdict 0 q k tuning heldout trials
      ↔ trials ≠ []
        ∧ disjointTasks tuning heldout
        ∧ (trials.flatMap
            Trial.acceptedTasks).Nodup
        ∧ ∀ tr ∈ trials, runClean tr.system := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, [],
      List.nil_sublist trials, by simp, ?_⟩
    intro tr hm
    simp at hm

/-- A positive comparative fraction is witnessed:
    some listed trial actually is a held-out pass
    strictly beating its baseline. Only the
    vacuous zero-numerator claim can hold with no
    win at all. -/
theorem pairedFraction_exists_winning
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hp : 0 < p)
    (h : pairedFractionVerdict p q k tuning heldout
      trials) :
    ∃ tr ∈ trials,
      heldoutVerdict k tuning heldout
        tr.acceptedTasks tr.system
      ∧ strictlyBeats tr.system tr.baseline := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  have hpos : 0 < trials.length := by
    cases trials with
    | nil => exact absurd rfl h.1
    | cons a rest => simp
  have hwpos : 0 < wins.length := by
    by_cases hz : 0 < wins.length
    · exact hz
    · exfalso
      have hzero : wins.length = 0 := by omega
      rw [hzero] at hlen
      simp at hlen
      have h3 : 0 < p * trials.length :=
        Nat.mul_pos hp hpos
      omega
  cases wins with
  | nil => simp at hwpos
  | cons tr rest =>
    exact ⟨tr, hsub.subset (by simp),
      hwin tr (by simp)⟩

/-- Lowering the floor can only help: a comparative
    fraction met at a higher floor is met at every
    lower one, hygiene clauses unchanged. -/
theorem pairedFractionVerdict_floor_mono
    {p q k₁ k₂ : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hk : k₁ ≤ k₂)
    (h : pairedFractionVerdict p q k₂ tuning
      heldout trials) :
    pairedFractionVerdict p q k₁ tuning heldout
      trials := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, wins,
    hsub, hlen, ?_⟩
  intro tr hm
  have hw := hwin tr hm
  refine ⟨⟨verdict_floor_monotone k₁ k₂ hk tr.system
    hw.1.1, hw.1.2.1, hw.1.2.2.1, hw.1.2.2.2.1,
    hw.1.2.2.2.2⟩, hw.2⟩

/-- One dirty system run kills the comparative
    fraction at every level: dirt cannot hide in
    the non-winning minority. -/
theorem dirty_system_kills_pairedFraction
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} {tr : Trial}
    (hm : tr ∈ trials)
    (hd : ¬ runClean tr.system) :
    ¬ pairedFractionVerdict p q k tuning heldout
      trials :=
  fun h => hd (h.2.2.2.1 tr hm)

/-- Tuning/held-out overlap kills the comparative
    fraction exactly as it killed the paired claim. -/
theorem overlap_kills_pairedFraction
    {p q k t : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (ht : t ∈ tuning) (hh : t ∈ heldout) :
    ¬ pairedFractionVerdict p q k tuning heldout
      trials :=
  fun h => h.2.1 t ht hh

/-- One reused accepted task anywhere in the batch
    kills the comparative fraction: reuse cannot
    hide in a losing trial either. -/
theorem reused_tasks_kill_pairedFraction
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (hd : ¬ (trials.flatMap
      Trial.acceptedTasks).Nodup) :
    ¬ pairedFractionVerdict p q k tuning heldout
      trials :=
  fun h => hd h.2.2.1

/-- The comparative fraction implies the
    system-only clean fraction over the same
    batch: winning trials pass their own verdicts,
    so the passing count is at least the winning
    count, and every system run is clean.
    Comparative language may be quoted as system
    language; the converse is false, concretely,
    below. -/
theorem pairedFraction_imp_cleanAtLeast_systemRuns
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedFractionVerdict p q k tuning heldout
      trials) :
    cleanAtLeastThresholdVerdict p q k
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
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hempty
    apply h.1
    cases trials with
    | nil => rfl
    | cons a rest =>
      simp [systemRuns] at hempty
  · calc p * (systemRuns trials).length
        = p * trials.length := by
          simp [systemRuns]
      _ ≤ q * wins.length := hlen
      _ ≤ q * (passingRuns k
            (systemRuns trials)).length :=
          Nat.mul_le_mul (Nat.le_refl q) hcount
  · intro a ha
    obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp ha
    exact h.2.2.2.1 tr htr

/-- A paired result quoted in system-only language:
    clean at-least at every fraction up to 100%,
    via the comparative fraction. -/
theorem paired_imp_cleanAtLeast_systemRuns
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hpq : p ≤ q)
    (h : pairedVerdict k tuning heldout trials) :
    cleanAtLeastThresholdVerdict p q k
      (systemRuns trials) :=
  pairedFraction_imp_cleanAtLeast_systemRuns
    (paired_imp_pairedFraction hpq h)

/-- A paired result quoted in strict system-only
    language: clean strict threshold at every
    fraction below 100%. Strict 100% itself stays
    impossible, paired or not. -/
theorem paired_imp_cleanThreshold_systemRuns
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial} (hpq : p < q)
    (h : pairedVerdict k tuning heldout trials) :
    cleanThresholdVerdict p q k
      (systemRuns trials) := by
  have hall := paired_allRuns h
  refine ⟨allRunsVerdict_imp_thresholdRunsVerdict
    hpq hall, ?_⟩
  intro a ha
  obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp ha
  have hv := (h.2.2.1 tr htr).1.1
  exact ⟨hv.2.1, hv.2.2.2.2⟩

/-- Honest limit, concretely: three winning trials
    plus one clean stall meet paired three-quarters
    but are not a paired result. Fraction language
    tolerates a non-winning minority the paired
    claim forbids, so it must never be quoted as
    "beat the baseline" without its fraction. -/
theorem pairedFraction34_not_paired_concrete :
    pairedFractionVerdict 3 4 8 [100]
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
            ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩] := by
  constructor
  · refine ⟨by simp, by intro t ht; simp at ht; rw [ht]; decide, by decide, ?_,
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
        ⟨7, 8, 0, 8, 100, 10, 18⟩,
        [1, 2, 3, 4, 5, 6, 7, 8]⟩,
       ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
        ⟨7, 8, 0, 8, 100, 10, 18⟩,
        [9, 10, 11, 12, 13, 14, 15, 16]⟩,
       ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
        ⟨7, 8, 0, 8, 100, 10, 18⟩,
        [17, 18, 19, 20, 21, 22, 23, 24]⟩],
      by decide, by decide, ?_⟩
    · intro tr hm
      simp at hm
      rcases hm with rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by decide⟩
    · intro tr hm
      simp at hm
      rcases hm with rfl | rfl | rfl <;>
        refine ⟨⟨⟨by decide, rfl, by decide, by decide,
          by decide⟩, by intro t ht; simp at ht; rw [ht]; decide, by decide, by decide,
          rfl⟩, ⟨⟨rfl, rfl, by decide, by decide,
          by decide, by decide, by decide⟩,
          Or.inl (by decide)⟩⟩
  · intro h
    have hm := h.2.2.1
      ⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
        ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩ (by simp)
    have hv := hm.1.1
    simp [benchVerdict] at hv

/-- Honest limit, concretely: a system run passing
    cleanly at at-least 100% while its baseline is
    stronger meets no paired fraction with a
    positive numerator at denominator 1.
    System-only fraction language certifies nothing
    comparative. -/
theorem cleanAtLeast11_not_pairedFraction_concrete :
    cleanAtLeastThresholdVerdict 1 1 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩]
      ∧ ¬ pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨9, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩] := by
  constructor
  · refine ⟨⟨by simp, ?_⟩, ?_⟩
    · unfold passingRuns verdictBool
      decide
    · intro a ha
      simp at ha
      rw [ha]
      exact ⟨rfl, by decide⟩
  · intro h
    obtain ⟨tr, hm, -, hbeat⟩ :=
      pairedFraction_exists_winning (by decide) h
    simp at hm
    rw [hm] at hbeat
    have hdom := hbeat.1
    simp [dominates] at hdom

#print axioms paired_imp_pairedFraction
#print axioms pairedFraction11_iff_paired
#print axioms pairedFractionVerdict_mono
#print axioms pairedFractionVerdict_scale_iff
#print axioms pairedFractionVerdict_impossible_above
#print axioms pairedFractionVerdict_zero_denominator
#print axioms pairedFraction_zero_numerator_iff
#print axioms pairedFraction_exists_winning
#print axioms pairedFractionVerdict_floor_mono
#print axioms dirty_system_kills_pairedFraction
#print axioms overlap_kills_pairedFraction
#print axioms reused_tasks_kill_pairedFraction
#print axioms pairedFraction_imp_cleanAtLeast_systemRuns
#print axioms paired_imp_cleanAtLeast_systemRuns
#print axioms paired_imp_cleanThreshold_systemRuns
#print axioms pairedFraction34_not_paired_concrete
#print axioms cleanAtLeast11_not_pairedFraction_concrete
