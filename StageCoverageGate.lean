import StagePaddingGate

/-! Phase 230: Stage coverage gate — a stage
list quotes the complete run only if it covers
every trial that ran, occurrence for occurrence.

Phases 226-229 pooled any stage list and closed
order, granularity, empty, duplicated, and
zero-denominator padding tricks, but every one
carried the same TCB sentence: that the stage
list really is every trial run. Phase 230 makes
that sentence a definition instead of prose, as
Phase 222 did for a single reported/omitted
split. `StageCoverage parts complete` says the
complete run is a permutation of the pooled
stage trials: same trials, same multiplicities,
order free. The definition cannot prove a real
run had no other trials; that stays benchmark
TCB. What it proves is the bookkeeping once
coverage is declared, and that coverage cannot
be declared falsely over a different trial
multiset.

Under coverage the pooled verdict is a verdict
over the complete run itself, at-least
(`pairedFraction_stage_coverage`) and strict
(`pairedStrict_stage_coverage`), with the
denominator quoted over `complete.length`.
Coverage fixes the denominator and the trial
set exactly (`stageCoverage_length`,
`stageCoverage_mem_iff`,
`stageCoverage_accepted_perm`), and two stage
lists covering the same complete run pool to
permutations of each other
(`stageCoverage_unique_perm`), so no second
accounting of the same run quotes different
trials.

Coverage fails closed on any mismatch. One
extra trial anywhere in the complete run breaks
it (`stageCoverage_extra_trial_fails`), dropping
a non-empty stage breaks it
(`stageCoverage_dropped_stage_fails`), and the
empty stage list covers only the empty run
(`stageCoverage_nil_iff`). Appending a stage
extends coverage exactly by that stage's trials
(`stageCoverage_append_stage`), so a newly run
stage must be added to the accounting before
its trials can be quoted.

Honest limit, proved concretely: the winning
stage alone covers the winning trial and meets
at-least 1/1, but it does not cover the
complete run once a clean stall also ran, and
that complete run fails at-least 1/1
(`stage_coverage_selective_concrete`). Selective
stage reporting is exactly a coverage failure,
not a fraction the gate will quote. That a
declared coverage really is every trial run,
each part was judged on the same sealed tasks,
one honest spend unit, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no trial of
this shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- A declared coverage of a complete run by a
    stage list: the complete run is exactly the
    pooled stage trials, occurrence for
    occurrence, in any order. This is accounting,
    not evidence: that a real run had no trials
    outside the stage list remains TCB. -/
def StageCoverage
    (parts : List (Nat × Nat × List Trial))
    (complete : List Trial) : Prop :=
  List.Perm complete (stageTrials parts)

/-- Coverage fixes the denominator: the complete
    run is exactly as long as the pooled stage
    trials. -/
theorem stageCoverage_length
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    complete.length = (stageTrials parts).length :=
  h.length_eq

/-- Coverage fixes the trial set: a trial is in
    the complete run iff some stage ran it. -/
theorem stageCoverage_mem_iff
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial} {tr : Trial}
    (h : StageCoverage parts complete) :
    tr ∈ complete
      ↔ ∃ x ∈ parts, tr ∈ x.2.2 := by
  rw [h.mem_iff, stageTrials_eq_flatMap]
  simp [List.mem_flatMap]

/-- Coverage fixes the accepted-task multiset, so
    task reuse cannot hide in the gap between the
    stage accounting and the complete run. -/
theorem stageCoverage_accepted_perm
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    List.Perm
      (complete.flatMap Trial.acceptedTasks)
      ((stageTrials parts).flatMap
        Trial.acceptedTasks) :=
  perm_flatMap_list Trial.acceptedTasks h

/-- Under coverage, the pooled at-least verdict
    is a verdict over the complete run itself,
    denominator quoted over the complete length. -/
theorem pairedFraction_stage_coverage {k : Nat}
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (hne : parts ≠ [])
    (hparts : ∀ x ∈ parts,
      pairedFractionVerdict x.1 x.2.1 k tuning
        heldout x.2.2)
    (hdisj : stageDisjoint parts)
    (hcov : StageCoverage parts complete) :
    pairedFractionVerdict (stageNum parts)
      (stageDen parts * complete.length)
      k tuning heldout complete := by
  rw [stageCoverage_length hcov]
  exact pairedFractionVerdict_of_perm hcov.symm
    (pairedFraction_stage_list hne hparts hdisj)

/-- Strict version: under coverage, the pooled
    strict verdict is a strict verdict over the
    complete run itself. -/
theorem pairedStrict_stage_coverage {k : Nat}
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (hne : parts ≠ [])
    (hparts : ∀ x ∈ parts, 0 < x.2.1
      ∧ pairedStrictFractionVerdict x.1 x.2.1
        k tuning heldout x.2.2)
    (hdisj : stageDisjoint parts)
    (hcov : StageCoverage parts complete) :
    pairedStrictFractionVerdict (stageNum parts)
      (stageDen parts * complete.length)
      k tuning heldout complete := by
  rw [stageCoverage_length hcov]
  exact pairedStrictFractionVerdict_of_perm
    hcov.symm
    (pairedStrict_stage_list hne hparts hdisj)

/-- Two stage lists covering the same complete
    run pool to permutations of each other: a
    second accounting of the same run cannot
    quote different trials. -/
theorem stageCoverage_unique_perm
    {parts parts' : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete)
    (h' : StageCoverage parts' complete) :
    List.Perm (stageTrials parts)
      (stageTrials parts') :=
  h.symm.trans h'

/-- The empty stage list covers only the empty
    run: quoting nothing covers nothing. -/
theorem stageCoverage_nil_iff
    {complete : List Trial} :
    StageCoverage [] complete ↔ complete = [] := by
  constructor
  · intro h
    have hlen := stageCoverage_length h
    simpa [stageTrials] using hlen
  · intro h
    rw [h]
    exact List.Perm.refl []

/-- One extra trial in the complete run breaks
    coverage: a trial no stage accounts for
    cannot be silently absorbed. -/
theorem stageCoverage_extra_trial_fails
    {parts : List (Nat × Nat × List Trial)}
    {tr : Trial} :
    ¬ StageCoverage parts
        (stageTrials parts ++ [tr]) := by
  intro h
  have hlen := stageCoverage_length h
  simp at hlen

/-- Dropping a non-empty stage breaks coverage
    of the full stage list's run: the dropped
    trials are still in the complete run. -/
theorem stageCoverage_dropped_stage_fails
    {x : Nat × Nat × List Trial}
    {rest : List (Nat × Nat × List Trial)}
    (hx : x.2.2 ≠ []) :
    ¬ StageCoverage rest (stageTrials (x :: rest)) := by
  intro h
  have hlen := stageCoverage_length h
  simp only [stageTrials, List.length_append]
    at hlen
  have hpos : 0 < x.2.2.length := by
    cases h' : x.2.2 with
    | nil => exact absurd h' hx
    | cons _ _ => simp
  omega

/-- Appending a stage extends coverage exactly
    by that stage's trials: a newly run stage
    joins the accounting before its trials can
    be quoted. -/
theorem stageCoverage_append_stage
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    {x : Nat × Nat × List Trial}
    (h : StageCoverage parts complete) :
    StageCoverage (parts ++ [x])
      (complete ++ x.2.2) := by
  unfold StageCoverage at h ⊢
  rw [stageTrials_append]
  simp only [stageTrials, List.append_nil]
  exact h.append (List.Perm.refl _)

/-- Honest limit, concretely: the winning stage
    alone covers the winning trial and meets
    at-least 1/1, but once a clean stall also
    ran it no longer covers the complete run,
    and that complete run fails at-least 1/1.
    Selective stage reporting is a coverage
    failure, not a quotable fraction. -/
theorem stage_coverage_selective_concrete :
    ∃ parts : List (Nat × Nat × List Trial),
      ∃ complete : List Trial,
        StageCoverage parts
            [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
                ⟨7, 8, 0, 8, 100, 10, 18⟩,
                [1, 2, 3, 4, 5, 6, 7, 8]⟩]
        ∧ pairedFractionVerdict 1 1 8 [100]
            [1, 2, 3, 4, 5, 6, 7, 8]
            (stageTrials parts)
        ∧ ¬ StageCoverage parts complete
        ∧ ¬ pairedFractionVerdict 1 1 8 [100]
            [1, 2, 3, 4, 5, 6, 7, 8] complete := by
  obtain ⟨reported, omitted, homitted, hrep, -,
    hfail⟩ := omission_can_inflate_concrete
  refine ⟨[(1, 1,
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩])],
    reported ++ omitted, ?_, ?_, ?_, hfail⟩
  · exact List.Perm.refl _
  · exact paired_imp_pairedFraction (Nat.le_refl 1)
      paired_not_pairedStrict11_concrete.1
  · intro h
    have hlen := stageCoverage_length h
    simp only [stageTrials, List.length_append,
      List.length_cons, List.length_nil,
      Nat.add_zero] at hlen
    have hrep_pos : 0 < reported.length := by
      cases h' : reported with
      | nil => exact absurd h' hrep.1
      | cons _ _ => simp
    have homit_pos : 0 < omitted.length := by
      cases h' : omitted with
      | nil => exact absurd h' homitted
      | cons _ _ => simp
    omega

#print axioms stageCoverage_length
#print axioms stageCoverage_mem_iff
#print axioms stageCoverage_accepted_perm
#print axioms pairedFraction_stage_coverage
#print axioms pairedStrict_stage_coverage
#print axioms stageCoverage_unique_perm
#print axioms stageCoverage_nil_iff
#print axioms stageCoverage_extra_trial_fails
#print axioms stageCoverage_dropped_stage_fails
#print axioms stageCoverage_append_stage
#print axioms stage_coverage_selective_concrete
