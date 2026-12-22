import StageCoverageGate

/-! Phase 231: Stage cost coverage gate — coverage
fixes the spend column, not only the fraction.

Phase 230 made coverage a definition and proved
the pooled fraction is a fraction over the
complete run. But the headline measurable claim
is cost per accepted change, and a fraction
alone does not quote it: a reporter could cover
the winning stage, omit an expensive stall stage,
and quote the winner's spend against the winner's
accepted work while the complete run spent far
more for the same accepted total. Phase 231
closes the bookkeeping for the cost columns.
Under `StageCoverage parts complete`, every
additive column of the complete run equals the
pooled stage column exactly: system spend,
accepted, violations and budget, and baseline
spend and accepted (`stageCoverage_system_spent`
and companions), all through one permutation-sum
lemma (`stageCoverage_sum`). Two stage lists
covering the same complete run therefore quote
the same spend for the same accepted total
(`stageCoverage_cost_pair_unique`): no second
accounting of one run is cheaper. Appending a
stage adds exactly that stage's spend
(`stageCoverage_append_stage_spent`), and an
extra positive-spend trial both raises the
complete spend above the quoted spend and breaks
coverage (`extra_trial_spend_hidden`), so hidden
spend is never absorbed silently.

Honest limit, proved concretely: the winning
stage alone spends 8 for 8 accepted, but with an
expensive clean stall also run the complete run
spends 100 for the same 8 accepted, coverage of
the complete run fails, and the quoted
cost-per-accepted cross-multiplies strictly
below the complete one
(`stage_cost_selective_concrete`) — selective
stage reporting understates cost exactly where
it understates the fraction. That a declared
coverage really is every trial run, spend is
recorded in one honest unit, counts are faithful,
each part was judged on the same sealed tasks, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim
is made. -/

/-- Permuting a list does not change any additive
    column summed over it. -/
theorem perm_map_sum {α : Type} (f : α → Nat)
    {l l' : List α} (h : List.Perm l l') :
    (l.map f).sum = (l'.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- Under coverage, every additive trial column of
    the complete run equals the pooled stage
    column: coverage fixes sums, not only length
    and membership. -/
theorem stageCoverage_sum (f : Trial → Nat)
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    (complete.map f).sum
      = ((stageTrials parts).map f).sum :=
  perm_map_sum f h

/-- Coverage fixes total system spend: the quoted
    spend is the complete run's spend. -/
theorem stageCoverage_system_spent
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    batchSpent (systemRuns complete)
      = batchSpent (systemRuns (stageTrials parts)) := by
  have hs := stageCoverage_sum
    (fun tr => tr.system.spent) h
  simpa [batchSpent, systemRuns, List.map_map,
    Function.comp_def] using hs

/-- Coverage fixes total system accepted work, the
    denominator of cost per accepted change. -/
theorem stageCoverage_system_accepted
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    batchAccepted (systemRuns complete)
      = batchAccepted
          (systemRuns (stageTrials parts)) := by
  have hs := stageCoverage_sum
    (fun tr => tr.system.accepted) h
  simpa [batchAccepted, systemRuns, List.map_map,
    Function.comp_def] using hs

/-- Coverage fixes total system violations: a
    violating trial cannot hide outside the stage
    accounting while its stage-mates are quoted. -/
theorem stageCoverage_system_violations
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    batchViolations (systemRuns complete)
      = batchViolations
          (systemRuns (stageTrials parts)) := by
  have hs := stageCoverage_sum
    (fun tr => tr.system.violations) h
  simpa [batchViolations, systemRuns, List.map_map,
    Function.comp_def] using hs

/-- Coverage fixes total system budget, so the
    quoted run was not granted more budget than
    the stages account for. -/
theorem stageCoverage_system_budget
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    batchBudget (systemRuns complete)
      = batchBudget
          (systemRuns (stageTrials parts)) := by
  have hs := stageCoverage_sum
    (fun tr => tr.system.budget) h
  simpa [batchBudget, systemRuns, List.map_map,
    Function.comp_def] using hs

/-- Coverage fixes total baseline spend: the
    comparison column is the complete baseline
    spend, not a selected subset of it. -/
theorem stageCoverage_baseline_spent
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    batchSpent (baselineRuns complete)
      = batchSpent
          (baselineRuns (stageTrials parts)) := by
  have hs := stageCoverage_sum
    (fun tr => tr.baseline.spent) h
  simpa [batchSpent, baselineRuns, List.map_map,
    Function.comp_def] using hs

/-- Coverage fixes total baseline accepted work. -/
theorem stageCoverage_baseline_accepted
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    batchAccepted (baselineRuns complete)
      = batchAccepted
          (baselineRuns (stageTrials parts)) := by
  have hs := stageCoverage_sum
    (fun tr => tr.baseline.accepted) h
  simpa [batchAccepted, baselineRuns, List.map_map,
    Function.comp_def] using hs

/-- Two stage lists covering the same complete run
    quote the same spend for the same accepted
    total: no second accounting of one run is
    cheaper per accepted change. -/
theorem stageCoverage_cost_pair_unique
    {parts parts' : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete)
    (h' : StageCoverage parts' complete) :
    batchSpent (systemRuns (stageTrials parts))
        = batchSpent
            (systemRuns (stageTrials parts'))
      ∧ batchAccepted
            (systemRuns (stageTrials parts))
          = batchAccepted
              (systemRuns (stageTrials parts')) :=
  ⟨(stageCoverage_system_spent h).symm.trans
      (stageCoverage_system_spent h'),
    (stageCoverage_system_accepted h).symm.trans
      (stageCoverage_system_accepted h')⟩

/-- Appending a stage adds exactly that stage's
    spend to the complete run: a newly run stage
    joins the cost accounting in full. -/
theorem stageCoverage_append_stage_spent
    {complete : List Trial}
    {x : Nat × Nat × List Trial} :
    batchSpent (systemRuns (complete ++ x.2.2))
      = batchSpent (systemRuns complete)
        + batchSpent (systemRuns x.2.2) := by
  simp [batchSpent, systemRuns, List.map_append,
    List.sum_append, List.map_map, Function.comp_def]

/-- An extra positive-spend trial raises the
    complete spend strictly above the quoted stage
    spend and breaks coverage: hidden spend is
    never absorbed silently. -/
theorem extra_trial_spend_hidden
    {parts : List (Nat × Nat × List Trial)}
    {tr : Trial} (hpos : 0 < tr.system.spent) :
    batchSpent (systemRuns (stageTrials parts))
        < batchSpent
            (systemRuns (stageTrials parts ++ [tr]))
      ∧ ¬ StageCoverage parts
            (stageTrials parts ++ [tr]) := by
  refine ⟨?_, stageCoverage_extra_trial_fails⟩
  have happ : batchSpent
        (systemRuns (stageTrials parts ++ [tr]))
      = batchSpent (systemRuns (stageTrials parts))
        + batchSpent (systemRuns [tr]) := by
    simp [batchSpent, systemRuns, List.map_append,
      List.sum_append, List.map_map,
      Function.comp_def]
  rw [happ]
  simp [batchSpent, systemRuns]
  omega

/-- Honest limit, concretely: the winning stage
    alone spends 8 for 8 accepted and covers the
    winning trial, but once an expensive clean
    stall also ran it no longer covers the
    complete run, which spends 100 for the same 8
    accepted; the quoted cost per accepted
    cross-multiplies strictly below the complete
    one. Selective stage reporting understates
    cost exactly where it understates the
    fraction. -/
theorem stage_cost_selective_concrete :
    ∃ parts : List (Nat × Nat × List Trial),
      ∃ complete : List Trial,
        StageCoverage parts
            [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
                ⟨7, 8, 0, 8, 100, 10, 18⟩,
                [1, 2, 3, 4, 5, 6, 7, 8]⟩]
        ∧ ¬ StageCoverage parts complete
        ∧ batchSpent
              (systemRuns (stageTrials parts)) = 8
        ∧ batchAccepted
              (systemRuns (stageTrials parts)) = 8
        ∧ batchSpent (systemRuns complete) = 100
        ∧ batchAccepted (systemRuns complete) = 8
        ∧ batchSpent (systemRuns (stageTrials parts))
              * batchAccepted (systemRuns complete)
            < batchSpent (systemRuns complete)
              * batchAccepted
                  (systemRuns (stageTrials parts)) := by
  refine ⟨[(1, 1,
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩])],
    [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
        ⟨7, 8, 0, 8, 100, 10, 18⟩,
        [1, 2, 3, 4, 5, 6, 7, 8]⟩,
     ⟨⟨0, 8, 0, 92, 100, 10, 10⟩,
        ⟨0, 8, 0, 92, 100, 10, 10⟩, []⟩],
    List.Perm.refl _, ?_, by decide, by decide,
    by decide, by decide, by decide⟩
  intro h
  have hlen := stageCoverage_length h
  simp [stageTrials] at hlen

#print axioms perm_map_sum
#print axioms stageCoverage_sum
#print axioms stageCoverage_system_spent
#print axioms stageCoverage_system_accepted
#print axioms stageCoverage_system_violations
#print axioms stageCoverage_system_budget
#print axioms stageCoverage_baseline_spent
#print axioms stageCoverage_baseline_accepted
#print axioms stageCoverage_cost_pair_unique
#print axioms stageCoverage_append_stage_spent
#print axioms extra_trial_spend_hidden
#print axioms stage_cost_selective_concrete
