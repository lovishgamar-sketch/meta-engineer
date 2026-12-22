import StageAggregateCoverageGate

/-! Phase 233: Stage paired coverage gate — the
full quotable claim transfers under coverage, not
only its aggregate headline.

Phase 232 transferred `headlineWin` over the
aggregated records between the staged accounting
and the complete run. But the headline alone is
not the whole quotable claim: an aggregate can
pass while one pooled trial never beat its
baseline, reused an accepted task, or accepted
work off the held-out list. Those per-trial
clauses live in `pairedVerdict` (Phase 129), and
until now no phase transferred that predicate
across a permutation, let alone across declared
stage coverage. Phase 233 closes that gap.

First `pairedVerdict` is permutation-invariant
(`pairedVerdict_of_perm`, `pairedVerdict_perm_iff`):
non-emptiness by length, the per-trial clause by
membership, and accepted-task `Nodup` by the
flatMap permutation of Phase 226. Under
`StageCoverage` the paired verdict over the
complete run is therefore exactly the paired
verdict over the staged trials
(`pairedVerdict_stage_coverage_iff`), and two
stage lists covering the same complete run agree
on it (`stageCoverage_paired_unique`).

The two transfers are then bundled into the one
predicate a report may quote,
`coveredHeadlineClaim`: declared coverage, the
per-trial paired verdict over the complete run,
and the aggregate headline over the complete
run. It is equivalent to the same three clauses
read off the staged accounting
(`coveredHeadlineClaim_stage_iff`), so staging
can neither manufacture nor lose the claim; and
it unpacks to every clause a sceptic would ask
for — non-empty complete run, no accepted task
reused anywhere in it, every complete trial a
held-out pass strictly beating its baseline, and
the aggregate headline
(`coveredHeadlineClaim_unpack`). Coverage by the
empty stage list can never carry it
(`coveredHeadlineClaim_nil_stage_fails`):
quoting nothing headlines nothing.

Honest limit, proved concretely: the winning
stage alone satisfies both the paired verdict
and the headline at floor 7, but once a clean
stall trial also ran — system accepted nothing,
baseline accepted everything — coverage fails,
the complete run fails the paired verdict, and
it fails the headline
(`stage_paired_selective_concrete`). Selective
stage reporting manufactures the full claim, not
only its cost column, and coverage is the clause
that refuses it. That a declared coverage really
is every trial run, each trial was judged on the
same sealed tasks, spend is one honest unit,
counts are faithful, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- The per-trial paired verdict transfers across
    a permutation of the trial list: order of
    accounting is not a degree of freedom for the
    held-out, strict-beat, or task-reuse clauses. -/
theorem pairedVerdict_of_perm
    {k : Nat} {tuning heldout : List Nat}
    {trials trials' : List Trial}
    (hperm : List.Perm trials trials')
    (h : pairedVerdict k tuning heldout trials) :
    pairedVerdict k tuning heldout trials' := by
  refine ⟨?_, h.2.1, ?_, ?_⟩
  · intro he
    apply h.1
    have hlen := hperm.length_eq
    rw [he] at hlen
    exact List.length_eq_zero_iff.mp
      (by simpa using hlen)
  · intro tr hm
    exact h.2.2.1 tr (hperm.mem_iff.mpr hm)
  · exact (perm_flatMap_list Trial.acceptedTasks
      hperm).nodup_iff.mp h.2.2.2

/-- The paired verdict is invariant under
    permuting the trial list, both ways. -/
theorem pairedVerdict_perm_iff
    {k : Nat} {tuning heldout : List Nat}
    {trials trials' : List Trial}
    (hperm : List.Perm trials trials') :
    pairedVerdict k tuning heldout trials
      ↔ pairedVerdict k tuning heldout trials' :=
  ⟨pairedVerdict_of_perm hperm,
    pairedVerdict_of_perm hperm.symm⟩

/-- Under declared coverage, the paired verdict
    over the complete run is exactly the paired
    verdict over the staged trials: every
    per-trial clause is a clause about the
    complete run, occurrence for occurrence. -/
theorem pairedVerdict_stage_coverage_iff
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (hcov : StageCoverage parts complete) :
    pairedVerdict k tuning heldout complete
      ↔ pairedVerdict k tuning heldout
          (stageTrials parts) :=
  pairedVerdict_perm_iff hcov

/-- Two stage lists covering the same complete
    run agree on the paired verdict: no second
    accounting passes per-trial where the first
    fails. -/
theorem stageCoverage_paired_unique
    {k : Nat} {tuning heldout : List Nat}
    {parts parts' : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete)
    (h' : StageCoverage parts' complete) :
    pairedVerdict k tuning heldout
        (stageTrials parts)
      ↔ pairedVerdict k tuning heldout
          (stageTrials parts') :=
  (pairedVerdict_stage_coverage_iff h).symm.trans
    (pairedVerdict_stage_coverage_iff h')

/-- The one quotable claim: declared coverage of
    the complete run, the per-trial paired
    verdict over that complete run, and the
    aggregate headline over that complete run.
    No clause is quotable without the others. -/
def coveredHeadlineClaim (k : Nat)
    (tuning heldout : List Nat)
    (parts : List (Nat × Nat × List Trial))
    (complete : List Trial) : Prop :=
  StageCoverage parts complete
  ∧ pairedVerdict k tuning heldout complete
  ∧ headlineWin k
      (aggregateList (systemRuns complete))
      (aggregateList (baselineRuns complete))

/-- The quotable claim read off the complete run
    is the same claim read off the staged
    accounting, coverage included: staging can
    neither manufacture nor lose it. -/
theorem coveredHeadlineClaim_stage_iff
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial} :
    coveredHeadlineClaim k tuning heldout
        parts complete
      ↔ StageCoverage parts complete
        ∧ pairedVerdict k tuning heldout
            (stageTrials parts)
        ∧ headlineWin k
            (aggregateList
              (systemRuns (stageTrials parts)))
            (aggregateList
              (baselineRuns (stageTrials parts))) := by
  constructor
  · intro h
    exact ⟨h.1,
      (pairedVerdict_stage_coverage_iff h.1).mp h.2.1,
      (headlineWin_stage_coverage_iff h.1).mp h.2.2⟩
  · intro h
    exact ⟨h.1,
      (pairedVerdict_stage_coverage_iff h.1).mpr h.2.1,
      (headlineWin_stage_coverage_iff h.1).mpr h.2.2⟩

/-- A quotable claim unpacks clause by clause:
    the complete run is non-empty, no accepted
    task is reused anywhere in it, every trial
    in it is a held-out pass strictly beating
    its baseline, and the aggregate headline
    holds over it. -/
theorem coveredHeadlineClaim_unpack
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k tuning heldout
      parts complete) :
    complete ≠ []
    ∧ (complete.flatMap
        Trial.acceptedTasks).Nodup
    ∧ (∀ tr ∈ complete,
        heldoutVerdict k tuning heldout
          tr.acceptedTasks tr.system
        ∧ strictlyBeats tr.system tr.baseline)
    ∧ headlineWin k
        (aggregateList (systemRuns complete))
        (aggregateList (baselineRuns complete)) :=
  ⟨h.2.1.1, h.2.1.2.2.2, h.2.1.2.2.1, h.2.2⟩

/-- Coverage by the empty stage list can never
    carry the quotable claim: it covers only the
    empty run, and the empty run has no paired
    verdict at any floor. -/
theorem coveredHeadlineClaim_nil_stage_fails
    {k : Nat} {tuning heldout : List Nat}
    {complete : List Trial} :
    ¬ coveredHeadlineClaim k tuning heldout
        [] complete := by
  intro h
  have hempty : complete = [] :=
    stageCoverage_nil_iff.mp h.1
  exact h.2.1.1 hempty

/-- Honest limit, concretely: the winning stage
    alone satisfies both the paired verdict and
    the headline at floor 7, but once a clean
    stall trial also ran — the system accepted
    nothing while the baseline accepted
    everything — coverage fails, the complete
    run fails the paired verdict, and it fails
    the headline. Selective stage reporting
    manufactures the full claim; coverage is
    the clause that refuses it. -/
theorem stage_paired_selective_concrete :
    ∃ parts : List (Nat × Nat × List Trial),
      ∃ complete : List Trial,
        pairedVerdict 7 []
            [1, 2, 3, 4, 5, 6, 7, 8]
            (stageTrials parts)
        ∧ headlineWin 7
            (aggregateList
              (systemRuns (stageTrials parts)))
            (aggregateList
              (baselineRuns (stageTrials parts)))
        ∧ ¬ StageCoverage parts complete
        ∧ ¬ pairedVerdict 7 []
            [1, 2, 3, 4, 5, 6, 7, 8] complete
        ∧ ¬ headlineWin 7
            (aggregateList (systemRuns complete))
            (aggregateList
              (baselineRuns complete)) := by
  refine ⟨[(1, 1,
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩])],
    [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
        ⟨7, 8, 0, 8, 100, 10, 18⟩,
        [1, 2, 3, 4, 5, 6, 7, 8]⟩,
     ⟨⟨0, 8, 0, 92, 100, 10, 10⟩,
        ⟨8, 8, 0, 8, 100, 10, 18⟩, []⟩],
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, by decide⟩
    · intro t ht
      cases ht
    · intro tr hm
      have hm' : tr ∈
          [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩] := hm
      simp only [List.mem_singleton] at hm'
      subst hm'
      refine ⟨⟨⟨by decide, by decide, by decide,
          by decide, by decide⟩,
        ?_, by decide, ?_, by decide⟩,
        ⟨⟨by decide, by decide, by decide,
            by decide, by decide, by decide,
            by decide⟩,
          Or.inl (by decide)⟩⟩
      · intro t ht
        cases ht
      · intro t ht
        exact ht
  · refine ⟨⟨by decide, by decide, by decide,
        by decide, by decide⟩,
      ⟨by decide, by decide, by decide,
        by decide, by decide⟩,
      by decide, by
        show (8 : Nat) * 7 < 8 * 8
        decide⟩
  · intro h
    have hlen := stageCoverage_length h
    simp [stageTrials] at hlen
  · intro h
    have hstall := h.2.2.1
      ⟨⟨0, 8, 0, 92, 100, 10, 10⟩,
        ⟨8, 8, 0, 8, 100, 10, 18⟩, []⟩
      (by simp)
    have hfloor := hstall.1.1.1
    simp at hfloor
  · intro hwin
    have hcost := hwin.2.2.2
    have hnot : ¬ (100 : Nat) * 15 < 16 * 8 := by
      decide
    exact hnot hcost

#print axioms pairedVerdict_of_perm
#print axioms pairedVerdict_perm_iff
#print axioms pairedVerdict_stage_coverage_iff
#print axioms stageCoverage_paired_unique
#print axioms coveredHeadlineClaim_stage_iff
#print axioms coveredHeadlineClaim_unpack
#print axioms coveredHeadlineClaim_nil_stage_fails
#print axioms stage_paired_selective_concrete
