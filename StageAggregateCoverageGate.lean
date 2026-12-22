import StageCostCoverageGate
import AggregateListGate
import CostVerdictGate

/-! Phase 232: Stage aggregate coverage gate —
coverage fixes the whole judgeable record, not
only its columns.

Phase 231 proved every additive column of the
complete run equals the pooled stage column
under `StageCoverage`. But the quotable claim
is not a column: it is `headlineWin` over the
aggregated system and baseline records
(Phase 194), whose sealed window is the
conservative intersection (latest start,
earliest final, Phase 209). A column-wise
equality alone does not transfer that verdict,
because the sealed fields are max/min, not
sums. Phase 232 closes the record itself.

First, `aggregateList` is permutation-invariant
as a whole record (`aggregateList_perm`): the
additive columns by Phase 231's `perm_map_sum`,
the sealed start as a fold of `max`, and the
sealed final as the minimum of the listed
finals, which a permutation cannot move.
Under coverage the aggregated system record of
the complete run therefore equals the staged
one, and likewise the baseline
(`stageCoverage_aggregate_system`,
`stageCoverage_aggregate_baseline`). Hence the
headline verdict itself transfers both ways
between the staged accounting and the complete
run (`headlineWin_stage_coverage_iff`), as does
the plain bench verdict
(`benchVerdict_stage_coverage_iff`), and two
stage lists covering the same complete run
quote the identical pair of records
(`stageCoverage_aggregate_pair_unique`): no
second accounting of one run headlines where
the first does not.

Honest limit, proved concretely: the winning
stage alone headlines at floor 7, but once a
stall trial also ran — system spent 92 more
for nothing while the baseline kept winning —
coverage of the complete run fails and the
complete run does not headline at all
(`stage_aggregate_selective_concrete`).
Selective stage reporting manufactures a
headline exactly where it understates cost.
That a declared coverage really is every trial
run, spend is one honest unit, counts are
faithful, each part was judged on the same
sealed tasks, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of
this shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- Two bench scores with every field equal are
    equal: the record has no hidden column. -/
theorem benchScore_ext_of_fields {a b : BenchScore}
    (h1 : a.accepted = b.accepted)
    (h2 : a.attempts = b.attempts)
    (h3 : a.violations = b.violations)
    (h4 : a.spent = b.spent)
    (h5 : a.budget = b.budget)
    (h6 : a.sealedStart = b.sealedStart)
    (h7 : a.sealedFinal = b.sealedFinal) :
    a = b := by
  cases a; cases b
  simp_all

/-- A `max` fold does not see list order. -/
theorem foldr_max_perm {l l' : List Nat}
    (h : List.Perm l l') (init : Nat) :
    l.foldr max init = l'.foldr max init := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- Seeding a `max` fold with a `max` splits:
    the later seed can be pulled out front. -/
theorem foldr_max_max_init (l : List Nat)
    (x y : Nat) :
    l.foldr max (max x y)
      = max y (l.foldr max x) := by
  induction l generalizing x y with
  | nil => simp [Nat.max_comm]
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rw [ih]
    omega

/-- Seeding a `min` fold with a `min` splits:
    the later seed can be pulled out front. -/
theorem foldr_min_min_init (l : List Nat)
    (x y : Nat) :
    l.foldr min (min x y)
      = min y (l.foldr min x) := by
  induction l generalizing x y with
  | nil => simp [Nat.min_comm]
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rw [ih]
    omega

/-- The aggregate sealed start is the `max` fold
    of the listed starts over the seed's start:
    the latest start, nothing earlier hidden. -/
theorem aggregateFrom_sealedStart_foldr
    (seed : BenchScore) (l : List BenchScore) :
    (aggregateFrom seed l).sealedStart
      = (l.map BenchScore.sealedStart).foldr max
          seed.sealedStart := by
  induction l generalizing seed with
  | nil => rfl
  | cons a rest ih =>
    simp only [aggregateFrom, List.map_cons,
      List.foldr_cons]
    rw [ih]
    simp only [aggregateScore]
    exact foldr_max_max_init _ _ _

/-- The aggregate sealed final is the `min` fold
    of the listed finals over the seed's final:
    the earliest final, nothing later hidden. -/
theorem aggregateFrom_sealedFinal_foldr
    (seed : BenchScore) (l : List BenchScore) :
    (aggregateFrom seed l).sealedFinal
      = (l.map BenchScore.sealedFinal).foldr min
          seed.sealedFinal := by
  induction l generalizing seed with
  | nil => rfl
  | cons a rest ih =>
    simp only [aggregateFrom, List.map_cons,
      List.foldr_cons]
    rw [ih]
    simp only [aggregateScore]
    exact foldr_min_min_init _ _ _

/-- A `min` fold never exceeds its seed. -/
theorem foldr_min_le_init (l : List Nat)
    (init : Nat) : l.foldr min init ≤ init := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    simp only [List.foldr_cons]
    omega

/-- A `min` fold never exceeds any listed
    element. -/
theorem foldr_min_le_mem {l : List Nat}
    {z : Nat} (hz : z ∈ l) (init : Nat) :
    l.foldr min init ≤ z := by
  induction l with
  | nil => cases hz
  | cons a rest ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp hz with
    | inl h => omega
    | inr h =>
      have := ih h
      omega

/-- A `min` fold is its seed or a listed element:
    the minimum is attained, never invented. -/
theorem foldr_min_mem_or_init (l : List Nat)
    (init : Nat) :
    l.foldr min init = init
      ∨ l.foldr min init ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rcases ih with h | h
    · rw [h]
      by_cases hle : a ≤ init
      · exact Or.inr (by simp [Nat.min_eq_left hle])
      · exact Or.inl (by
          simp [Nat.min_eq_right (Nat.le_of_not_le hle)])
    · by_cases hle : a ≤ rest.foldr min init
      · exact Or.inr (by simp [Nat.min_eq_left hle])
      · exact Or.inr (by
          simp [Nat.min_eq_right
            (Nat.le_of_not_le hle), h])

/-- The head-seeded `min` fold is the minimum of
    the whole list, so permuting the list cannot
    move it: each side is attained in, and below
    every element of, the other. -/
theorem foldr_min_cons_perm {x y : Nat}
    {xs ys : List Nat}
    (h : List.Perm (x :: xs) (y :: ys)) :
    xs.foldr min x = ys.foldr min y := by
  apply Nat.le_antisymm
  · have hmem : ys.foldr min y ∈ x :: xs := by
      apply h.symm.mem_iff.mp
      rcases foldr_min_mem_or_init ys y with h1 | h1
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem y h1
    cases List.mem_cons.mp hmem with
    | inl h1 =>
      rw [h1]; exact foldr_min_le_init xs x
    | inr h1 => exact foldr_min_le_mem h1 x
  · have hmem : xs.foldr min x ∈ y :: ys := by
      apply h.mem_iff.mp
      rcases foldr_min_mem_or_init xs x with h1 | h1
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x h1
    cases List.mem_cons.mp hmem with
    | inl h1 =>
      rw [h1]; exact foldr_min_le_init ys y
    | inr h1 => exact foldr_min_le_mem h1 y

/-- The list aggregate's sealed start is the
    `max` fold of all listed starts. -/
theorem aggregateList_sealedStart_foldr
    (l : List BenchScore) :
    (aggregateList l).sealedStart
      = (l.map BenchScore.sealedStart).foldr max 0 := by
  cases l with
  | nil => rfl
  | cons a rest =>
    simp only [aggregateList, List.map_cons,
      List.foldr_cons]
    rw [aggregateFrom_sealedStart_foldr]
    have h := foldr_max_max_init
      (rest.map BenchScore.sealedStart) 0
      a.sealedStart
    simpa using h

/-- Aggregation is permutation-invariant as a
    whole record — additive columns, sealed
    start, and sealed final alike. Order of
    accounting is not a degree of freedom. -/
theorem aggregateList_perm {l l' : List BenchScore}
    (h : List.Perm l l') :
    aggregateList l = aggregateList l' := by
  obtain ⟨c1, c2, c3, c4, c5⟩ :=
    aggregateList_columns l
  obtain ⟨d1, d2, d3, d4, d5⟩ :=
    aggregateList_columns l'
  apply benchScore_ext_of_fields
  · rw [c1, d1]; exact perm_map_sum _ h
  · rw [c2, d2]; exact perm_map_sum _ h
  · rw [c3, d3]; exact perm_map_sum _ h
  · rw [c4, d4]; exact perm_map_sum _ h
  · rw [c5, d5]; exact perm_map_sum _ h
  · rw [aggregateList_sealedStart_foldr,
      aggregateList_sealedStart_foldr]
    exact foldr_max_perm (h.map _) 0
  · cases l with
    | nil =>
      have : l' = [] := by
        cases l' with
        | nil => rfl
        | cons b rest =>
          have hlen := h.length_eq
          simp at hlen
      rw [this]
    | cons a rest =>
      cases l' with
      | nil =>
        have hlen := h.length_eq
        simp at hlen
      | cons b rest' =>
        simp only [aggregateList]
        rw [aggregateFrom_sealedFinal_foldr,
          aggregateFrom_sealedFinal_foldr]
        exact foldr_min_cons_perm (h.map _)

/-- Under coverage, the aggregated system record
    of the complete run is the staged record,
    field for field. -/
theorem stageCoverage_aggregate_system
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    aggregateList (systemRuns complete)
      = aggregateList
          (systemRuns (stageTrials parts)) :=
  aggregateList_perm (h.map Trial.system)

/-- Under coverage, the aggregated baseline
    record of the complete run is the staged
    record, field for field. -/
theorem stageCoverage_aggregate_baseline
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    aggregateList (baselineRuns complete)
      = aggregateList
          (baselineRuns (stageTrials parts)) :=
  aggregateList_perm (h.map Trial.baseline)

/-- Two stage lists covering the same complete
    run quote the identical pair of aggregated
    records: no second accounting headlines
    where the first does not. -/
theorem stageCoverage_aggregate_pair_unique
    {parts parts' : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete)
    (h' : StageCoverage parts' complete) :
    aggregateList (systemRuns (stageTrials parts))
        = aggregateList
            (systemRuns (stageTrials parts'))
      ∧ aggregateList
            (baselineRuns (stageTrials parts))
          = aggregateList
              (baselineRuns (stageTrials parts')) :=
  ⟨(stageCoverage_aggregate_system h).symm.trans
      (stageCoverage_aggregate_system h'),
    (stageCoverage_aggregate_baseline h).symm.trans
      (stageCoverage_aggregate_baseline h')⟩

/-- The headline verdict over the complete run
    is the headline verdict over the staged
    accounting, under coverage: the quotable
    claim itself, not only its columns,
    transfers. -/
theorem headlineWin_stage_coverage_iff {k : Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    headlineWin k
        (aggregateList (systemRuns complete))
        (aggregateList (baselineRuns complete))
      ↔ headlineWin k
          (aggregateList
            (systemRuns (stageTrials parts)))
          (aggregateList
            (baselineRuns (stageTrials parts))) := by
  rw [stageCoverage_aggregate_system h,
    stageCoverage_aggregate_baseline h]

/-- The plain bench verdict over the aggregated
    complete system record is the staged one,
    under coverage. -/
theorem benchVerdict_stage_coverage_iff {k : Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete) :
    benchVerdict k
        (aggregateList (systemRuns complete))
      ↔ benchVerdict k
          (aggregateList
            (systemRuns (stageTrials parts))) := by
  rw [stageCoverage_aggregate_system h]

/-- Honest limit, concretely: the winning stage
    alone headlines at floor 7, but once a stall
    trial also ran — the system spent 92 more
    for nothing while the baseline kept
    winning — coverage of the complete run
    fails and the complete run does not
    headline. Selective stage reporting
    manufactures a headline exactly where it
    understates cost. -/
theorem stage_aggregate_selective_concrete :
    ∃ parts : List (Nat × Nat × List Trial),
      ∃ complete : List Trial,
        headlineWin 7
            (aggregateList
              (systemRuns (stageTrials parts)))
            (aggregateList
              (baselineRuns (stageTrials parts)))
        ∧ ¬ StageCoverage parts complete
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
    ?_, ?_, ?_⟩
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
  · intro hwin
    have hcost := hwin.2.2.2
    have hnot : ¬ (100 : Nat) * 15 < 16 * 8 := by
      decide
    exact hnot hcost

#print axioms benchScore_ext_of_fields
#print axioms foldr_max_perm
#print axioms foldr_max_max_init
#print axioms foldr_min_min_init
#print axioms aggregateFrom_sealedStart_foldr
#print axioms aggregateFrom_sealedFinal_foldr
#print axioms foldr_min_le_init
#print axioms foldr_min_le_mem
#print axioms foldr_min_mem_or_init
#print axioms foldr_min_cons_perm
#print axioms aggregateList_sealedStart_foldr
#print axioms aggregateList_perm
#print axioms stageCoverage_aggregate_system
#print axioms stageCoverage_aggregate_baseline
#print axioms stageCoverage_aggregate_pair_unique
#print axioms headlineWin_stage_coverage_iff
#print axioms benchVerdict_stage_coverage_iff
#print axioms stage_aggregate_selective_concrete
