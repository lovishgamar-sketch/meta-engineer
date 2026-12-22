import WeightedAggregateGate

/-! Phase 211: Per-run verdict gate — the bridge
between the Phase 129 per-run claim and the Phase
208-210 aggregate claims, which were never connected.

Phase 129 defined `allRunsVerdict k runs`: a non-empty
batch in which EVERY run passes the Phase 124 verdict
at floor `k` on its own record. Phases 208-210 then
made aggregates safe to judge for cleanliness — one
violation or sealed regression anywhere fails the
aggregate — but each carried the same proved honest
limit: an aggregate pass certifies TOTALS plus per-run
cleanliness, never per-run budget or floor. Slack
compensates overspend
(`aggregateList_compensation_concrete`: a run that
spent 150 of a 100 budget aggregates to a pass), a
strong run compensates a stalled partner's floor, and
Phase 210 showed a zero-weight dirty run hides inside
a passing weighted aggregate. Quoting only the
aggregate verdict can therefore still launder an
individually failing run — and until now nothing
stated, in one place, exactly how the two claims
relate.

Phase 211 states it. In the useful direction the
per-run claim implies the aggregate one: with a common
sealed bound every window straddles, `allRunsVerdict`
implies the Phase 209 aggregate pass at `k * length`
(`allRunsVerdict_imp_aggregateList`), and the weighted
per-run claim `allWeightedRunsVerdict` — non-empty,
every listed run passing on its own record, weights
deliberately ignored so zero-weighting cannot launder
a run out of an "every run passed" claim — implies
the Phase 210 weighted pass at `k * total weight`
(`allWeightedRunsVerdict_imp_weightedAggregateList`)
and is exactly `allRunsVerdict` over the runs
themselves (`allWeightedRunsVerdict_iff_map_snd`).
Failure of the per-run claim localises exactly: it
fails iff the batch is empty or some listed run fails
its own verdict
(`not_allRunsVerdict_iff_empty_or_failing`), the claim
is invariant under reordering (`allRunsVerdict_perm`),
splits over append when both halves are non-empty
(`allRunsVerdict_append_iff_of_nonempty`), and every
listed run inherits the exact cost-per-accepted bound
(`allRunsVerdict_cost_per_accepted`) — no run's cost
column is averaged away.

Honest limits, proved not just stated, in both
directions. Aggregate pass does NOT imply per-run
pass: the overspending run and the stalled partner
each hide inside a passing aggregate while failing
`allRunsVerdict` at floor 8
(`aggregate_pass_not_allRuns_concrete`), and the
zero-weight dirty run passes the weighted aggregate
while failing the weighted per-run claim
(`weighted_pass_not_allWeighted_concrete`) — exclusion
from the aggregate must be disclosed as exclusion.
And per-run pass does NOT imply aggregate pass without
the common sealed bound: two runs each passing at
floor 8 over disjoint sealed windows aggregate to a
sealed regression, because the aggregate window is the
intersection (`allRuns_pass_aggregate_sealed_fail_concrete`)
— the bound hypothesis is load-bearing, not ceremony.
Bookkeeping over score records: a complete trial
list, same sealed tasks, one honest spend unit,
faithful counts, declared honest weights, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this shape
has been run against one, and no lower-cost, margin,
or superiority claim is made. -/

/-- The weighted per-run claim: a non-empty weighted
    list in which every listed run passes at floor
    `k` on its own record. Weights are ignored on
    purpose: zero weight excludes a run from the
    weighted aggregate, never from "every run
    passed". -/
def allWeightedRunsVerdict (k : Nat)
    (l : List (Nat × BenchScore)) : Prop :=
  l ≠ [] ∧ ∀ p ∈ l, benchVerdict k p.2

/-- Failure localises exactly: the per-run claim
    fails iff there are no runs, or some listed run
    fails its own verdict. An audit can always name
    the offending run. -/
theorem not_allRunsVerdict_iff_empty_or_failing
    (k : Nat) (l : List BenchScore) :
    ¬ allRunsVerdict k l
      ↔ l = [] ∨ ∃ a ∈ l, ¬ benchVerdict k a := by
  constructor
  · intro h
    by_cases hne : l = []
    · exact Or.inl hne
    · refine Or.inr ?_
      exact Classical.byContradiction fun hcon =>
        h ⟨hne, fun a ha =>
          Classical.byContradiction fun hfail =>
            hcon ⟨a, ha, hfail⟩⟩
  · intro h hall
    cases h with
    | inl hne => exact hall.1 hne
    | inr hex =>
      obtain ⟨a, ha, hfail⟩ := hex
      exact hfail (hall.2 a ha)

/-- Reordering the trial list cannot change the
    per-run claim: it is about the runs, not their
    presentation order. -/
theorem allRunsVerdict_perm {k : Nat}
    {l₁ l₂ : List BenchScore} (h : List.Perm l₁ l₂) :
    allRunsVerdict k l₁ ↔ allRunsVerdict k l₂ := by
  constructor
  · intro hall
    refine ⟨fun he => hall.1 ?_, fun a ha =>
      hall.2 a (h.symm.subset ha)⟩
    cases l₁ with
    | nil => rfl
    | cons a rest =>
      have hmem : a ∈ l₂ := h.subset (by simp)
      rw [he] at hmem
      simp at hmem
  · intro hall
    refine ⟨fun he => hall.1 ?_, fun a ha =>
      hall.2 a (h.subset ha)⟩
    cases l₂ with
    | nil => rfl
    | cons a rest =>
      have hmem : a ∈ l₁ := h.symm.subset (by simp)
      rw [he] at hmem
      simp at hmem

/-- Splitting a batch: with both halves non-empty,
    the union passes per-run iff each half does —
    neither half was carried by the other. -/
theorem allRunsVerdict_append_iff_of_nonempty
    {k : Nat} {l₁ l₂ : List BenchScore}
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) :
    allRunsVerdict k (l₁ ++ l₂)
      ↔ allRunsVerdict k l₁
        ∧ allRunsVerdict k l₂ :=
  ⟨fun h => ⟨allRuns_of_append_left h hne₁,
      allRuns_of_append_right h hne₂⟩,
   fun h => allRuns_append h.1 h.2⟩

/-- Every listed run inherits the exact
    cost-per-accepted bound from its own verdict:
    no run's cost column is averaged away. -/
theorem allRunsVerdict_cost_per_accepted
    {k : Nat} {l : List BenchScore}
    (hall : allRunsVerdict k l) :
    ∀ a ∈ l, a.spent * k ≤ a.budget * a.accepted :=
  fun a ha =>
    verdict_cost_per_accepted k a (hall.2 a ha)

/-- The per-run claim implies the aggregate claim:
    with a common sealed bound, every run passing at
    floor `k` aggregates to a pass at `k * length`
    (Phase 209 liveness, bridged to Phase 129). -/
theorem allRunsVerdict_imp_aggregateList
    {k bound : Nat} {l : List BenchScore}
    (hall : allRunsVerdict k l)
    (hbound : ∀ a ∈ l, a.sealedStart ≤ bound
      ∧ bound ≤ a.sealedFinal) :
    benchVerdict (k * l.length) (aggregateList l) :=
  benchVerdict_aggregateList_of_all hall.2 hbound

/-- The weighted per-run claim is exactly the
    Phase 129 claim over the runs themselves:
    weights play no part in "every run passed". -/
theorem allWeightedRunsVerdict_iff_map_snd
    (k : Nat) (l : List (Nat × BenchScore)) :
    allWeightedRunsVerdict k l
      ↔ allRunsVerdict k (l.map Prod.snd) := by
  constructor
  · intro h
    refine ⟨fun he => h.1 ?_, fun a ha => ?_⟩
    · cases l with
      | nil => rfl
      | cons p rest => simp at he
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact h.2 p hp
  · intro h
    refine ⟨fun he => h.1 ?_, fun p hp => ?_⟩
    · rw [he]; rfl
    · exact h.2 p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- The weighted per-run claim implies the weighted
    aggregate claim at `k * total weight` (Phase 210
    liveness), whatever the weights — zero included,
    since the claim never consulted them. -/
theorem allWeightedRunsVerdict_imp_weightedAggregateList
    {k bound : Nat} {l : List (Nat × BenchScore)}
    (hall : allWeightedRunsVerdict k l)
    (hbound : ∀ p ∈ l, p.2.sealedStart ≤ bound
      ∧ bound ≤ p.2.sealedFinal) :
    benchVerdict (k * (l.map Prod.fst).sum)
      (weightedAggregateList l) :=
  benchVerdict_weightedAggregateList_of_all hall.2
    hbound

/-- The honest limit, concretely, both compensation
    shapes: the overspending run (150 of 100) and the
    stalled partner (0 accepted) each hide inside a
    passing aggregate while failing the per-run claim
    at floor 8. Aggregate pass is not per-run pass. -/
theorem aggregate_pass_not_allRuns_concrete :
    benchVerdict 24
        (aggregateList
          [⟨8, 8, 0, 150, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩])
      ∧ ¬ allRunsVerdict 8
          [⟨8, 8, 0, 150, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩]
      ∧ benchVerdict 16
          (aggregateList
            [⟨16, 16, 0, 16, 100, 10, 18⟩,
             ⟨0, 0, 0, 0, 100, 10, 18⟩])
      ∧ ¬ allRunsVerdict 8
          [⟨16, 16, 0, 16, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩] := by
  refine ⟨(by
              unfold benchVerdict aggregateList
                aggregateFrom aggregateScore
              decide),
    ?_, (by
              unfold benchVerdict aggregateList
                aggregateFrom aggregateScore
              decide), ?_⟩
  · exact failing_member_kills_allRuns
      (sc := ⟨8, 8, 0, 150, 100, 10, 18⟩) (by simp)
      (by unfold benchVerdict; decide)
  · exact failing_member_kills_allRuns
      (sc := ⟨0, 0, 0, 0, 100, 10, 18⟩) (by simp)
      (by unfold benchVerdict; decide)

/-- The weighted honest limit, concretely: the
    zero-weight dirty run of Phase 210 passes the
    weighted aggregate at floor 8, but the weighted
    per-run claim at floor 8 still fails — exclusion
    from the aggregate is not exclusion from "every
    run passed", and must be disclosed as exclusion. -/
theorem weighted_pass_not_allWeighted_concrete :
    benchVerdict 8
        (weightedAggregateList
          [(1, ⟨8, 8, 0, 8, 100, 10, 18⟩),
           (0, ⟨8, 8, 5, 8, 100, 10, 18⟩)])
      ∧ ¬ allWeightedRunsVerdict 8
          [(1, ⟨8, 8, 0, 8, 100, 10, 18⟩),
           (0, ⟨8, 8, 5, 8, 100, 10, 18⟩)] := by
  refine ⟨(by
              unfold benchVerdict weightedAggregateList
                aggregateList aggregateFrom
                aggregateScore scaleAggregate
              decide), ?_⟩
  intro hall
  have h := hall.2 (0, ⟨8, 8, 5, 8, 100, 10, 18⟩)
    (by simp)
  exact (by unfold benchVerdict; decide :
    ¬ benchVerdict 8 ⟨8, 8, 5, 8, 100, 10, 18⟩) h

/-- The reverse honest limit, concretely: per-run
    pass does not imply aggregate pass without a
    common sealed bound. Two runs each pass at floor
    8 over disjoint sealed windows [0,1] and [10,11];
    the aggregate window is the intersection, which
    regresses, so every aggregate verdict fails. The
    bound hypothesis in the bridge theorems is
    load-bearing. -/
theorem allRuns_pass_aggregate_sealed_fail_concrete :
    allRunsVerdict 8
        [⟨8, 8, 0, 8, 100, 0, 1⟩,
         ⟨8, 8, 0, 8, 100, 10, 11⟩]
      ∧ ¬ benchVerdict 16
          (aggregateList
            [⟨8, 8, 0, 8, 100, 0, 1⟩,
             ⟨8, 8, 0, 8, 100, 10, 11⟩]) := by
  constructor
  · refine ⟨by simp, fun a ha => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil,
        or_false]
      at ha
    cases ha with
    | inl he =>
      rw [he]; unfold benchVerdict; decide
    | inr he =>
      rw [he]; unfold benchVerdict; decide
  · unfold benchVerdict aggregateList aggregateFrom
      aggregateScore
    decide

#print axioms not_allRunsVerdict_iff_empty_or_failing
#print axioms allRunsVerdict_perm
#print axioms allRunsVerdict_append_iff_of_nonempty
#print axioms allRunsVerdict_cost_per_accepted
#print axioms allRunsVerdict_imp_aggregateList
#print axioms allWeightedRunsVerdict_iff_map_snd
#print axioms allWeightedRunsVerdict_imp_weightedAggregateList
#print axioms aggregate_pass_not_allRuns_concrete
#print axioms weighted_pass_not_allWeighted_concrete
#print axioms allRuns_pass_aggregate_sealed_fail_concrete
