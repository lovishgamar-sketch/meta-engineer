import StagePairedCoverageGate

/-! Phase 234: Covered claim floor gate — the
quotable claim's floor is earned, bounded, and
sharp; it cannot be inflated after the trials.

Phase 233 bundled coverage, the per-trial paired
verdict, and the aggregate headline into
`coveredHeadlineClaim`, but left its floor `k`
unexamined: a report could quote the claim at a
floor higher than the trials earned, or present
two different stage accountings of one complete
run as if they were two different claims.
Phase 234 closes both gaps.

Weakening the floor preserves the whole claim
(`coveredHeadlineClaim_floor_mono`), by the
paired and headline floor monotonicities of
Phases 129 and 122 — so an easier floor is
always honestly quotable. The converse direction
is refused: the floor is bounded by the held-out
list itself (`coveredHeadlineClaim_floor_le_heldout`),
since every trial in a non-empty complete run is
a held-out pass, and by the aggregate baseline's
accepted count
(`coveredHeadlineClaim_floor_le_baseline`), since
the headline's baseline passed the same floor.
A floor-1000 claim needs 1,000 distinct held-out
tasks and a baseline that also accepted 1,000;
no relabelling of a small run reaches it. The
claim also carries tuning/held-out disjointness
(`coveredHeadlineClaim_disjoint`), so a leaked
task can never sit inside a quotable claim.

Two stage lists covering the same complete run
carry exactly the same claim
(`coveredHeadlineClaim_stage_unique`): restaging
one run under a second accounting is not a
second result, and no accounting passes where
another fails.

Honest limit, proved concretely and sharply:
the single winning trial of Phase 233 carries
the full covered claim at floor 7, and the same
parts and complete run fail it at floor 8
(`covered_claim_floor_sharp_concrete`) — the
paired verdict still passes there, but the
aggregate baseline accepted only 7, so the
headline refuses the inflated floor. The floor
in a quote is therefore a proved quantity, not
a dial. That a declared coverage really is
every trial run, each trial was judged on the
same sealed tasks, spend is one honest unit,
counts are faithful, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- Weakening the floor preserves the quotable
    claim, coverage included: a claim earned at a
    harder floor is honestly quotable at any
    easier one. -/
theorem coveredHeadlineClaim_floor_mono
    {k k' : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (hk : k ≤ k')
    (h : coveredHeadlineClaim k' tuning heldout
      parts complete) :
    coveredHeadlineClaim k tuning heldout
      parts complete :=
  ⟨h.1, paired_floor_monotone hk h.2.1,
    headlineWin_floor_mono hk h.2.2⟩

/-- The claim's floor cannot exceed the held-out
    list: the complete run is non-empty, and its
    head trial is a held-out pass at that floor. -/
theorem coveredHeadlineClaim_floor_le_heldout
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k tuning heldout
      parts complete) :
    k ≤ heldout.length := by
  cases complete with
  | nil => exact absurd rfl h.2.1.1
  | cons tr rest =>
    exact heldout_floor_le_length
      (h.2.1.2.2.1 tr (by simp)).1

/-- The claim's floor cannot exceed the aggregate
    baseline's accepted count: the baseline passed
    the same floor, so inflating the floor past
    what the baseline accepted kills the headline
    even when the system cleared it. -/
theorem coveredHeadlineClaim_floor_le_baseline
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k tuning heldout
      parts complete) :
    k ≤ (aggregateList
      (baselineRuns complete)).accepted :=
  h.2.2.2.1.1

/-- A quotable claim carries tuning/held-out
    disjointness: no task that was tuned on can
    sit inside the held-out list of a claim. -/
theorem coveredHeadlineClaim_disjoint
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k tuning heldout
      parts complete) :
    disjointTasks tuning heldout :=
  h.2.1.2.1

/-- Two stage lists covering the same complete
    run carry exactly the same quotable claim:
    restaging one run is not a second result, and
    no second accounting passes where the first
    fails. -/
theorem coveredHeadlineClaim_stage_unique
    {k : Nat} {tuning heldout : List Nat}
    {parts parts' : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : StageCoverage parts complete)
    (h' : StageCoverage parts' complete) :
    coveredHeadlineClaim k tuning heldout
        parts complete
      ↔ coveredHeadlineClaim k tuning heldout
          parts' complete :=
  ⟨fun hc => ⟨h', hc.2.1, hc.2.2⟩,
    fun hc => ⟨h, hc.2.1, hc.2.2⟩⟩

/-- Honest limit, concretely and sharply: one
    winning trial — system accepted 8 spent 8,
    baseline accepted 7 spent 8, same budget —
    carries the full covered claim at floor 7,
    and the identical parts and complete run fail
    it at floor 8, because the aggregate baseline
    accepted only 7. The quoted floor is earned
    and sharp, not a dial a report can turn up. -/
theorem covered_claim_floor_sharp_concrete :
    coveredHeadlineClaim 7 []
        [1, 2, 3, 4, 5, 6, 7, 8]
        [(1, 1,
          [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩])]
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]
    ∧ ¬ coveredHeadlineClaim 8 []
        [1, 2, 3, 4, 5, 6, 7, 8]
        [(1, 1,
          [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩])]
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩] := by
  constructor
  · refine ⟨by simp [StageCoverage, stageTrials],
      ⟨by decide, ?_, ?_, by decide⟩,
      ⟨⟨by decide, by decide, by decide,
          by decide, by decide⟩,
        ⟨by decide, by decide, by decide,
          by decide, by decide⟩,
        by decide, by
          show (8 : Nat) * 7 < 8 * 8
          decide⟩⟩
    · intro t ht
      cases ht
    · intro tr hm
      simp only [List.mem_singleton] at hm
      subst hm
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
  · intro h
    have hfloor :=
      coveredHeadlineClaim_floor_le_baseline h
    simp [baselineRuns, aggregateList,
      aggregateFrom] at hfloor

#print axioms coveredHeadlineClaim_floor_mono
#print axioms coveredHeadlineClaim_floor_le_heldout
#print axioms coveredHeadlineClaim_floor_le_baseline
#print axioms coveredHeadlineClaim_disjoint
#print axioms coveredHeadlineClaim_stage_unique
#print axioms covered_claim_floor_sharp_concrete
