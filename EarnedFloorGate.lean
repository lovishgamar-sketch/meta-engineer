import CoveredClaimFloorGate

/-! Phase 235: Earned floor gate — the quotable
claim has one canonical greatest floor, computed
from the complete run, attained whenever any floor
is quotable, and its successor never is.

Phase 234 showed the floor of
`coveredHeadlineClaim` is monotone downward and
bounded, but a report could still quote any weaker
floor it liked, or argue about which floor the run
"really" earned. Phase 235 removes that choice.
`earnedFloor complete` is the minimum of every
trial's system accepted count and the two
aggregate accepted counts (system and baseline) —
exactly the three families of floor constraints
the covered claim imposes, nothing else.

Three laws make it canonical. First, it respects
every constraint (`earnedFloor_le_trial`,
`earnedFloor_le_aggregate_system`,
`earnedFloor_le_aggregate_baseline`). Second, no
quotable floor exceeds it
(`coveredHeadlineClaim_floor_le_earned`): a claim
at `k` forces `k` under each trial, the aggregate
system, and the aggregate baseline, hence under
their minimum. Third, it is attained
(`coveredHeadlineClaim_earned_of_any`): if the
claim holds at any floor at all, weakening to
floor 0 and then upgrading each verdict clause to
`earnedFloor` — legal because the earned floor is
under every accepted count it must clear — gives
the claim at exactly `earnedFloor`. Together:
the set of quotable floors, when non-empty, is
`0 .. earnedFloor`, its greatest element is
computed from the run alone, and
`earnedFloor + 1` is never quotable
(`coveredHeadlineClaim_earned_succ_fails`).
A report quoting a floor must quote this one or
a weaker one; there is no stronger honest quote
and no ambiguity about the strongest.

Honest limit, proved concretely: on the Phase 234
winning trial the earned floor computes to
exactly 7, the claim holds there, and floor 8 —
the successor — fails
(`earned_floor_concrete`). This canonicalises
reporting of a score record; it does not make the
record true. That a declared coverage really is
every trial run, each trial was judged on the
same sealed tasks, spend is one honest unit,
counts are faithful, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- The canonical greatest quotable floor of a
    complete run: the minimum of every trial's
    system accepted count and the aggregate
    system and baseline accepted counts. -/
def earnedFloor (complete : List Trial) : Nat :=
  complete.foldr
    (fun tr acc => min tr.system.accepted acc)
    (min (aggregateList
            (systemRuns complete)).accepted
      (aggregateList
        (baselineRuns complete)).accepted)

/-- A fold of minima never exceeds its seed. -/
theorem trialFoldMin_le_seed
    (l : List Trial) (b : Nat) :
    l.foldr (fun tr acc =>
        min tr.system.accepted acc) b ≤ b := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons tr rest ih =>
    simp only [List.foldr_cons]
    exact Nat.le_trans (Nat.min_le_right _ _) ih

/-- A fold of minima never exceeds any member's
    system accepted count. -/
theorem trialFoldMin_le_of_mem
    {l : List Trial} {tr : Trial} (b : Nat)
    (hm : tr ∈ l) :
    l.foldr (fun t acc =>
        min t.system.accepted acc) b
      ≤ tr.system.accepted := by
  induction l with
  | nil => cases hm
  | cons t rest ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp hm with
    | inl h =>
      subst h
      exact Nat.min_le_left _ _
    | inr h =>
      exact Nat.le_trans (Nat.min_le_right _ _)
        (ih h)

/-- Anything under the seed and under every
    member is under the fold of minima. -/
theorem le_trialFoldMin
    {k b : Nat} {l : List Trial}
    (hb : k ≤ b)
    (hm : ∀ tr ∈ l, k ≤ tr.system.accepted) :
    k ≤ l.foldr (fun tr acc =>
        min tr.system.accepted acc) b := by
  induction l with
  | nil => exact hb
  | cons tr rest ih =>
    simp only [List.foldr_cons]
    exact Nat.le_min.mpr
      ⟨hm tr (by simp),
        ih (fun t ht => hm t (by simp [ht]))⟩

/-- The earned floor is under every trial's
    system accepted count in the complete run. -/
theorem earnedFloor_le_trial
    {complete : List Trial} {tr : Trial}
    (hm : tr ∈ complete) :
    earnedFloor complete ≤ tr.system.accepted :=
  trialFoldMin_le_of_mem _ hm

/-- The earned floor is under the aggregate
    system's accepted count. -/
theorem earnedFloor_le_aggregate_system
    (complete : List Trial) :
    earnedFloor complete
      ≤ (aggregateList
          (systemRuns complete)).accepted :=
  Nat.le_trans (trialFoldMin_le_seed _ _)
    (Nat.min_le_left _ _)

/-- The earned floor is under the aggregate
    baseline's accepted count. -/
theorem earnedFloor_le_aggregate_baseline
    (complete : List Trial) :
    earnedFloor complete
      ≤ (aggregateList
          (baselineRuns complete)).accepted :=
  Nat.le_trans (trialFoldMin_le_seed _ _)
    (Nat.min_le_right _ _)

/-- No quotable floor exceeds the earned floor:
    a claim at `k` puts `k` under every trial,
    the aggregate system, and the aggregate
    baseline, hence under their minimum. -/
theorem coveredHeadlineClaim_floor_le_earned
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k tuning heldout
      parts complete) :
    k ≤ earnedFloor complete := by
  apply le_trialFoldMin
  · exact Nat.le_min.mpr ⟨h.2.2.1.1, h.2.2.2.1.1⟩
  · intro tr hm
    exact (h.2.1.2.2.1 tr hm).1.1.1

/-- Upgrading a verdict's floor is legal exactly
    when the new floor is under the accepted
    count: every other clause is floor-free. -/
theorem benchVerdict_upgrade
    {k : Nat} {sc : BenchScore}
    (h : benchVerdict 0 sc)
    (hk : k ≤ sc.accepted) :
    benchVerdict k sc :=
  ⟨hk, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The earned floor is attained: if the covered
    claim holds at any floor, it holds at exactly
    `earnedFloor complete`. Weaken to floor 0,
    then upgrade every verdict clause, each
    upgrade licensed by the earned floor sitting
    under the accepted count it must clear. -/
theorem coveredHeadlineClaim_earned_of_any
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k tuning heldout
      parts complete) :
    coveredHeadlineClaim (earnedFloor complete)
      tuning heldout parts complete := by
  have h0 := coveredHeadlineClaim_floor_mono
    (Nat.zero_le k) h
  refine ⟨h0.1, ⟨h0.2.1.1, h0.2.1.2.1, ?_,
      h0.2.1.2.2.2⟩, ?_⟩
  · intro tr hm
    obtain ⟨hheld, hbeat⟩ := h0.2.1.2.2.1 tr hm
    exact ⟨⟨benchVerdict_upgrade hheld.1
              (earnedFloor_le_trial hm),
            hheld.2.1, hheld.2.2.1, hheld.2.2.2.1,
            hheld.2.2.2.2⟩, hbeat⟩
  · exact ⟨benchVerdict_upgrade h0.2.2.1
              (earnedFloor_le_aggregate_system _),
            benchVerdict_upgrade h0.2.2.2.1
              (earnedFloor_le_aggregate_baseline _),
            h0.2.2.2.2.1, h0.2.2.2.2.2⟩

/-- The successor of the earned floor is never
    quotable, unconditionally: a claim there would
    put `earnedFloor + 1` under the earned floor.
    The strongest honest quote is unique and
    sharp, with no existence assumption needed. -/
theorem coveredHeadlineClaim_earned_succ_fails
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial} :
    ¬ coveredHeadlineClaim (earnedFloor complete + 1)
        tuning heldout parts complete := by
  intro hsucc
  have hle :=
    coveredHeadlineClaim_floor_le_earned hsucc
  omega

/-- Quotable floors are exactly `0 .. earnedFloor`
    once any floor is quotable: every floor up to
    the earned floor carries the claim, and no
    floor above it does. Reporting has one
    canonical strongest quote. -/
theorem coveredHeadlineClaim_floor_iff_le_earned
    {k k₀ : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k₀ tuning heldout
      parts complete) :
    coveredHeadlineClaim k tuning heldout
        parts complete
      ↔ k ≤ earnedFloor complete :=
  ⟨coveredHeadlineClaim_floor_le_earned,
    fun hk => coveredHeadlineClaim_floor_mono hk
      (coveredHeadlineClaim_earned_of_any h)⟩

/-- Honest limit, concretely: on the Phase 234
    winning trial the earned floor computes to
    exactly 7 — the minimum of system 8, aggregate
    system 8, aggregate baseline 7 — the claim
    holds at that computed floor, and its
    successor 8 fails. The canonical quote is
    computed, attained, and sharp. -/
theorem earned_floor_concrete :
    earnedFloor
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩] = 7
    ∧ coveredHeadlineClaim 7 []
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
            [1, 2, 3, 4, 5, 6, 7, 8]⟩] :=
  ⟨by decide, covered_claim_floor_sharp_concrete.1,
    covered_claim_floor_sharp_concrete.2⟩

#print axioms trialFoldMin_le_seed
#print axioms trialFoldMin_le_of_mem
#print axioms le_trialFoldMin
#print axioms earnedFloor_le_trial
#print axioms earnedFloor_le_aggregate_system
#print axioms earnedFloor_le_aggregate_baseline
#print axioms coveredHeadlineClaim_floor_le_earned
#print axioms benchVerdict_upgrade
#print axioms coveredHeadlineClaim_earned_of_any
#print axioms coveredHeadlineClaim_earned_succ_fails
#print axioms coveredHeadlineClaim_floor_iff_le_earned
#print axioms earned_floor_concrete
