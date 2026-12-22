import EarnedFloorGate

/-! Phase 236: Earned floor bottleneck gate — the
canonical floor is order-invariant and always
attained at a named bottleneck.

Phase 235 computed `earnedFloor complete` as the
minimum of every trial's system accepted count and
the two aggregate accepted counts, and showed the
quotable floors are exactly `0 .. earnedFloor`.
Two reporting loopholes remained. First, a report
could reorder the trials and hope the computed
floor moves. It cannot: the trial fold of minima is
permutation-invariant (`trialFoldMin_perm`), both
aggregates already were (Phase 230,
`aggregateList_perm`), so the earned floor itself
is (`earnedFloor_perm`) — accounting order is not
a degree of freedom in the quote either. Second,
a minimum of many quantities can look abstract;
here it is always attained. The fold either returns
its seed or some member's count
(`trialFoldMin_mem_or_seed`), so the earned floor
is exactly one of: some trial's system accepted
count, the aggregate system's, or the aggregate
baseline's (`earnedFloor_bottleneck`). Every
canonical quote names its bottleneck; there is no
fourth, invented constraint quietly setting it.

Positivity is likewise exact: the earned floor is
positive iff every trial accepted something and
both aggregates did (`earnedFloor_pos_iff`), and
the empty run earns exactly 0
(`earnedFloor_nil`) while carrying no covered
claim at any floor
(`coveredHeadlineClaim_nil_complete_fails`).

Honest limit, proved concretely: two winning
trials earn floor 8 in either order, bottlenecked
by the weaker trial's system count 8 against
aggregates 17 and 15
(`earned_floor_bottleneck_concrete`). This
canonicalises reporting of a score record; it does
not make the record true. That a declared coverage
really is every trial run, each trial was judged
on the same sealed tasks, spend is one honest unit,
counts are faithful, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has
been run against one, and no lower-cost, margin,
or superiority claim is made. -/

/-- The trial fold of minima is
    permutation-invariant: reordering trials
    cannot move the minimum, because each fold
    sits under the seed and under every member
    of the other. -/
theorem trialFoldMin_perm
    {l l' : List Trial} (h : List.Perm l l')
    (b : Nat) :
    l.foldr (fun tr acc =>
        min tr.system.accepted acc) b
      = l'.foldr (fun tr acc =>
          min tr.system.accepted acc) b := by
  apply Nat.le_antisymm
  · apply le_trialFoldMin (trialFoldMin_le_seed l b)
    intro tr hm
    exact trialFoldMin_le_of_mem b
      (h.symm.subset hm)
  · apply le_trialFoldMin (trialFoldMin_le_seed l' b)
    intro tr hm
    exact trialFoldMin_le_of_mem b
      (h.subset hm)

/-- The earned floor is permutation-invariant:
    trial order in the accounting cannot raise
    or lower the canonical quote. -/
theorem earnedFloor_perm
    {complete complete' : List Trial}
    (h : List.Perm complete complete') :
    earnedFloor complete
      = earnedFloor complete' := by
  have hsys : aggregateList (systemRuns complete)
      = aggregateList (systemRuns complete') :=
    aggregateList_perm (h.map Trial.system)
  have hbase :
      aggregateList (baselineRuns complete)
        = aggregateList (baselineRuns complete') :=
    aggregateList_perm (h.map Trial.baseline)
  unfold earnedFloor
  rw [hsys, hbase]
  exact trialFoldMin_perm h _

/-- A fold of minima returns its seed or some
    member's system accepted count — never a
    value nothing in the run produced. -/
theorem trialFoldMin_mem_or_seed
    (l : List Trial) (b : Nat) :
    l.foldr (fun tr acc =>
        min tr.system.accepted acc) b = b
    ∨ ∃ tr ∈ l,
        l.foldr (fun t acc =>
            min t.system.accepted acc) b
          = tr.system.accepted := by
  induction l with
  | nil => exact Or.inl rfl
  | cons tr rest ih =>
    simp only [List.foldr_cons]
    rcases ih with hseed | ⟨t, hm, heq⟩
    · rw [hseed]
      by_cases hle : tr.system.accepted ≤ b
      · exact Or.inr
          ⟨tr, by simp, Nat.min_eq_left hle⟩
      · exact Or.inl
          (Nat.min_eq_right (Nat.le_of_not_le hle))
    · rw [heq]
      by_cases hle :
          tr.system.accepted ≤ t.system.accepted
      · exact Or.inr
          ⟨tr, by simp, Nat.min_eq_left hle⟩
      · exact Or.inr ⟨t, by simp [hm],
          Nat.min_eq_right (Nat.le_of_not_le hle)⟩

/-- Bottleneck attainment: the earned floor is
    exactly some trial's system accepted count,
    the aggregate system's, or the aggregate
    baseline's. The canonical quote always has a
    named bottleneck; no invented fourth
    constraint sets it. -/
theorem earnedFloor_bottleneck
    (complete : List Trial) :
    (∃ tr ∈ complete,
      earnedFloor complete
        = tr.system.accepted)
    ∨ earnedFloor complete
        = (aggregateList
            (systemRuns complete)).accepted
    ∨ earnedFloor complete
        = (aggregateList
            (baselineRuns complete)).accepted := by
  unfold earnedFloor
  rcases trialFoldMin_mem_or_seed complete
      (min (aggregateList
              (systemRuns complete)).accepted
        (aggregateList
          (baselineRuns complete)).accepted)
    with hseed | ⟨tr, hm, heq⟩
  · rw [hseed]
    by_cases hle :
        (aggregateList
            (systemRuns complete)).accepted
          ≤ (aggregateList
              (baselineRuns complete)).accepted
    · exact Or.inr (Or.inl (Nat.min_eq_left hle))
    · exact Or.inr (Or.inr
        (Nat.min_eq_right (Nat.le_of_not_le hle)))
  · exact Or.inl ⟨tr, hm, heq⟩

/-- Positivity is exact: the earned floor is
    positive iff every trial accepted something
    and both aggregates did. One zero anywhere
    in the constraint families earns floor 0. -/
theorem earnedFloor_pos_iff
    (complete : List Trial) :
    0 < earnedFloor complete
    ↔ (∀ tr ∈ complete,
        0 < tr.system.accepted)
      ∧ 0 < (aggregateList
              (systemRuns complete)).accepted
      ∧ 0 < (aggregateList
              (baselineRuns complete)).accepted := by
  constructor
  · intro hpos
    refine ⟨fun tr hm => ?_, ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le hpos
        (earnedFloor_le_trial hm)
    · exact Nat.lt_of_lt_of_le hpos
        (earnedFloor_le_aggregate_system complete)
    · exact Nat.lt_of_lt_of_le hpos
        (earnedFloor_le_aggregate_baseline complete)
  · rintro ⟨htrial, hsys, hbase⟩
    unfold earnedFloor
    exact le_trialFoldMin
      (Nat.le_min.mpr ⟨hsys, hbase⟩) htrial

/-- The empty run earns exactly floor 0: both
    aggregates are the zero record, so the seed
    of the fold is already 0. -/
theorem earnedFloor_nil :
    earnedFloor [] = 0 := by
  decide

/-- The empty complete run carries no covered
    claim at any floor, earned or otherwise:
    the paired verdict refuses empty trials. -/
theorem coveredHeadlineClaim_nil_complete_fails
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)} :
    ¬ coveredHeadlineClaim k tuning heldout
        parts [] :=
  fun h => h.2.1.1 rfl

/-- Honest limit, concretely: two winning trials
    — system 8 / baseline 7 and system 9 /
    baseline 8 — earn floor 8 in either order,
    bottlenecked by the weaker trial's system
    count against aggregates 17 and 15. Order
    moves nothing; the bottleneck is named. -/
theorem earned_floor_bottleneck_concrete :
    earnedFloor
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩,
         ⟨⟨9, 9, 0, 9, 100, 10, 19⟩,
            ⟨8, 9, 0, 9, 100, 10, 19⟩,
            [11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]
      = 8
    ∧ earnedFloor
        [⟨⟨9, 9, 0, 9, 100, 10, 19⟩,
            ⟨8, 9, 0, 9, 100, 10, 19⟩,
            [11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
         ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]
      = 8 := by
  constructor <;> decide

#print axioms trialFoldMin_perm
#print axioms earnedFloor_perm
#print axioms trialFoldMin_mem_or_seed
#print axioms earnedFloor_bottleneck
#print axioms earnedFloor_pos_iff
#print axioms earnedFloor_nil
#print axioms coveredHeadlineClaim_nil_complete_fails
#print axioms earned_floor_bottleneck_concrete
