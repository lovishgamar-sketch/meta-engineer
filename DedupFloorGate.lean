import EarnedFloorPaddingGate

/-! Phase 238: Dedup floor gate — a canonical
floor that duplicate padding cannot raise at all.

Phase 237 proved padding is capped by the weakest
trial, but honestly showed it is not neutralised:
duplicating one winning trial (system 8 / baseline
7) raises the raw earned floor from 7 to 8, because
the aggregate baseline stops binding. Phase 238
removes that gain by construction. `dedupTrials`
keeps one copy of each distinct trial record, and
`dedupEarnedFloor` is the earned floor of the
deduplicated run.

The master law is membership invariance
(`dedupEarnedFloor_eq_of_mem_iff`): two runs
containing exactly the same distinct trials earn
the same deduplicated floor, however often each
trial is repeated or in whatever order. Hence
duplicating the whole run changes nothing
(`dedupEarnedFloor_duplicate`), appending only
trials already present changes nothing
(`dedupEarnedFloor_append_subset`), and any
positive number of copies of one trial earns
exactly `min system baseline`
(`dedupEarnedFloor_replicate`). Deduplication
never inflates the quote either
(`dedupEarnedFloor_le_raw`): the deduplicated
floor is under every trial present and under both
raw aggregates, since deduplicated column sums
never exceed raw ones. On an already-distinct run
it agrees with the raw floor
(`dedupEarnedFloor_of_nodup`), so nothing is lost
when there was no padding to remove.

Honest limit, proved concretely: the Phase 237
trial earns deduplicated floor 7 once, twice, and
three times over, while the raw floor of the
duplicated run is 8 (`dedup_floor_concrete`).
The dual limit is real: trial records carry no
identity beyond their scores and accepted-task
list, so genuinely distinct trials that happen to
record identically are collapsed too — the
deduplicated floor is a conservative quote, not a
reconstruction of how many trials really ran, and
it does not by itself transfer a covered claim
about the raw run. That a declared coverage
really is every trial run, each trial judged on
the same sealed tasks, spend one honest unit,
counts faithful, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has
been run against one, and no lower-cost, margin,
or superiority claim is made. -/

/-- Keep one copy of each distinct trial record
    (the last occurrence); drop exact repeats. -/
def dedupTrials : List Trial → List Trial
  | [] => []
  | tr :: rest =>
    if tr ∈ rest then dedupTrials rest
    else tr :: dedupTrials rest

/-- Deduplication keeps exactly the distinct
    trials present: membership is unchanged. -/
theorem mem_dedupTrials {a : Trial}
    {l : List Trial} :
    a ∈ dedupTrials l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupTrials]
  | cons tr rest ih =>
    by_cases h : tr ∈ rest
    · simp only [dedupTrials, ite_eq_left h,
        List.mem_cons, ih]
      exact ⟨Or.inr, fun ha => ha.elim
        (fun he => he ▸ h) id⟩
    · simp only [dedupTrials, ite_eq_right h,
        List.mem_cons, ih]

/-- The deduplicated run has no repeated trial. -/
theorem nodup_dedupTrials (l : List Trial) :
    (dedupTrials l).Nodup := by
  induction l with
  | nil => simp [dedupTrials]
  | cons tr rest ih =>
    by_cases h : tr ∈ rest
    · simp [dedupTrials, h, ih]
    · simp only [dedupTrials, ite_eq_right h]
      exact List.nodup_cons.mpr
        ⟨fun hm => h (mem_dedupTrials.mp hm), ih⟩

/-- No column sum grows under deduplication:
    dropping repeats only drops non-negative
    summands. -/
theorem sum_map_dedupTrials_le
    (f : Trial → Nat) (l : List Trial) :
    ((dedupTrials l).map f).sum
      ≤ (l.map f).sum := by
  induction l with
  | nil => simp [dedupTrials]
  | cons tr rest ih =>
    by_cases h : tr ∈ rest
    · simp only [dedupTrials, ite_eq_left h,
        List.map_cons, List.sum_cons]
      omega
    · simp only [dedupTrials, ite_eq_right h,
        List.map_cons, List.sum_cons]
      omega

/-- The canonical deduplicated floor: the earned
    floor of the run with exact repeats removed. -/
def dedupEarnedFloor (l : List Trial) : Nat :=
  earnedFloor (dedupTrials l)

/-- Master law: runs with the same distinct
    trials earn the same deduplicated floor,
    regardless of repetition count or order. -/
theorem dedupEarnedFloor_eq_of_mem_iff
    {l m : List Trial}
    (h : ∀ a, a ∈ l ↔ a ∈ m) :
    dedupEarnedFloor l = dedupEarnedFloor m := by
  apply earnedFloor_perm
  exact (List.perm_ext_iff_of_nodup
    (nodup_dedupTrials l)
    (nodup_dedupTrials m)).mpr
    (fun a => by
      rw [mem_dedupTrials, mem_dedupTrials]
      exact h a)

/-- Duplicating the whole run buys exactly
    nothing under the deduplicated floor. -/
theorem dedupEarnedFloor_duplicate
    (l : List Trial) :
    dedupEarnedFloor (l ++ l)
      = dedupEarnedFloor l :=
  dedupEarnedFloor_eq_of_mem_iff
    (fun a => by simp)

/-- Appending only trials already present buys
    exactly nothing either. -/
theorem dedupEarnedFloor_append_subset
    {l extra : List Trial}
    (h : ∀ a ∈ extra, a ∈ l) :
    dedupEarnedFloor (l ++ extra)
      = dedupEarnedFloor l :=
  dedupEarnedFloor_eq_of_mem_iff
    (fun a => by
      simp only [List.mem_append]
      exact ⟨fun ha => ha.elim id (h a),
        Or.inl⟩)

/-- Any positive number of copies of one trial
    earns exactly the minimum of its two counts:
    replication is fully neutralised. -/
theorem dedupEarnedFloor_replicate
    {n : Nat} (hn : 0 < n) (tr : Trial) :
    dedupEarnedFloor (List.replicate n tr)
      = min tr.system.accepted
          tr.baseline.accepted := by
  have h := dedupEarnedFloor_eq_of_mem_iff
    (l := List.replicate n tr) (m := [tr])
    (fun _a => by
      simp [List.mem_replicate,
        Nat.pos_iff_ne_zero.mp hn])
  rw [h]
  show earnedFloor (dedupTrials [tr]) = _
  simp [dedupTrials, earnedFloor_singleton]

/-- The deduplicated floor stays under every
    trial present in the raw run. -/
theorem dedupEarnedFloor_le_trial
    {l : List Trial} {tr : Trial}
    (hm : tr ∈ l) :
    dedupEarnedFloor l ≤ tr.system.accepted :=
  earnedFloor_le_trial (mem_dedupTrials.mpr hm)

/-- Deduplication never inflates the quote: the
    deduplicated floor is at most the raw earned
    floor, since it clears every raw trial and
    both raw aggregates. -/
theorem dedupEarnedFloor_le_raw (l : List Trial) :
    dedupEarnedFloor l ≤ earnedFloor l := by
  apply le_trialFoldMin
  · apply Nat.le_min.mpr
    constructor
    · refine Nat.le_trans
        (earnedFloor_le_aggregate_system _)
        ?_
      rw [(aggregateList_columns _).1,
        (aggregateList_columns _).1]
      simp only [systemRuns, List.map_map]
      exact sum_map_dedupTrials_le _ l
    · refine Nat.le_trans
        (earnedFloor_le_aggregate_baseline _)
        ?_
      rw [(aggregateList_columns _).1,
        (aggregateList_columns _).1]
      simp only [baselineRuns, List.map_map]
      exact sum_map_dedupTrials_le _ l
  · intro tr hm
    exact dedupEarnedFloor_le_trial hm

/-- On an already-distinct run the deduplicated
    floor is the raw floor: nothing is lost when
    there was no padding to remove. -/
theorem dedupEarnedFloor_of_nodup
    {l : List Trial} (hl : l.Nodup) :
    dedupEarnedFloor l = earnedFloor l :=
  earnedFloor_perm
    ((List.perm_ext_iff_of_nodup
      (nodup_dedupTrials l) hl).mpr
      (fun _a => mem_dedupTrials))

/-- Honest limit, concretely: the Phase 237
    winning trial earns deduplicated floor 7
    once, duplicated, and triplicated, while the
    raw floor of the duplicated run is 8.
    Padding gain is removed, at the price of
    collapsing genuinely identical records. -/
theorem dedup_floor_concrete :
    dedupEarnedFloor
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]
      = 7
    ∧ dedupEarnedFloor
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩,
         ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]
      = 7
    ∧ earnedFloor
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩,
         ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]
      = 8
    ∧ dedupEarnedFloor
        (List.replicate 3
          ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩)
      = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms mem_dedupTrials
#print axioms nodup_dedupTrials
#print axioms sum_map_dedupTrials_le
#print axioms dedupEarnedFloor_eq_of_mem_iff
#print axioms dedupEarnedFloor_duplicate
#print axioms dedupEarnedFloor_append_subset
#print axioms dedupEarnedFloor_replicate
#print axioms dedupEarnedFloor_le_trial
#print axioms dedupEarnedFloor_le_raw
#print axioms dedupEarnedFloor_of_nodup
#print axioms dedup_floor_concrete
