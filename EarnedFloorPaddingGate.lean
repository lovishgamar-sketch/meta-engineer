import EarnedFloorBottleneckGate

/-! Phase 237: Earned floor padding gate — padding
or duplicating trials can raise the canonical
floor, but never above the weakest trial already
present.

Phase 236 showed the earned floor is
order-invariant and bottleneck-attained. A natural
gaming question remained: aggregates are sums, so
appending extra trials (or duplicating the whole
run) inflates both aggregate accepted counts —
can padding buy a higher quote? Honestly, partly
yes, and this phase proves exactly where it stops.
Every trial present before padding is still a
member after it, so the padded floor stays under
every original trial's system accepted count
(`earnedFloor_append_le_trial_left`), and likewise
under every appended trial's
(`earnedFloor_append_le_trial_right`): padding is
capped by the weakest trial on either side.
Duplication is the special case
(`earnedFloor_duplicate_le_trial`), and replication
of one trial is capped by that trial
(`earnedFloor_replicate_le_trial`). The cap is
attained when a present trial is under every other
trial and both aggregates
(`earnedFloor_eq_of_weakest_trial`), and a single
trial earns exactly the minimum of its two counts
(`earnedFloor_singleton`).

Honest limit, proved concretely: one winning trial
(system 8 / baseline 7) earns floor 7, duplicating
it raises the floor to 8 — the aggregate baseline
stops binding — and triplicating it still earns
exactly 8, the weakest (only) trial's system count
(`earned_floor_padding_concrete`). So duplication
is NOT harmless at the aggregate margin; it is
capped, not neutralised. That a declared coverage
really is every trial run, with no duplicated or
padded trials smuggled in, each trial judged on
the same sealed tasks, spend one honest unit,
counts faithful, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB.
The v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- Padding cap, original side: appending extra
    trials never lifts the earned floor above any
    trial that was already present. -/
theorem earnedFloor_append_le_trial_left
    {l extra : List Trial} {tr : Trial}
    (hm : tr ∈ l) :
    earnedFloor (l ++ extra)
      ≤ tr.system.accepted :=
  earnedFloor_le_trial (List.mem_append_left extra hm)

/-- Padding cap, appended side: the padded floor
    is also under every appended trial, so a weak
    padding trial drags the cap down with it. -/
theorem earnedFloor_append_le_trial_right
    {l extra : List Trial} {tr : Trial}
    (hm : tr ∈ extra) :
    earnedFloor (l ++ extra)
      ≤ tr.system.accepted :=
  earnedFloor_le_trial (List.mem_append_right l hm)

/-- Duplication cap: repeating the whole run
    cannot lift the floor above any trial in it,
    however much the aggregates inflate. -/
theorem earnedFloor_duplicate_le_trial
    {l : List Trial} {tr : Trial} (hm : tr ∈ l) :
    earnedFloor (l ++ l) ≤ tr.system.accepted :=
  earnedFloor_append_le_trial_left hm

/-- Replication cap: any positive number of copies
    of one trial earns a floor under that trial's
    system accepted count. -/
theorem earnedFloor_replicate_le_trial
    {n : Nat} (hn : 0 < n) (tr : Trial) :
    earnedFloor (List.replicate n tr)
      ≤ tr.system.accepted :=
  earnedFloor_le_trial
    (List.mem_replicate.mpr ⟨Nat.pos_iff_ne_zero.mp hn, rfl⟩)

/-- A single trial earns exactly the minimum of
    its system and baseline accepted counts: both
    aggregates are the trial itself. -/
theorem earnedFloor_singleton (tr : Trial) :
    earnedFloor [tr]
      = min tr.system.accepted
          tr.baseline.accepted := by
  unfold earnedFloor systemRuns baselineRuns
  simp [aggregateList, aggregateFrom]

/-- Cap attainment: if a present trial's system
    count is under every trial in the run and
    under both aggregates, the earned floor is
    exactly that count — the weakest trial is the
    bottleneck, padding or not. -/
theorem earnedFloor_eq_of_weakest_trial
    {complete : List Trial} {tr : Trial}
    (hm : tr ∈ complete)
    (hweak : ∀ t ∈ complete,
      tr.system.accepted ≤ t.system.accepted)
    (hsys : tr.system.accepted
      ≤ (aggregateList
          (systemRuns complete)).accepted)
    (hbase : tr.system.accepted
      ≤ (aggregateList
          (baselineRuns complete)).accepted) :
    earnedFloor complete = tr.system.accepted := by
  apply Nat.le_antisymm (earnedFloor_le_trial hm)
  unfold earnedFloor
  exact le_trialFoldMin (Nat.le_min.mpr ⟨hsys, hbase⟩)
    hweak

/-- Honest limit, concretely: one winning trial
    (system 8 / baseline 7) earns floor 7;
    duplicating it raises the floor to 8 as the
    aggregate baseline stops binding; triplicating
    still earns exactly 8. Padding buys at most
    the weakest trial's system count, never more. -/
theorem earned_floor_padding_concrete :
    earnedFloor
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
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
    ∧ earnedFloor
        (List.replicate 3
          ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩)
      = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

#print axioms earnedFloor_append_le_trial_left
#print axioms earnedFloor_append_le_trial_right
#print axioms earnedFloor_duplicate_le_trial
#print axioms earnedFloor_replicate_le_trial
#print axioms earnedFloor_singleton
#print axioms earnedFloor_eq_of_weakest_trial
#print axioms earned_floor_padding_concrete
