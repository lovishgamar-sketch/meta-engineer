import RepetitionGate

/-! Phase 130: Paired trial gate — the quotable
comparative claim, with fresh held-out tasks per
trial.

Phases 124-129 each closed one hole in isolation:
one pass line (124), a fair head-to-head comparison
(125), segment aggregation (126-127), held-out tasks
(128), and no best-of-N cherry-picking (129). But
the measurable claim needs all of them *at once*,
and combining them naively reopens a hole none of
the single phases sees: repetition on the *same*
held-out tasks. After the first trial those tasks
have been seen, so trial two is no longer held out
for the system — yet every earlier predicate still
passes, because Phase 128 checks one run against
one list and Phase 129 never asks which tasks the
runs were on. A system could also beat a baseline
in one quoted pairing and lose every other pairing,
since Phase 125 compares single scores only.

This phase defines the combined claim.
`pairedVerdict k tuning heldout trials` requires:
a non-empty list of trials, tuning disjoint from
held-out, every trial's system score a Phase 128
held-out pass at floor `k` witnessed by its own
accepted-task list, every trial's system score
strictly beating that trial's baseline score
(Phase 125: same budget, same sealed start, no
column worse, a strict edge somewhere), and the
concatenation of all accepted-task lists duplicate
free — no task counted in two trials, so each
trial's accepted work is on tasks no other trial
used. Headline consequences, all proved: the
held-out list must contain at least
`trials.length * k` distinct tasks
(`paired_floor_le_heldout`), so a repeated
floor-1000 claim needs fresh held-out tasks scaling
with the repetition count, not one set replayed;
the system runs form a Phase 129 all-runs pass
(`paired_allRuns`); total accepted work is exactly
the number of distinct accepted tasks and bounded
by the held-out list (`paired_batchAccepted_eq`,
`paired_batchAccepted_le_heldout`); in aggregate
the system accepted at least as much as the
baseline while spending no more, on equal total
budget, with zero total violations
(`paired_batchAccepted_baseline_le`,
`paired_batchSpent_le_baseline`,
`paired_batchBudget_eq`,
`paired_batchViolations_eq_zero`). Each failure
mode kills the claim: an empty trial list, one
trial not strictly beating its baseline, one trial
failing its held-out pass, tuning/held-out overlap,
and — concretely (`paired_trial_concrete`) — two
individually clean, baseline-beating trials that
reuse the same accepted tasks.

Honest scope: this is still bookkeeping over
labels and score records. That a trial's two scores
really came from the same tasks under the same
budget, that accepted-task lists faithfully record
completions, that distinct labels are genuinely
different tasks and unseen content, that the
baseline is a real frontier agent rather than a
strawman, and that the trial list contains every
trial actually run, all remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one,
and no lower-cost or superiority claim is made —
this is the shape such a claim would have to take,
with the fresh-tasks-per-trial clause the earlier
phases were missing.
-/

/-- One paired trial: our system's score, the
    baseline's score on (per benchmark TCB) the
    same tasks and budget, and the distinct
    held-out tasks witnessing the system's
    accepted count. -/
structure Trial where
  system : BenchScore
  baseline : BenchScore
  acceptedTasks : List Nat
deriving DecidableEq, Repr

/-- The quotable comparative claim: non-empty
    trials, tuning disjoint from held-out, every
    trial a held-out pass that strictly beats its
    baseline, and no accepted task reused across
    trials. -/
def pairedVerdict (k : Nat)
    (tuning heldout : List Nat)
    (trials : List Trial) : Prop :=
  trials ≠ []
  ∧ disjointTasks tuning heldout
  ∧ (∀ tr ∈ trials,
      heldoutVerdict k tuning heldout
        tr.acceptedTasks tr.system
      ∧ strictlyBeats tr.system tr.baseline)
  ∧ (trials.flatMap Trial.acceptedTasks).Nodup

/-- The system scores of a trial list, for the
    Phase 129 aggregate columns. -/
def systemRuns (trials : List Trial) :
    List BenchScore :=
  trials.map Trial.system

def baselineRuns (trials : List Trial) :
    List BenchScore :=
  trials.map Trial.baseline

/-- No trials, no claim. -/
theorem paired_empty_fails (k : Nat)
    (tuning heldout : List Nat) :
    ¬ pairedVerdict k tuning heldout [] :=
  fun h => h.1 rfl

/-- Every trial of a passing claim is itself a
    held-out pass strictly beating its baseline:
    the combined claim contains each pairing. -/
theorem paired_member {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial} {tr : Trial}
    (h : pairedVerdict k tuning heldout trials)
    (hm : tr ∈ trials) :
    heldoutVerdict k tuning heldout
        tr.acceptedTasks tr.system
      ∧ strictlyBeats tr.system tr.baseline :=
  h.2.2.1 tr hm

/-- One trial that does not strictly beat its
    baseline kills the whole claim, however clean
    the quoted pairing is. -/
theorem nonbeating_trial_kills_paired {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial} {tr : Trial}
    (hm : tr ∈ trials)
    (hf : ¬ strictlyBeats tr.system tr.baseline) :
    ¬ pairedVerdict k tuning heldout trials :=
  fun h => hf (h.2.2.1 tr hm).2

/-- One trial failing its held-out pass kills the
    whole claim: beating a baseline on leaked or
    padded tasks is not quotable. -/
theorem nonheldout_trial_kills_paired {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial} {tr : Trial}
    (hm : tr ∈ trials)
    (hf : ¬ heldoutVerdict k tuning heldout
      tr.acceptedTasks tr.system) :
    ¬ pairedVerdict k tuning heldout trials :=
  fun h => hf (h.2.2.1 tr hm).1

/-- Tuning/held-out overlap kills the combined
    claim exactly as it killed Phase 128 alone. -/
theorem overlap_kills_paired {k t : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (ht : t ∈ tuning) (hh : t ∈ heldout) :
    ¬ pairedVerdict k tuning heldout trials :=
  fun h => h.2.1 t ht hh

/-- Reused accepted tasks kill the claim: if the
    concatenated witness has a duplicate, some task
    was counted in two trials (or twice in one),
    and the later trial was not held out on it. -/
theorem reused_tasks_kill_paired {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (hrep : ¬ (trials.flatMap
      Trial.acceptedTasks).Nodup) :
    ¬ pairedVerdict k tuning heldout trials :=
  fun h => hrep h.2.2.2

/-- The system runs of a passing claim form a
    Phase 129 all-runs pass: the combined claim
    really contains the repetition claim. -/
theorem paired_allRuns {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    allRunsVerdict k (systemRuns trials) := by
  refine ⟨?_, ?_⟩
  · intro he
    cases trials with
    | nil => exact h.1 rfl
    | cons a l => simp [systemRuns] at he
  · intro sc hm
    simp only [systemRuns, List.mem_map] at hm
    obtain ⟨tr, htr, rfl⟩ := hm
    exact (h.2.2.1 tr htr).1.1

/-- Total accepted work is exactly the number of
    distinct accepted tasks across all trials: the
    no-reuse clause makes the witness count the
    aggregate column, with nothing double counted. -/
theorem paired_batchAccepted_eq {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    batchAccepted (systemRuns trials)
      = (trials.flatMap Trial.acceptedTasks).length := by
  induction trials with
  | nil => rfl
  | cons a l ih =>
    have ha := (h.2.2.1 a (by simp)).1
    have hl : pairedVerdict k tuning heldout l
        ∨ l = [] := by
      cases l with
      | nil => exact Or.inr rfl
      | cons b l' =>
        refine Or.inl ⟨by simp, h.2.1, ?_, ?_⟩
        · intro tr hm
          exact h.2.2.1 tr (by simp [hm])
        · have hnd := h.2.2.2
          simp only [List.flatMap_cons] at hnd
          exact (List.nodup_append.mp hnd).2.1
    have ih' : batchAccepted (systemRuns l)
        = (l.flatMap Trial.acceptedTasks).length := by
      cases hl with
      | inl hl => exact ih hl
      | inr hl => simp [hl, systemRuns, batchAccepted]
    simp only [systemRuns, batchAccepted,
      List.map_cons, List.sum_cons,
      List.flatMap_cons, List.length_append] at ih' ⊢
    have hlen : a.acceptedTasks.length
        = a.system.accepted := ha.2.2.2.2
    omega

/-- Total accepted work is bounded by the held-out
    list: distinct accepted tasks drawn from it
    cannot outnumber it, across all trials. -/
theorem paired_batchAccepted_le_heldout {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    batchAccepted (systemRuns trials)
      ≤ heldout.length := by
  rw [paired_batchAccepted_eq h]
  apply List.Nodup.length_le_of_subset h.2.2.2
  intro t ht
  simp only [List.mem_flatMap] at ht
  obtain ⟨tr, htr, ht⟩ := ht
  exact (h.2.2.1 tr htr).1.2.2.2.1 t ht

/-- Headline bound: a passing claim needs at least
    `trials.length * k` distinct held-out tasks.
    Repetition cannot replay one held-out set:
    fresh tasks must scale with the trial count,
    so a repeated floor-1000 claim needs thousands
    of distinct held-out tasks, not one thousand
    seen again. -/
theorem paired_floor_le_heldout {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    trials.length * k ≤ heldout.length := by
  have hge := allRuns_batchAccepted_ge
    (runs := systemRuns trials)
    (fun sc hm => (paired_allRuns h).2 sc hm)
  have hlen : (systemRuns trials).length
      = trials.length := by simp [systemRuns]
  have hle := paired_batchAccepted_le_heldout h
  rw [hlen] at hge
  omega

/-- Aggregate comparison, accepted column: over
    all trials the system accepted at least as
    much as the baseline. -/
theorem paired_batchAccepted_baseline_le {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    batchAccepted (baselineRuns trials)
      ≤ batchAccepted (systemRuns trials) := by
  induction trials with
  | nil => simp [baselineRuns, systemRuns,
      batchAccepted]
  | cons a l ih =>
    have ha := (h.2.2.1 a (by simp)).2.1
    have hl : ∀ tr ∈ l,
        heldoutVerdict k tuning heldout
            tr.acceptedTasks tr.system
          ∧ strictlyBeats tr.system tr.baseline :=
      fun tr hm => h.2.2.1 tr (by simp [hm])
    have ih' : batchAccepted (baselineRuns l)
        ≤ batchAccepted (systemRuns l) := by
      by_cases hlne : l = []
      · subst hlne; simp [baselineRuns, systemRuns,
          batchAccepted]
      · exact ih ⟨hlne, h.2.1, hl, by
          have hnd := h.2.2.2
          simp only [List.flatMap_cons] at hnd
          exact (List.nodup_append.mp hnd).2.1⟩
    simp only [baselineRuns, systemRuns,
      batchAccepted, List.map_cons, List.sum_cons]
      at ih' ⊢
    have := ha.2.2.1
    omega

/-- Aggregate comparison, spend column: over all
    trials the system spent no more than the
    baseline. Together with the accepted column
    this is the aggregate cost-per-accepted shape,
    earned per trial, not on one quoted pairing. -/
theorem paired_batchSpent_le_baseline {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    batchSpent (systemRuns trials)
      ≤ batchSpent (baselineRuns trials) := by
  induction trials with
  | nil => simp [baselineRuns, systemRuns,
      batchSpent]
  | cons a l ih =>
    have ha := (h.2.2.1 a (by simp)).2.1
    have hl : ∀ tr ∈ l,
        heldoutVerdict k tuning heldout
            tr.acceptedTasks tr.system
          ∧ strictlyBeats tr.system tr.baseline :=
      fun tr hm => h.2.2.1 tr (by simp [hm])
    have ih' : batchSpent (systemRuns l)
        ≤ batchSpent (baselineRuns l) := by
      by_cases hlne : l = []
      · subst hlne; simp [baselineRuns, systemRuns,
          batchSpent]
      · exact ih ⟨hlne, h.2.1, hl, by
          have hnd := h.2.2.2
          simp only [List.flatMap_cons] at hnd
          exact (List.nodup_append.mp hnd).2.1⟩
    simp only [baselineRuns, systemRuns,
      batchSpent, List.map_cons, List.sum_cons]
      at ih' ⊢
    have := ha.2.2.2.1
    omega

/-- Aggregate fairness: total budget is equal on
    both sides, so the aggregate comparison was
    not bought with a bigger total budget. -/
theorem paired_batchBudget_eq {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    batchBudget (systemRuns trials)
      = batchBudget (baselineRuns trials) := by
  induction trials with
  | nil => rfl
  | cons a l ih =>
    have ha := (h.2.2.1 a (by simp)).2.1
    have hl : ∀ tr ∈ l,
        heldoutVerdict k tuning heldout
            tr.acceptedTasks tr.system
          ∧ strictlyBeats tr.system tr.baseline :=
      fun tr hm => h.2.2.1 tr (by simp [hm])
    have ih' : batchBudget (systemRuns l)
        = batchBudget (baselineRuns l) := by
      by_cases hlne : l = []
      · subst hlne; simp [baselineRuns, systemRuns,
          batchBudget]
      · exact ih ⟨hlne, h.2.1, hl, by
          have hnd := h.2.2.2
          simp only [List.flatMap_cons] at hnd
          exact (List.nodup_append.mp hnd).2.1⟩
    simp only [baselineRuns, systemRuns,
      batchBudget, List.map_cons, List.sum_cons]
      at ih' ⊢
    have := ha.1
    omega

/-- Aggregate safety: total system violations over
    all trials are exactly zero. -/
theorem paired_batchViolations_eq_zero {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    batchViolations (systemRuns trials) = 0 :=
  allRuns_batchViolations_eq_zero
    (fun sc hm => (paired_allRuns h).2 sc hm)

/-- Lowering the floor preserves a paired claim;
    the floor cannot be raised after the trials to
    manufacture a stronger claim than was earned. -/
theorem paired_floor_monotone {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k₂ tuning heldout trials) :
    pairedVerdict k₁ tuning heldout trials :=
  ⟨h.1, h.2.1,
    fun tr hm =>
      ⟨⟨verdict_floor_monotone k₁ k₂ hk tr.system
          (h.2.2.1 tr hm).1.1,
        (h.2.2.1 tr hm).1.2⟩,
       (h.2.2.1 tr hm).2⟩,
    h.2.2.2⟩

/-- Concretely: two trials, system accepted 2
    spent 4 against baseline accepted 2 spent 6
    (same budget 10, same sealed start 10) on
    disjoint accepted tasks [1, 2] and [3, 4] from
    held-out [1, 2, 3, 4] with tuning [9], is a
    paired pass at floor 2 — while the same two
    scores reusing tasks [1, 2] in both trials,
    each trial individually a held-out pass
    strictly beating its baseline, is not. The
    earlier predicates cannot tell these apart;
    this one can. -/
theorem paired_trial_concrete :
    pairedVerdict 2 [9] [1, 2, 3, 4]
      [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
       ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]
    ∧ ¬ pairedVerdict 2 [9] [1, 2, 3, 4]
      [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
       ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩] := by
  constructor
  · refine ⟨by simp, ?_, ?_, by decide⟩
    · intro t ht
      simp at ht
      rw [ht]; decide
    · intro tr hm
      simp at hm
      rcases hm with rfl | rfl <;>
        refine ⟨⟨⟨by decide, rfl, by decide, by decide,
            by decide⟩, ?_, by decide, ?_, rfl⟩,
          ⟨⟨rfl, rfl, by decide, by decide, by decide,
            by decide, by decide⟩, Or.inr (by decide)⟩⟩
      · intro t ht
        simp at ht
        rw [ht]; decide
      · intro t ht
        simp at ht
        rcases ht with rfl | rfl <;> decide
      · intro t ht
        simp at ht
        rw [ht]; decide
      · intro t ht
        simp at ht
        rcases ht with rfl | rfl <;> decide
  · exact reused_tasks_kill_paired (by decide)
