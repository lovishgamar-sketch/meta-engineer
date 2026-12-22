import PairedTrialGate

/-! Phase 131: Pre-registration gate — the claim's
parameters are fixed before the trials, not fitted
after them.

Phase 130 fixed the shape of a quotable comparative
claim, but every parameter in it — the floor `k`,
the tuning/held-out split, the number of trials,
the per-trial budget — could still be chosen after
seeing the results. Lower the floor until the runs
pass, drop the losing trial from the list, shrink
the held-out list to the tasks that happened to be
accepted, or quote a budget larger than the one
announced: each produces a true Phase 130 verdict
that measures nothing, because the pass line moved
to meet the data (HARKing).

This phase binds the claim to a commitment made
beforehand. A `Commitment` records the floor, the
tuning list, the held-out list, the exact trial
count, and the exact per-trial budget.
`preregisteredVerdict c trials` requires a Phase
130 paired pass at exactly the committed parameters,
exactly the committed number of trials (no dropping
a loser, no padding with extra wins), every trial
run at exactly the committed budget, and positive
floor and trial count (a floor-0 or zero-trial
commitment is vacuous and quotable as nothing).
Proved consequences: the trial count and each
budget are forced (`preregistered_trial_count`,
`preregistered_trial_budget`), total budget is
exactly `trialCount * budget`
(`preregistered_total_budget`), the held-out list
needs at least `trialCount * floor` distinct tasks
(`preregistered_floor_le_heldout` — the Phase 130
bound with committed numbers), a trial list of any
other length fails however clean its members
(`wrong_trial_count_fails`), an off-budget trial
fails (`off_budget_trial_fails`), and the claim
still contains the all-runs pass and zero total
violations. Concretely
(`preregistration_concrete`), the Phase 130 example
passes its honest commitment, yet the same trials
fail a commitment to three trials and fail a
commitment to floor 3 — parameters fitted after the
fact are exactly the ones this predicate refuses
to retro-fit.

Honest scope: this binds a claim to a commitment
record; it does not prove the record was made
before the trials. Timestamping / hashing the
commitment into a public log before running, the
commitment naming a real frontier baseline, and
all Phase 130 TCB (same tasks in practice, faithful
records, distinct labels being unseen tasks, the
trial list containing every trial run) remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has been run
against one, and no lower-cost or superiority
claim is made.
-/

/-- The pre-registered parameters of a comparative
    claim, fixed before any trial runs. -/
structure Commitment where
  floor : Nat
  tuning : List Nat
  heldout : List Nat
  trialCount : Nat
  budget : Nat
deriving DecidableEq, Repr

/-- The quotable claim under a commitment: a Phase
    130 paired pass at exactly the committed floor
    and split, exactly the committed number of
    trials, every trial at exactly the committed
    budget, with positive floor and trial count. -/
def preregisteredVerdict (c : Commitment)
    (trials : List Trial) : Prop :=
  0 < c.floor
  ∧ 0 < c.trialCount
  ∧ trials.length = c.trialCount
  ∧ (∀ tr ∈ trials, tr.system.budget = c.budget)
  ∧ pairedVerdict c.floor c.tuning c.heldout trials

/-- A vacuous floor commits to nothing and passes
    nothing quotable. -/
theorem zero_floor_fails (c : Commitment)
    (trials : List Trial) (h : c.floor = 0) :
    ¬ preregisteredVerdict c trials :=
  fun hv => by have := hv.1; omega

/-- A zero-trial commitment passes nothing. -/
theorem zero_trial_count_fails (c : Commitment)
    (trials : List Trial) (h : c.trialCount = 0) :
    ¬ preregisteredVerdict c trials :=
  fun hv => by have := hv.2.1; omega

/-- No dropping a losing trial and no padding with
    extra wins: any trial list whose length differs
    from the commitment fails, however clean. -/
theorem wrong_trial_count_fails {c : Commitment}
    {trials : List Trial}
    (h : trials.length ≠ c.trialCount) :
    ¬ preregisteredVerdict c trials :=
  fun hv => h hv.2.2.1

/-- The trial count of a passing claim is exactly
    the committed count. -/
theorem preregistered_trial_count {c : Commitment}
    {trials : List Trial}
    (h : preregisteredVerdict c trials) :
    trials.length = c.trialCount :=
  h.2.2.1

/-- One trial run off the committed budget kills
    the claim: the budget cannot be inflated (or
    quietly shrunk) after the fact. -/
theorem off_budget_trial_fails {c : Commitment}
    {trials : List Trial} {tr : Trial}
    (hm : tr ∈ trials)
    (hb : tr.system.budget ≠ c.budget) :
    ¬ preregisteredVerdict c trials :=
  fun hv => hb (hv.2.2.2.1 tr hm)

/-- Every trial of a passing claim ran at exactly
    the committed budget; by Phase 125 dominance
    the baseline trial did too. -/
theorem preregistered_trial_budget {c : Commitment}
    {trials : List Trial} {tr : Trial}
    (h : preregisteredVerdict c trials)
    (hm : tr ∈ trials) :
    tr.system.budget = c.budget
    ∧ tr.baseline.budget = c.budget := by
  have hsys := h.2.2.2.1 tr hm
  have hdom := (paired_member h.2.2.2.2 hm).2.1
  exact ⟨hsys, hdom.1 ▸ hsys⟩

/-- Total budget is forced: exactly
    `trialCount * budget`, so the aggregate spend
    comparison was bought with exactly the
    pre-registered total, no more. -/
theorem preregistered_total_budget {c : Commitment}
    {trials : List Trial}
    (h : preregisteredVerdict c trials) :
    batchBudget (systemRuns trials)
      = c.trialCount * c.budget := by
  have aux : ∀ ts : List Trial,
      (∀ tr ∈ ts, tr.system.budget = c.budget) →
      batchBudget (systemRuns ts)
        = ts.length * c.budget := by
    intro ts
    induction ts with
    | nil => intro _; simp [batchBudget, systemRuns]
    | cons a l ih =>
      intro hb
      have ih' := ih (fun tr hm => hb tr (by simp [hm]))
      simp only [systemRuns, batchBudget,
        List.map_cons, List.sum_cons,
        List.length_cons] at ih' ⊢
      rw [hb a (by simp), ih', Nat.succ_mul]
      omega
  rw [aux trials h.2.2.2.1, h.2.2.1]

/-- Headline bound with committed numbers: the
    held-out list needs at least
    `trialCount * floor` distinct tasks. A
    pre-registered repeated floor-1000 claim needs
    fresh held-out tasks scaling with the committed
    trial count, fixed before running. -/
theorem preregistered_floor_le_heldout
    {c : Commitment} {trials : List Trial}
    (h : preregisteredVerdict c trials) :
    c.trialCount * c.floor ≤ c.heldout.length := by
  have := paired_floor_le_heldout h.2.2.2.2
  rw [h.2.2.1] at this
  exact this

/-- The pre-registered claim contains the Phase
    129 all-runs pass at the committed floor. -/
theorem preregistered_allRuns {c : Commitment}
    {trials : List Trial}
    (h : preregisteredVerdict c trials) :
    allRunsVerdict c.floor (systemRuns trials) :=
  paired_allRuns h.2.2.2.2

/-- Total system violations are exactly zero. -/
theorem preregistered_violations_eq_zero
    {c : Commitment} {trials : List Trial}
    (h : preregisteredVerdict c trials) :
    batchViolations (systemRuns trials) = 0 :=
  paired_batchViolations_eq_zero h.2.2.2.2

/-- Aggregate spend no more than the baseline, on
    exactly the committed total budget: the
    cost-column shape, with parameters that could
    not be fitted afterwards. -/
theorem preregistered_spent_le_baseline
    {c : Commitment} {trials : List Trial}
    (h : preregisteredVerdict c trials) :
    batchSpent (systemRuns trials)
      ≤ batchSpent (baselineRuns trials) :=
  paired_batchSpent_le_baseline h.2.2.2.2

/-- Concretely: the Phase 130 two-trial example
    passes its honest commitment (floor 2, tuning
    [9], held-out [1, 2, 3, 4], 2 trials, budget
    10), yet the identical trials fail a commitment
    to 3 trials (a dropped loser cannot be hidden)
    and fail a commitment to floor 3 (the floor
    cannot be raised after seeing accepted = 2, and
    symmetrically a lower floor would have had to
    be the committed one). -/
theorem preregistration_concrete :
    preregisteredVerdict
        ⟨2, [9], [1, 2, 3, 4], 2, 10⟩
        [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
         ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]
    ∧ ¬ preregisteredVerdict
        ⟨2, [9], [1, 2, 3, 4], 3, 10⟩
        [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
         ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]
    ∧ ¬ preregisteredVerdict
        ⟨3, [9], [1, 2, 3, 4], 2, 10⟩
        [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
         ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩] := by
  refine ⟨⟨by decide, by decide, rfl, ?_,
      paired_trial_concrete.1⟩,
    wrong_trial_count_fails (by decide), ?_⟩
  · intro tr hm
    simp at hm
    rcases hm with rfl | rfl <;> rfl
  · intro hv
    have hm := (paired_member hv.2.2.2.2
      (tr := ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩)
      (by simp)).1.1
    have := hm.1
    simp at this
