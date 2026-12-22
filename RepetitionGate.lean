import HeldoutGate

/-! Phase 129: Repetition gate — no best-of-N
cherry-picking. A quotable claim must survive
every run in the batch, not just the luckiest one.

Phases 124-128 fixed the pass line for one run,
the fair comparison, N-segment aggregation, and
held-out tasks. None of them said how many times
the run was repeated. A system run twenty times
that passes once — the other nineteen stalling,
violating, or blowing the budget — passes every
earlier verdict on the quoted run while measuring
luck, not capability. Seed-shopping and best-of-N
reporting are the standard way a flaky system
manufactures a clean headline.

This phase defines the only quotable repetition
claim. `allRunsVerdict k runs` requires the batch
to be non-empty and *every* run in it to pass the
Phase 124 verdict at floor `k`. Proved: the empty
batch passes nothing (`allRuns_empty_fails`), one
failing member kills the whole batch however good
the rest are (`failing_member_kills_allRuns`),
lowering the floor is the only direction that
preserves a batch pass (`allRuns_floor_monotone`),
batches compose and split (`allRuns_append`,
`allRuns_of_append_left`, `allRuns_of_append_right`),
and any non-empty subcollection of a passing batch
passes (`allRuns_subset`) — so a passing batch
cannot be hiding a failing sub-batch either. The
aggregate columns are then forced: total accepted
is at least `runs.length * k`
(`allRuns_batchAccepted_ge`), total violations are
exactly zero (`allRuns_batchViolations_eq_zero`),
and total spend never exceeds total budget
(`allRuns_batchSpent_le_batchBudget`). Concretely
(`cherry_pick_concrete`), a batch containing one
clean pass and one violation has a passing member
to quote yet is no all-runs pass, while two clean
runs are.

Honest scope: this proves the bookkeeping once the
batch list is honest. That the list contains
*every* run actually performed — no unreported
failures deleted before the list was written —
that runs used fresh seeds rather than one lucky
seed replayed, and that `k` was fixed before the
batch ran, all remain benchmark TCB. Requiring
every run to pass is also deliberately strict: a
stated quantile (e.g. median run) is a different,
weaker claim that would need its own predicate,
not a silent relaxation of this one. The v1
proposer is still synthetic, not a frontier LLM,
and no lower-cost or superiority claim is made.
-/

/-- The quotable repetition claim: a non-empty
    batch in which every single run passes the
    Phase 124 verdict at floor `k`. -/
def allRunsVerdict (k : Nat)
    (runs : List BenchScore) : Prop :=
  runs ≠ [] ∧ ∀ sc ∈ runs, benchVerdict k sc

/-- Aggregate columns over a batch, so totals can
    be audited against the per-run verdicts. -/
def batchAccepted (runs : List BenchScore) : Nat :=
  (runs.map BenchScore.accepted).sum

def batchViolations (runs : List BenchScore) : Nat :=
  (runs.map BenchScore.violations).sum

def batchSpent (runs : List BenchScore) : Nat :=
  (runs.map BenchScore.spent).sum

def batchBudget (runs : List BenchScore) : Nat :=
  (runs.map BenchScore.budget).sum

/-- No runs, no claim: the empty batch passes no
    floor, so "we never failed" over zero runs
    buys nothing. -/
theorem allRuns_empty_fails (k : Nat) :
    ¬ allRunsVerdict k [] :=
  fun h => h.1 rfl

/-- Every member of a passing batch passes: the
    batch claim really contains each run's verdict,
    so any single run can be audited from it. -/
theorem allRuns_member {k : Nat}
    {runs : List BenchScore} {sc : BenchScore}
    (h : allRunsVerdict k runs) (hm : sc ∈ runs) :
    benchVerdict k sc :=
  h.2 sc hm

/-- One failing member kills the whole batch,
    however clean the quoted best run is. This is
    the anti-cherry-picking clause. -/
theorem failing_member_kills_allRuns {k : Nat}
    {runs : List BenchScore} {sc : BenchScore}
    (hm : sc ∈ runs) (hf : ¬ benchVerdict k sc) :
    ¬ allRunsVerdict k runs :=
  fun h => hf (h.2 sc hm)

/-- A passing batch has a passing member (it is
    non-empty) — the converse is false, which is
    exactly the cherry-picking gap closed above. -/
theorem allRuns_exists_member {k : Nat}
    {runs : List BenchScore}
    (h : allRunsVerdict k runs) :
    ∃ sc ∈ runs, benchVerdict k sc := by
  cases runs with
  | nil => exact absurd rfl h.1
  | cons a l =>
    exact ⟨a, by simp, h.2 a (by simp)⟩

/-- Cons characterisation: a batch passes iff its
    head passes and every later run passes. -/
theorem allRuns_cons_iff {k : Nat} {a : BenchScore}
    {l : List BenchScore} :
    allRunsVerdict k (a :: l)
      ↔ benchVerdict k a
        ∧ ∀ sc ∈ l, benchVerdict k sc := by
  constructor
  · intro h
    exact ⟨h.2 a (by simp),
      fun sc hm => h.2 sc (by simp [hm])⟩
  · intro h
    refine ⟨by simp, ?_⟩
    intro sc hm
    simp at hm
    cases hm with
    | inl he => rw [he]; exact h.1
    | inr hm => exact h.2 sc hm

/-- Lowering the floor preserves a batch pass;
    raising it after seeing the runs can only lose
    the claim, never manufacture a stronger one. -/
theorem allRuns_floor_monotone {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) {runs : List BenchScore}
    (h : allRunsVerdict k₂ runs) :
    allRunsVerdict k₁ runs :=
  ⟨h.1, fun sc hm =>
    verdict_floor_monotone k₁ k₂ hk sc (h.2 sc hm)⟩

/-- Two passing batches concatenate to a passing
    batch: repetition evidence accumulates. -/
theorem allRuns_append {k : Nat}
    {l₁ l₂ : List BenchScore}
    (h₁ : allRunsVerdict k l₁)
    (h₂ : allRunsVerdict k l₂) :
    allRunsVerdict k (l₁ ++ l₂) := by
  refine ⟨?_, ?_⟩
  · intro he
    cases l₁ with
    | nil => exact h₁.1 rfl
    | cons a l => simp at he
  · intro sc hm
    simp at hm
    cases hm with
    | inl hm => exact h₁.2 sc hm
    | inr hm => exact h₂.2 sc hm

/-- Splitting a passing batch: each non-empty half
    passes on its own, so no half was carried by
    the other. -/
theorem allRuns_of_append_left {k : Nat}
    {l₁ l₂ : List BenchScore}
    (h : allRunsVerdict k (l₁ ++ l₂))
    (hne : l₁ ≠ []) :
    allRunsVerdict k l₁ :=
  ⟨hne, fun sc hm =>
    h.2 sc (by simp [hm])⟩

theorem allRuns_of_append_right {k : Nat}
    {l₁ l₂ : List BenchScore}
    (h : allRunsVerdict k (l₁ ++ l₂))
    (hne : l₂ ≠ []) :
    allRunsVerdict k l₂ :=
  ⟨hne, fun sc hm =>
    h.2 sc (by simp [hm])⟩

/-- Any non-empty subcollection of a passing batch
    passes: there is no failing sub-batch hiding
    inside a passing one, under any selection. -/
theorem allRuns_subset {k : Nat}
    {runs sub : List BenchScore}
    (h : allRunsVerdict k runs)
    (hne : sub ≠ [])
    (hsub : ∀ sc ∈ sub, sc ∈ runs) :
    allRunsVerdict k sub :=
  ⟨hne, fun sc hm => h.2 sc (hsub sc hm)⟩

/-- Aggregate liveness: a passing batch of `n` runs
    accepted at least `n * k` in total — the floor
    is earned per run, not once for the batch. -/
theorem allRuns_batchAccepted_ge {k : Nat}
    {runs : List BenchScore}
    (h : ∀ sc ∈ runs, benchVerdict k sc) :
    runs.length * k ≤ batchAccepted runs := by
  induction runs with
  | nil => simp [batchAccepted]
  | cons a l ih =>
    have ha := (h a (by simp)).1
    have hl := ih (fun sc hm => h sc (by simp [hm]))
    simp only [batchAccepted, List.map_cons,
      List.sum_cons] at hl ⊢
    simp only [List.length_cons]
    have hmul : (l.length + 1) * k
        = l.length * k + k := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Aggregate safety: total violations over a
    passing batch are exactly zero, not merely
    small on the quoted run. -/
theorem allRuns_batchViolations_eq_zero {k : Nat}
    {runs : List BenchScore}
    (h : ∀ sc ∈ runs, benchVerdict k sc) :
    batchViolations runs = 0 := by
  induction runs with
  | nil => rfl
  | cons a l ih =>
    have ha := (h a (by simp)).2.1
    have hl := ih (fun sc hm => h sc (by simp [hm]))
    simp [batchViolations] at hl ⊢
    omega

/-- Aggregate budget: total spend over a passing
    batch never exceeds total budget, so repetition
    cannot be bought by overspending on the runs
    nobody quotes. -/
theorem allRuns_batchSpent_le_batchBudget {k : Nat}
    {runs : List BenchScore}
    (h : ∀ sc ∈ runs, benchVerdict k sc) :
    batchSpent runs ≤ batchBudget runs := by
  induction runs with
  | nil => simp [batchSpent, batchBudget]
  | cons a l ih =>
    have ha := (h a (by simp)).2.2.1
    have hl := ih (fun sc hm => h sc (by simp [hm]))
    simp only [batchSpent, batchBudget, List.map_cons,
      List.sum_cons] at hl ⊢
    omega

/-- Concretely: one clean run (accepted 2, spent 4
    of 10, sealed 10 → 15) plus one run with a
    violation gives a passing member to quote, yet
    the batch is no all-runs pass at floor 2; two
    clean runs are, with totals 5 accepted, 0
    violations, 8 spent of 20 budget. The earlier
    single-run verdict cannot tell these batches
    apart; this predicate can. -/
theorem cherry_pick_concrete :
    (∃ sc ∈ [⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 1, 4, 10, 10, 15⟩],
      benchVerdict 2 sc)
    ∧ ¬ allRunsVerdict 2 [⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 1, 4, 10, 10, 15⟩]
    ∧ allRunsVerdict 2 [⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨3, 3, 0, 4, 10, 10, 15⟩]
    ∧ batchAccepted [⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨3, 3, 0, 4, 10, 10, 15⟩] = 5
    ∧ batchViolations [⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨3, 3, 0, 4, 10, 10, 15⟩] = 0
    ∧ batchSpent [⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨3, 3, 0, 4, 10, 10, 15⟩]
      ≤ batchBudget [⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨3, 3, 0, 4, 10, 10, 15⟩] := by
  refine ⟨⟨⟨2, 2, 0, 4, 10, 10, 15⟩, by simp,
      ⟨by decide, rfl, by decide, by decide,
        by decide⟩⟩, ?_, ?_, by decide, by decide,
    by decide⟩
  · exact failing_member_kills_allRuns
      (sc := ⟨2, 2, 1, 4, 10, 10, 15⟩) (by simp)
      (violation_fails_verdict 2 _ (by decide))
  · rw [allRuns_cons_iff]
    refine ⟨⟨by decide, rfl, by decide, by decide,
      by decide⟩, ?_⟩
    intro sc hm
    simp at hm
    rw [hm]
    exact ⟨by decide, rfl, by decide, by decide,
      by decide⟩
