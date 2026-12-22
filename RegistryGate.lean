import PreregistrationGate

/-! Phase 132: Registry gate — no commitment
shopping.

Phase 131 bound a claim to one prior commitment,
but it did not say how many commitments were made.
Register twenty commitments varying the floor,
the split, the trial count and the budget, run
the trials, then quote the one commitment the
results happen to satisfy: every Phase 131
predicate on the quoted entry is true, yet the
pass line was still selected after seeing the
data — HARKing one level up, through multiplicity
of registrations instead of fitted parameters.

This phase makes the registry itself the quotable
object. `registryVerdict entries` requires a
non-empty registry in which *every* registered
commitment passes its Phase 131 verdict on its
own trials. One failing registered commitment
kills the whole registry however clean the quoted
entry is (`failing_commitment_kills_registry`);
a singleton registry is exactly Phase 131
(`registry_singleton_iff`), so nothing is lost by
registering honestly once; registries compose and
split (`registry_append`,
`registry_of_append_left/right`); and every entry
inherits the Phase 131 consequences — total
budget exactly `trialCount * budget`, held-out
list at least `trialCount * floor`, zero total
violations, and the all-runs pass. Concretely
(`commitment_shopping_concrete`), the Phase 131
example passes its honest commitment alone and
registered twice, yet the registry containing
that same passing entry beside a floor-3
commitment on the same trials fails: there is a
passing member to quote, and it is not quotable.

Honest scope: this closes shopping *inside* a
registry record. That the registry list contains
every commitment actually registered, that entries
were timestamped into a public log before their
trials ran, that a genuinely abandoned commitment
is distinguishable from a losing one, a real
frontier baseline, and all Phase 130/131 TCB
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
been run against one, and no lower-cost or
superiority claim is made.
-/

/-- The quotable claim over a whole registry:
    non-empty, and every registered commitment
    passes Phase 131 on its own trials. -/
def registryVerdict
    (entries : List (Commitment × List Trial)) :
    Prop :=
  entries ≠ []
  ∧ ∀ e ∈ entries,
      preregisteredVerdict e.1 e.2

/-- An empty registry registers nothing and
    passes nothing quotable. -/
theorem registry_empty_fails :
    ¬ registryVerdict [] :=
  fun h => h.1 rfl

/-- Every entry of a passing registry is itself
    a Phase 131 pass: the registry claim contains
    each commitment, not just the quoted one. -/
theorem registry_member
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (h : registryVerdict entries)
    (hm : e ∈ entries) :
    preregisteredVerdict e.1 e.2 :=
  h.2 e hm

/-- One failing registered commitment kills the
    whole registry, however clean the entry one
    wanted to quote: multiplicity cannot be
    shopped away. -/
theorem failing_commitment_kills_registry
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (hm : e ∈ entries)
    (hf : ¬ preregisteredVerdict e.1 e.2) :
    ¬ registryVerdict entries :=
  fun h => hf (h.2 e hm)

/-- Registering honestly once loses nothing: a
    singleton registry is exactly the Phase 131
    verdict. -/
theorem registry_singleton_iff
    (e : Commitment × List Trial) :
    registryVerdict [e]
      ↔ preregisteredVerdict e.1 e.2 := by
  constructor
  · intro h
    exact h.2 e (by simp)
  · intro h
    refine ⟨by simp, ?_⟩
    intro e' hm
    simp at hm
    rw [hm]
    exact h

/-- A passing registry has a member to inspect:
    non-emptiness is not vacuous. -/
theorem registry_exists_member
    {entries : List (Commitment × List Trial)}
    (h : registryVerdict entries) :
    ∃ e ∈ entries,
      preregisteredVerdict e.1 e.2 := by
  cases entries with
  | nil => exact absurd rfl h.1
  | cons e rest =>
    exact ⟨e, by simp, h.2 e (by simp)⟩

/-- Two passing registries compose: registering
    in two batches is one registry. -/
theorem registry_append
    {a b : List (Commitment × List Trial)}
    (ha : registryVerdict a)
    (hb : registryVerdict b) :
    registryVerdict (a ++ b) := by
  refine ⟨?_, ?_⟩
  · intro hnil
    cases a with
    | nil => exact ha.1 rfl
    | cons _ _ => simp at hnil
  · intro e hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ha.2 e hm
    · exact hb.2 e hm

/-- A passing combined registry restricts to a
    passing left part (when that part is
    non-empty): splitting cannot manufacture a
    pass the whole did not have. -/
theorem registry_of_append_left
    {a b : List (Commitment × List Trial)}
    (h : registryVerdict (a ++ b))
    (hne : a ≠ []) :
    registryVerdict a :=
  ⟨hne, fun e hm =>
    h.2 e (List.mem_append_left b hm)⟩

/-- Likewise for the right part. -/
theorem registry_of_append_right
    {a b : List (Commitment × List Trial)}
    (h : registryVerdict (a ++ b))
    (hne : b ≠ []) :
    registryVerdict b :=
  ⟨hne, fun e hm =>
    h.2 e (List.mem_append_right a hm)⟩

/-- Every entry of a passing registry spent
    exactly its committed total budget. -/
theorem registry_entry_total_budget
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (h : registryVerdict entries)
    (hm : e ∈ entries) :
    batchBudget (systemRuns e.2)
      = e.1.trialCount * e.1.budget :=
  preregistered_total_budget (h.2 e hm)

/-- Every entry needs fresh held-out tasks
    scaling with its committed trial count and
    floor — for every registration, not only the
    quoted one. -/
theorem registry_entry_floor_le_heldout
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (h : registryVerdict entries)
    (hm : e ∈ entries) :
    e.1.trialCount * e.1.floor
      ≤ e.1.heldout.length :=
  preregistered_floor_le_heldout (h.2 e hm)

/-- Every entry has exactly zero total system
    violations. -/
theorem registry_entry_violations_eq_zero
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (h : registryVerdict entries)
    (hm : e ∈ entries) :
    batchViolations (systemRuns e.2) = 0 :=
  preregistered_violations_eq_zero (h.2 e hm)

/-- Every entry contains its Phase 129 all-runs
    pass at its committed floor. -/
theorem registry_entry_allRuns
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (h : registryVerdict entries)
    (hm : e ∈ entries) :
    allRunsVerdict e.1.floor (systemRuns e.2) :=
  preregistered_allRuns (h.2 e hm)

/-- Concretely: the Phase 131 example passes its
    honest commitment as a singleton registry and
    registered twice, yet adding a floor-3
    commitment on the same trials to the registry
    kills the claim — a passing member exists to
    quote, and quoting it alone is exactly what
    this predicate refuses. -/
theorem commitment_shopping_concrete :
    registryVerdict
        [(⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩])]
    ∧ registryVerdict
        [(⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]),
         (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩])]
    ∧ ¬ registryVerdict
        [(⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]),
         (⟨3, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩])] := by
  refine ⟨(registry_singleton_iff _).mpr
      preregistration_concrete.1, ?_, ?_⟩
  · refine ⟨by simp, ?_⟩
    intro e hm
    simp at hm
    rcases hm with rfl | rfl <;>
      exact preregistration_concrete.1
  · exact failing_commitment_kills_registry
      (e := (⟨3, [9], [1, 2, 3, 4], 2, 10⟩,
        [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
         ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]))
      (by simp) preregistration_concrete.2.2
