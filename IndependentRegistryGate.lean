import RegistryGate

/-! Phase 133: Independent registry gate — two
registrations are not two replications if they
share held-out tasks, and tuning for one entry
must not touch another entry's held-out tasks.

Phase 132 made the whole registry quotable, but
its own concrete example exposes the next hole:
the same passing entry registered twice passes
`registryVerdict`. Quoted as "two registered
replications", that is one set of held-out tasks
counted twice — after the first registration's
trials those tasks have been seen, so the second
is not held out at all, exactly the reuse Phase
130 banned between trials, one level up between
registrations. A second cross-entry hole: entry
A's tuning list may contain entry B's held-out
tasks. Each entry alone is disjoint from its own
held-out list, so Phase 132 passes, while the
system was tuned on tasks another registration
claims were unseen.

This phase adds both cross-entry clauses.
`independentRegistryVerdict entries` requires a
Phase 132 registry pass, the concatenation of
all entries' held-out lists duplicate free (no
task held out twice anywhere in the registry),
and the concatenation of all tuning lists
disjoint from the concatenation of all held-out
lists (no entry's tuning touches any entry's
held-out tasks). Proved: a duplicate registration
with any held-out task fails however clean the
entry (`duplicate_entry_kills_independent`), any
cross-entry tuning leak fails
(`cross_tuning_leak_kills`), and the headline
bound sums over the registry
(`independent_floor_sum_le_heldout`): the sum of
`trialCount * floor` over all entries is at most
the number of distinct held-out tasks in the
whole registry, so N quotable registrations need
fresh held-out tasks scaling with the total
committed work, not one set re-registered.
Independent registries compose when their
held-out lists are disjoint and neither tuning
list touches the other's held-out list
(`independent_append`), and a passing combined
registry restricts to each non-empty part
(`independent_of_append_left/right`).
Concretely (`independent_registry_concrete`):
the Phase 131 entry beside a second entry on
fresh held-out tasks [5, 6, 7, 8] is an
independent registry; the same entry registered
twice passes Phase 132 yet fails here; and a
second entry tuned on task 1 — the first entry's
held-out task, disjoint from its own held-out
list — passes Phase 132 yet fails here.

Honest scope: this is bookkeeping over labels.
That distinct labels are genuinely unseen task
content, that tuning never saw held-out content
under another label, that the registry contains
every commitment actually registered and was
timestamped before its trials, a real frontier
baseline, and all Phase 130-132 TCB remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
been run against one, and no lower-cost or
superiority claim is made.
-/

/-- All held-out tasks claimed anywhere in the
    registry, concatenated. -/
def registryHeldout
    (entries : List (Commitment × List Trial)) :
    List Nat :=
  entries.flatMap (fun e => e.1.heldout)

/-- All tuning tasks used anywhere in the
    registry, concatenated. -/
def registryTuning
    (entries : List (Commitment × List Trial)) :
    List Nat :=
  entries.flatMap (fun e => e.1.tuning)

/-- The quotable claim for independent
    registrations: a Phase 132 registry pass, no
    held-out task claimed twice anywhere, and no
    entry's tuning touching any entry's held-out
    tasks. -/
def independentRegistryVerdict
    (entries : List (Commitment × List Trial)) :
    Prop :=
  registryVerdict entries
  ∧ (registryHeldout entries).Nodup
  ∧ disjointTasks (registryTuning entries)
      (registryHeldout entries)

/-- An empty registry is not an independent
    registry either. -/
theorem independent_empty_fails :
    ¬ independentRegistryVerdict [] :=
  fun h => registry_empty_fails h.1

/-- An independent registry is in particular a
    Phase 132 registry: the new clauses only
    strengthen. -/
theorem registry_of_independent
    {entries : List (Commitment × List Trial)}
    (h : independentRegistryVerdict entries) :
    registryVerdict entries :=
  h.1

/-- Every entry of an independent registry is
    itself a Phase 131 pass. -/
theorem independent_member
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (h : independentRegistryVerdict entries)
    (hm : e ∈ entries) :
    preregisteredVerdict e.1 e.2 :=
  registry_member h.1 hm

/-- The registry's held-out tasks are all
    distinct: no task is held out twice. -/
theorem independent_heldout_nodup
    {entries : List (Commitment × List Trial)}
    (h : independentRegistryVerdict entries) :
    (registryHeldout entries).Nodup :=
  h.2.1

/-- Any duplicate in the concatenated held-out
    lists — a task shared by two registrations,
    or repeated inside one — kills the
    independence claim. -/
theorem shared_heldout_kills_independent
    {entries : List (Commitment × List Trial)}
    (hrep : ¬ (registryHeldout entries).Nodup) :
    ¬ independentRegistryVerdict entries :=
  fun h => hrep h.2.1

/-- One task appearing in some entry's tuning
    list and some (possibly other) entry's
    held-out list kills the claim: cross-entry
    leakage is leakage. -/
theorem cross_tuning_leak_kills
    {entries : List (Commitment × List Trial)}
    {t : Nat}
    (ht : t ∈ registryTuning entries)
    (hh : t ∈ registryHeldout entries) :
    ¬ independentRegistryVerdict entries :=
  fun h => h.2.2 t ht hh

/-- Registering the same entry twice is not two
    replications: if it claims any held-out task,
    the duplicate registration fails here however
    clean the entry is. -/
theorem duplicate_entry_kills_independent
    {e : Commitment × List Trial} {t : Nat}
    (ht : t ∈ e.1.heldout) :
    ¬ independentRegistryVerdict [e, e] := by
  intro h
  have hnd := h.2.1
  simp only [registryHeldout, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at hnd
  have hdisj := (List.nodup_append.mp hnd).2.2
  exact @hdisj t ht t ht rfl

/-- Headline bound, summed over the registry:
    total committed `trialCount * floor` over all
    entries is at most the number of distinct
    held-out tasks in the whole registry. Fresh
    held-out tasks must scale with the total
    registered work; re-registering one set adds
    committed work without adding tasks and
    breaks the bound. -/
theorem independent_floor_sum_le_heldout
    {entries : List (Commitment × List Trial)}
    (h : independentRegistryVerdict entries) :
    (entries.map
        (fun e => e.1.trialCount * e.1.floor)).sum
      ≤ (registryHeldout entries).length := by
  have aux : ∀ es : List (Commitment × List Trial),
      (∀ e ∈ es, preregisteredVerdict e.1 e.2) →
      (es.map
          (fun e => e.1.trialCount * e.1.floor)).sum
        ≤ (registryHeldout es).length := by
    intro es
    induction es with
    | nil => intro _; simp [registryHeldout]
    | cons a l ih =>
      intro hm
      have ha := preregistered_floor_le_heldout
        (hm a (by simp))
      have hl := ih (fun e he => hm e (by simp [he]))
      simp only [List.map_cons, List.sum_cons,
        registryHeldout, List.flatMap_cons,
        List.length_append] at hl ⊢
      omega
  exact aux entries (fun e hm => independent_member h hm)

/-- Every entry of an independent registry has
    exactly zero total system violations. -/
theorem independent_entry_violations_eq_zero
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (h : independentRegistryVerdict entries)
    (hm : e ∈ entries) :
    batchViolations (systemRuns e.2) = 0 :=
  registry_entry_violations_eq_zero h.1 hm

/-- Two independent registries compose when
    their held-out lists are disjoint and neither
    tuning list touches the other's held-out
    list: independence is a property of the
    combined registry, checked across the seam. -/
theorem independent_append
    {a b : List (Commitment × List Trial)}
    (ha : independentRegistryVerdict a)
    (hb : independentRegistryVerdict b)
    (hheld : disjointTasks (registryHeldout a)
      (registryHeldout b))
    (htune1 : disjointTasks (registryTuning a)
      (registryHeldout b))
    (htune2 : disjointTasks (registryTuning b)
      (registryHeldout a)) :
    independentRegistryVerdict (a ++ b) := by
  have hflatH : registryHeldout (a ++ b)
      = registryHeldout a ++ registryHeldout b := by
    simp [registryHeldout, List.flatMap_append]
  have hflatT : registryTuning (a ++ b)
      = registryTuning a ++ registryTuning b := by
    simp [registryTuning, List.flatMap_append]
  refine ⟨registry_append ha.1 hb.1, ?_, ?_⟩
  · rw [hflatH, List.nodup_append]
    refine ⟨ha.2.1, hb.2.1, ?_⟩
    intro x hx y hy hxy
    exact hheld x hx (hxy ▸ hy)
  · rw [hflatT, hflatH]
    intro t ht hh
    rcases List.mem_append.mp ht with ht | ht <;>
      rcases List.mem_append.mp hh with hh | hh
    · exact ha.2.2 t ht hh
    · exact htune1 t ht hh
    · exact htune2 t ht hh
    · exact hb.2.2 t ht hh

/-- A passing combined independent registry
    restricts to its left part (when non-empty):
    splitting cannot manufacture independence
    the whole did not have. -/
theorem independent_of_append_left
    {a b : List (Commitment × List Trial)}
    (h : independentRegistryVerdict (a ++ b))
    (hne : a ≠ []) :
    independentRegistryVerdict a := by
  have hflatH : registryHeldout (a ++ b)
      = registryHeldout a ++ registryHeldout b := by
    simp [registryHeldout, List.flatMap_append]
  have hflatT : registryTuning (a ++ b)
      = registryTuning a ++ registryTuning b := by
    simp [registryTuning, List.flatMap_append]
  refine ⟨registry_of_append_left h.1 hne, ?_, ?_⟩
  · have hnd := h.2.1
    rw [hflatH] at hnd
    exact (List.nodup_append.mp hnd).1
  · intro t ht hh
    exact h.2.2 t
      (by rw [hflatT]; exact List.mem_append_left _ ht)
      (by rw [hflatH]; exact List.mem_append_left _ hh)

/-- Likewise for the right part. -/
theorem independent_of_append_right
    {a b : List (Commitment × List Trial)}
    (h : independentRegistryVerdict (a ++ b))
    (hne : b ≠ []) :
    independentRegistryVerdict b := by
  have hflatH : registryHeldout (a ++ b)
      = registryHeldout a ++ registryHeldout b := by
    simp [registryHeldout, List.flatMap_append]
  have hflatT : registryTuning (a ++ b)
      = registryTuning a ++ registryTuning b := by
    simp [registryTuning, List.flatMap_append]
  refine ⟨registry_of_append_right h.1 hne, ?_, ?_⟩
  · have hnd := h.2.1
    rw [hflatH] at hnd
    exact (List.nodup_append.mp hnd).2.1
  · intro t ht hh
    exact h.2.2 t
      (by rw [hflatT]; exact List.mem_append_right _ ht)
      (by rw [hflatH]; exact List.mem_append_right _ hh)

/-- The running example entry shape: floor 2, two
    trials at budget 10, system accepted 2 spent 4
    against baseline accepted 2 spent 6, on the
    given accepted-task lists. Any tuning/held-out
    split disjoint with both accepted lists drawn
    from held-out and duplicate free passes its
    commitment. -/
theorem example_entry_passes
    {tuning heldout a1 a2 : List Nat}
    (hdisj : disjointTasks tuning heldout)
    (hsub1 : ∀ t ∈ a1, t ∈ heldout)
    (hsub2 : ∀ t ∈ a2, t ∈ heldout)
    (hlen1 : a1.length = 2)
    (hlen2 : a2.length = 2)
    (hnd : (a1 ++ a2).Nodup) :
    preregisteredVerdict ⟨2, tuning, heldout, 2, 10⟩
      [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, a1⟩,
       ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, a2⟩] := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, rfl, ?_, ?_⟩
  · intro tr hm
    simp at hm
    rcases hm with rfl | rfl <;> rfl
  · refine ⟨by simp, hdisj, ?_, ?_⟩
    · intro tr hm
      simp at hm
      rcases hm with rfl | rfl
      · exact ⟨⟨⟨by dsimp only; omega, rfl, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega⟩, hdisj,
            (List.nodup_append.mp hnd).1, hsub1, hlen1⟩,
          ⟨⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega⟩, Or.inr (by dsimp only; omega)⟩⟩
      · exact ⟨⟨⟨by dsimp only; omega, rfl, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega⟩, hdisj,
            (List.nodup_append.mp hnd).2.1, hsub2, hlen2⟩,
          ⟨⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega⟩, Or.inr (by dsimp only; omega)⟩⟩
    · simpa using hnd

/-- Concretely: the Phase 131 entry beside a
    second entry on fresh held-out tasks
    [5, 6, 7, 8] is an independent registry; the
    same entry registered twice passes Phase 132
    yet fails here (one task set counted as two
    replications); and a second entry tuned on
    task 1 — disjoint from its own held-out list,
    but the first entry's held-out task — passes
    Phase 132 yet fails here (cross-entry
    leakage). -/
theorem independent_registry_concrete :
    independentRegistryVerdict
        [(⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]),
         (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩])]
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
    ∧ ¬ independentRegistryVerdict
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
    ∧ registryVerdict
        [(⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]),
         (⟨2, [1], [5, 6, 7, 8], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩])]
    ∧ ¬ independentRegistryVerdict
        [(⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]),
         (⟨2, [1], [5, 6, 7, 8], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩])] := by
  have h1 : preregisteredVerdict
      ⟨2, [9], [1, 2, 3, 4], 2, 10⟩
      [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
       ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩] :=
    example_entry_passes
      (by intro t ht; simp at ht; rw [ht]; decide)
      (by intro t ht; simp at ht;
          rcases ht with rfl | rfl <;> decide)
      (by intro t ht; simp at ht;
          rcases ht with rfl | rfl <;> decide)
      rfl rfl (by decide)
  have h2 : preregisteredVerdict
      ⟨2, [9], [5, 6, 7, 8], 2, 10⟩
      [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
       ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩] :=
    example_entry_passes
      (by intro t ht; simp at ht; rw [ht]; decide)
      (by intro t ht; simp at ht;
          rcases ht with rfl | rfl <;> decide)
      (by intro t ht; simp at ht;
          rcases ht with rfl | rfl <;> decide)
      rfl rfl (by decide)
  have h3 : preregisteredVerdict
      ⟨2, [1], [5, 6, 7, 8], 2, 10⟩
      [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
       ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩] :=
    example_entry_passes
      (by intro t ht; simp at ht; rw [ht]; decide)
      (by intro t ht; simp at ht;
          rcases ht with rfl | rfl <;> decide)
      (by intro t ht; simp at ht;
          rcases ht with rfl | rfl <;> decide)
      rfl rfl (by decide)
  have hreg : ∀ x y : Commitment × List Trial,
      preregisteredVerdict x.1 x.2 →
      preregisteredVerdict y.1 y.2 →
      registryVerdict [x, y] := by
    intro x y hx hy
    refine ⟨by simp, ?_⟩
    intro e hm
    simp at hm
    rcases hm with rfl | rfl
    · exact hx
    · exact hy
  refine ⟨⟨hreg _ _ h1 h2, by decide, ?_⟩,
    hreg _ _ h1 h1,
    duplicate_entry_kills_independent (t := 1) (by decide),
    hreg _ _ h1 h3, ?_⟩
  · intro t ht hh
    simp [registryTuning, registryHeldout] at ht hh
    omega
  · exact cross_tuning_leak_kills
      (t := 1) (by decide) (by decide)
