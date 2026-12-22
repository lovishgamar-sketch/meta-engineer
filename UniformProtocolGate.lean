import IndependentRegistryGate

/-! Phase 134: Uniform protocol gate — independent
registrations are replications only if they ran
the same protocol.

Phase 133 made registrations independent: no
held-out task claimed twice, no tuning touching
any held-out list. But an independent registry
can still mix protocols — one entry at floor 2,
another at floor 1, a third with ten times the
budget — and be quoted as "N registered
replications" of one claim. They are not
replications of anything: the easy entries pad
the count, the generous-budget entries buy their
passes at a price the headline never mentions,
and the Phase 133 aggregate bound, a sum of
heterogeneous `trialCount * floor` terms, cannot
be read as N times one committed claim.

This phase requires every entry in an independent
registry to share one protocol: same floor, same
trial count, same per-trial budget (the tuning
and held-out lists still differ — Phase 133
forces the held-out lists apart).
`uniformRegistryVerdict entries` is a Phase 133
pass plus pairwise `sameProtocol`. Proved: any
two members differing in floor, trial count, or
budget kill the claim
(`heterogeneous_floor_kills` and siblings), and
the aggregate bounds become per-replication
bounds — for any member `e`,
`entries.length * (e.trialCount * e.floor)` is at
most the number of distinct held-out tasks in the
registry (`uniform_floor_bound`), so N quotable
replications of one protocol need fresh held-out
tasks scaling with N, and the registry's total
committed budget is exactly
`entries.length * (e.trialCount * e.budget)`
(`uniform_total_budget`), so the replication
count was bought at exactly the one protocol
price, N times. Uniform registries compose
across a disjoint, leak-free, same-protocol seam
and restrict to each non-empty part.
Concretely (`uniform_registry_concrete`): the
Phase 133 registry — two floor-2 entries on
disjoint held-out tasks — is uniform, while
replacing the second entry by a floor-1 entry on
the same fresh tasks still passes Phase 133 yet
fails here: independent, but not a replication
of the floor-2 claim.

Honest scope: same floor/count/budget labels do
not prove the same system, baseline, task
distribution, or difficulty ran in each entry;
that, distinct labels being genuinely unseen
content, registry completeness and timestamping,
a real frontier baseline, and all Phase 130-133
TCB remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no such
trial has been run against one, and no
lower-cost or superiority claim is made.
-/

/-- Two commitments ran the same protocol: same
    floor, same trial count, same per-trial
    budget. Tuning and held-out lists are
    deliberately not compared — replications
    must use fresh held-out tasks. -/
def sameProtocol (a b : Commitment) : Prop :=
  a.floor = b.floor
  ∧ a.trialCount = b.trialCount
  ∧ a.budget = b.budget

/-- The quotable claim for replications of one
    protocol: a Phase 133 independent registry in
    which every pair of entries shares floor,
    trial count, and budget. -/
def uniformRegistryVerdict
    (entries : List (Commitment × List Trial)) :
    Prop :=
  independentRegistryVerdict entries
  ∧ ∀ e ∈ entries, ∀ f ∈ entries,
      sameProtocol e.1 f.1

/-- A protocol is the same as itself. -/
theorem sameProtocol_refl (a : Commitment) :
    sameProtocol a a :=
  ⟨rfl, rfl, rfl⟩

/-- Sameness of protocol is symmetric. -/
theorem sameProtocol_symm {a b : Commitment}
    (h : sameProtocol a b) : sameProtocol b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- An empty registry replicates nothing. -/
theorem uniform_empty_fails :
    ¬ uniformRegistryVerdict [] :=
  fun h => independent_empty_fails h.1

/-- A uniform registry is in particular a Phase
    133 independent registry: the new clause only
    strengthens. -/
theorem independent_of_uniform
    {entries : List (Commitment × List Trial)}
    (h : uniformRegistryVerdict entries) :
    independentRegistryVerdict entries :=
  h.1

/-- Every entry of a uniform registry is itself a
    Phase 131 pass. -/
theorem uniform_member
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (h : uniformRegistryVerdict entries)
    (hm : e ∈ entries) :
    preregisteredVerdict e.1 e.2 :=
  independent_member h.1 hm

/-- Two members at different floors are not
    replications of one claim, however clean each
    entry is: the easy entry cannot pad the
    count. -/
theorem heterogeneous_floor_kills
    {entries : List (Commitment × List Trial)}
    {e f : Commitment × List Trial}
    (he : e ∈ entries) (hf : f ∈ entries)
    (hfloor : e.1.floor ≠ f.1.floor) :
    ¬ uniformRegistryVerdict entries :=
  fun h => hfloor (h.2 e he f hf).1

/-- Likewise for differing trial counts. -/
theorem heterogeneous_trialCount_kills
    {entries : List (Commitment × List Trial)}
    {e f : Commitment × List Trial}
    (he : e ∈ entries) (hf : f ∈ entries)
    (hcount : e.1.trialCount ≠ f.1.trialCount) :
    ¬ uniformRegistryVerdict entries :=
  fun h => hcount (h.2 e he f hf).2.1

/-- Likewise for differing budgets: a pass bought
    at ten times the price is not a replication
    at the headline price. -/
theorem heterogeneous_budget_kills
    {entries : List (Commitment × List Trial)}
    {e f : Commitment × List Trial}
    (he : e ∈ entries) (hf : f ∈ entries)
    (hbudget : e.1.budget ≠ f.1.budget) :
    ¬ uniformRegistryVerdict entries :=
  fun h => hbudget (h.2 e he f hf).2.2

/-- A list whose every mapped value is one
    constant sums to length times that constant. -/
theorem sum_map_const
    {es : List (Commitment × List Trial)}
    {g : Commitment × List Trial → Nat} {v : Nat}
    (h : ∀ e ∈ es, g e = v) :
    (es.map g).sum = es.length * v := by
  induction es with
  | nil => simp
  | cons a l ih =>
    have hl := ih (fun e he => h e (by simp [he]))
    simp only [List.map_cons, List.sum_cons,
      List.length_cons, h a (by simp), hl,
      Nat.succ_mul]
    omega

/-- Headline bound, per replication: for any
    member `e` of a uniform registry,
    `entries.length * (e.trialCount * e.floor)`
    is at most the number of distinct held-out
    tasks in the whole registry. N quotable
    replications of one protocol need fresh
    held-out tasks scaling with N times the one
    committed claim — the Phase 133 sum bound
    with every term forced equal. -/
theorem uniform_floor_bound
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (h : uniformRegistryVerdict entries)
    (hm : e ∈ entries) :
    entries.length * (e.1.trialCount * e.1.floor)
      ≤ (registryHeldout entries).length := by
  have hsum := independent_floor_sum_le_heldout h.1
  have heq := sum_map_const
    (g := fun x => x.1.trialCount * x.1.floor)
    (v := e.1.trialCount * e.1.floor)
    (fun x hx => by
      have hp := h.2 x hx e hm
      rw [hp.2.1, hp.1])
  omega

/-- The registry's total committed system budget:
    the sum over entries of each entry's total
    trial budget. -/
def registryTotalBudget
    (entries : List (Commitment × List Trial)) :
    Nat :=
  (entries.map
    (fun e => batchBudget (systemRuns e.2))).sum

/-- Total budget is forced per replication: for
    any member `e`, the whole registry spent
    exactly `entries.length` times the one
    protocol's `trialCount * budget`. The
    replication count was bought at exactly the
    headline price, N times — no entry quietly
    ran richer. -/
theorem uniform_total_budget
    {entries : List (Commitment × List Trial)}
    {e : Commitment × List Trial}
    (h : uniformRegistryVerdict entries)
    (hm : e ∈ entries) :
    registryTotalBudget entries
      = entries.length
        * (e.1.trialCount * e.1.budget) := by
  unfold registryTotalBudget
  exact sum_map_const (fun x hx => by
    have hp := h.2 x hx e hm
    rw [registry_entry_total_budget h.1.1 hx,
      hp.2.1, hp.2.2])

/-- Two uniform registries compose when their
    held-out lists are disjoint, neither tuning
    list touches the other's held-out list, and
    every cross pair shares the protocol:
    replications registered in two batches are
    one uniform registry, checked across the
    seam. -/
theorem uniform_append
    {a b : List (Commitment × List Trial)}
    (ha : uniformRegistryVerdict a)
    (hb : uniformRegistryVerdict b)
    (hheld : disjointTasks (registryHeldout a)
      (registryHeldout b))
    (htune1 : disjointTasks (registryTuning a)
      (registryHeldout b))
    (htune2 : disjointTasks (registryTuning b)
      (registryHeldout a))
    (hcross : ∀ e ∈ a, ∀ f ∈ b,
      sameProtocol e.1 f.1) :
    uniformRegistryVerdict (a ++ b) := by
  refine ⟨independent_append ha.1 hb.1 hheld
    htune1 htune2, ?_⟩
  intro e he f hf
  rcases List.mem_append.mp he with he | he <;>
    rcases List.mem_append.mp hf with hf | hf
  · exact ha.2 e he f hf
  · exact hcross e he f hf
  · exact sameProtocol_symm (hcross f hf e he)
  · exact hb.2 e he f hf

/-- A passing combined uniform registry restricts
    to its left part (when non-empty): splitting
    cannot manufacture uniformity the whole did
    not have. -/
theorem uniform_of_append_left
    {a b : List (Commitment × List Trial)}
    (h : uniformRegistryVerdict (a ++ b))
    (hne : a ≠ []) :
    uniformRegistryVerdict a :=
  ⟨independent_of_append_left h.1 hne,
    fun e he f hf => h.2 e
      (List.mem_append_left b he) f
      (List.mem_append_left b hf)⟩

/-- Likewise for the right part. -/
theorem uniform_of_append_right
    {a b : List (Commitment × List Trial)}
    (h : uniformRegistryVerdict (a ++ b))
    (hne : b ≠ []) :
    uniformRegistryVerdict b :=
  ⟨independent_of_append_right h.1 hne,
    fun e he f hf => h.2 e
      (List.mem_append_right a he) f
      (List.mem_append_right a hf)⟩

/-- Concretely: the Phase 133 registry — two
    floor-2, two-trial, budget-10 entries on
    disjoint held-out tasks [1, 2, 3, 4] and
    [5, 6, 7, 8] — is a uniform registry, two
    replications of one protocol. Replacing the
    second entry by a floor-1 entry on the same
    fresh tasks still passes Phase 133 (the
    entries are independent) yet fails here:
    independent registrations at different floors
    are not replications of the floor-2 claim,
    and quoting them as two would let the easy
    entry pad the count. -/
theorem uniform_registry_concrete :
    uniformRegistryVerdict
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
    ∧ independentRegistryVerdict
        [(⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]),
         (⟨1, [9], [5, 6, 7, 8], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩])]
    ∧ ¬ uniformRegistryVerdict
        [(⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]),
         (⟨1, [9], [5, 6, 7, 8], 2, 10⟩,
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
      ⟨1, [9], [5, 6, 7, 8], 2, 10⟩
      [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
       ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
        ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩] :=
    ⟨by decide, by decide, rfl,
      (by
        intro tr hm
        simp at hm
        rcases hm with rfl | rfl <;> rfl),
      paired_floor_monotone (by decide)
        h2.2.2.2.2⟩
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
  have hdisj : disjointTasks
      (registryTuning
        [(⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]),
         (⟨1, [9], [5, 6, 7, 8], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩])])
      (registryHeldout
        [(⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]),
         (⟨1, [9], [5, 6, 7, 8], 2, 10⟩,
          [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
           ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
            ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩])]) := by
    intro t ht hh
    simp [registryTuning, registryHeldout] at ht hh
    omega
  refine ⟨⟨independent_registry_concrete.1, ?_⟩,
    ⟨hreg _ _ h1 h3, by decide, hdisj⟩,
    heterogeneous_floor_kills
      (e := (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
        [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
         ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]))
      (f := (⟨1, [9], [5, 6, 7, 8], 2, 10⟩,
        [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
         ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
          ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩]))
      (by simp) (by simp) (by decide)⟩
  intro e he f hf
  simp at he hf
  rcases he with rfl | rfl <;>
    rcases hf with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩
