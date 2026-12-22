import UniformProtocolGate

/-! Phase 135: Identity-bound registry gate —
uniform replications must replicate the same
named system against the same named baseline,
on the same named task distribution, graded by
the same named oracle.

Phase 134 forced every registry entry to share
floor, trial count, and budget. Its own honest
scope named the remaining hole: equal protocol
numbers do not say *what* ran. Two entries could
be two different systems, each beating a
different (weaker) baseline, on different task
distributions, graded by different oracles, and
still be quoted as "N replications" of one
claim. The count would be real; the replicated
claim would not exist.

This phase binds each entry to a
`ReplicationIdentity`: system, baseline,
distribution, and oracle labels, all non-zero
(zero is the unfilled placeholder, and an
unfilled identity names nothing). 
`identifiedRegistryVerdict entries` is a Phase
134 uniform pass on the underlying entries plus
pairwise identical, non-zero identities.
Proved: differing in any one of system,
baseline, distribution, or oracle kills the
claim (`different_system_kills` and siblings),
a zero label kills it (`zero_system_kills` and
the non-zero components of every member), every
member carries the identity of any chosen
member (`identified_identity_eq`), and the
Phase 134 per-replication bounds carry over
unchanged (`identified_floor_bound`,
`identified_total_budget`) — now read as N
replications of one named comparison, bought at
exactly N times the one protocol price, needing
fresh held-out tasks scaling with N.
Identified registries compose across a disjoint,
leak-free, same-protocol, same-identity seam
and restrict to each non-empty part.
Concretely (`identified_registry_concrete`):
the Phase 134 two-entry registry under one
identity passes, while changing only the second
entry's system label leaves the underlying
Phase 134 verdict passing yet fails here —
uniform numbers, different system, not a
replication.

Honest scope: equal labels do not prove the
same code, weights, baseline build, task
difficulty, or grader actually ran; binding a
label to a real artefact (hash of the system
and baseline builds, the distribution sampler,
and the oracle) and checking the runs used
those artefacts, registry completeness and
timestamping, a real frontier baseline, and all
Phase 130-134 TCB remain benchmark TCB. The v1
proposer is still synthetic, not a frontier
LLM, no such trial has been run against one,
and no lower-cost or superiority claim is made.
-/

/-- What a replication replicates: the system,
    the baseline it is compared against, the
    task distribution, and the grading oracle.
    Labels are `Nat`s here; binding a label to a
    real artefact hash is benchmark TCB. -/
structure ReplicationIdentity where
  system : Nat
  baseline : Nat
  distribution : Nat
  oracle : Nat
deriving DecidableEq, Repr

/-- A registry entry carrying its identity. -/
abbrev IdentifiedEntry :=
  ReplicationIdentity × (Commitment × List Trial)

/-- An identity names something only if every
    label is filled in: zero is the placeholder
    for "not recorded", and a replication of an
    unrecorded system replicates nothing
    quotable. -/
def identityNamed (i : ReplicationIdentity) :
    Prop :=
  i.system ≠ 0 ∧ i.baseline ≠ 0
  ∧ i.distribution ≠ 0 ∧ i.oracle ≠ 0

/-- The quotable claim for replications of one
    named comparison: a Phase 134 uniform
    registry whose entries all carry one
    identical, fully named identity. -/
def identifiedRegistryVerdict
    (entries : List IdentifiedEntry) : Prop :=
  uniformRegistryVerdict (entries.map Prod.snd)
  ∧ ∀ e ∈ entries, ∀ f ∈ entries,
      e.1 = f.1 ∧ identityNamed e.1

/-- An empty registry replicates nothing. -/
theorem identified_empty_fails :
    ¬ identifiedRegistryVerdict [] :=
  fun h => uniform_empty_fails h.1

/-- An identified registry is in particular a
    Phase 134 uniform registry: the new clause
    only strengthens. -/
theorem uniform_of_identified
    {entries : List IdentifiedEntry}
    (h : identifiedRegistryVerdict entries) :
    uniformRegistryVerdict (entries.map Prod.snd) :=
  h.1

/-- Every entry of an identified registry is
    itself a Phase 131 pass. -/
theorem identified_member
    {entries : List IdentifiedEntry}
    {e : IdentifiedEntry}
    (h : identifiedRegistryVerdict entries)
    (hm : e ∈ entries) :
    preregisteredVerdict e.2.1 e.2.2 :=
  uniform_member h.1 (List.mem_map.mpr ⟨e, hm, rfl⟩)

/-- Every member carries the identity of any
    chosen member: there is exactly one named
    comparison being replicated. -/
theorem identified_identity_eq
    {entries : List IdentifiedEntry}
    {e f : IdentifiedEntry}
    (h : identifiedRegistryVerdict entries)
    (he : e ∈ entries) (hf : f ∈ entries) :
    e.1 = f.1 :=
  (h.2 e he f hf).1

/-- Every member's identity is fully named:
    no zero placeholder labels. -/
theorem identified_identity_named
    {entries : List IdentifiedEntry}
    {e : IdentifiedEntry}
    (h : identifiedRegistryVerdict entries)
    (hm : e ∈ entries) :
    identityNamed e.1 :=
  (h.2 e hm e hm).2

/-- Two members naming different systems are not
    replications of one claim, however uniform
    their protocol numbers are. -/
theorem different_system_kills
    {entries : List IdentifiedEntry}
    {e f : IdentifiedEntry}
    (he : e ∈ entries) (hf : f ∈ entries)
    (hsys : e.1.system ≠ f.1.system) :
    ¬ identifiedRegistryVerdict entries :=
  fun h => hsys (by
    rw [identified_identity_eq h he hf])

/-- Likewise for different baselines: beating a
    weaker baseline is not a replication of
    beating the named one. -/
theorem different_baseline_kills
    {entries : List IdentifiedEntry}
    {e f : IdentifiedEntry}
    (he : e ∈ entries) (hf : f ∈ entries)
    (hbase : e.1.baseline ≠ f.1.baseline) :
    ¬ identifiedRegistryVerdict entries :=
  fun h => hbase (by
    rw [identified_identity_eq h he hf])

/-- Likewise for different task distributions:
    passes on easier tasks do not replicate a
    claim about the named distribution. -/
theorem different_distribution_kills
    {entries : List IdentifiedEntry}
    {e f : IdentifiedEntry}
    (he : e ∈ entries) (hf : f ∈ entries)
    (hdist : e.1.distribution ≠ f.1.distribution) :
    ¬ identifiedRegistryVerdict entries :=
  fun h => hdist (by
    rw [identified_identity_eq h he hf])

/-- Likewise for different oracles: a friendlier
    grader's pass is not a replication under the
    named grader. -/
theorem different_oracle_kills
    {entries : List IdentifiedEntry}
    {e f : IdentifiedEntry}
    (he : e ∈ entries) (hf : f ∈ entries)
    (horacle : e.1.oracle ≠ f.1.oracle) :
    ¬ identifiedRegistryVerdict entries :=
  fun h => horacle (by
    rw [identified_identity_eq h he hf])

/-- A member with an unfilled (zero) system
    label kills the claim: an unnamed system
    cannot be the subject of a replication
    count. -/
theorem zero_system_kills
    {entries : List IdentifiedEntry}
    {e : IdentifiedEntry}
    (hm : e ∈ entries) (hz : e.1.system = 0) :
    ¬ identifiedRegistryVerdict entries :=
  fun h => (identified_identity_named h hm).1 hz

/-- Headline bound, now for one named
    comparison: for any member `e`,
    `entries.length * (e.trialCount * e.floor)`
    is at most the number of distinct held-out
    tasks in the registry. N quotable
    replications of the same system against the
    same baseline need fresh held-out tasks
    scaling with N. -/
theorem identified_floor_bound
    {entries : List IdentifiedEntry}
    {e : IdentifiedEntry}
    (h : identifiedRegistryVerdict entries)
    (hm : e ∈ entries) :
    entries.length
        * (e.2.1.trialCount * e.2.1.floor)
      ≤ (registryHeldout
          (entries.map Prod.snd)).length := by
  have hb := uniform_floor_bound h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)
  rwa [List.length_map] at hb

/-- Total budget is forced per replication of
    the named comparison: exactly
    `entries.length` times the one protocol's
    `trialCount * budget`. -/
theorem identified_total_budget
    {entries : List IdentifiedEntry}
    {e : IdentifiedEntry}
    (h : identifiedRegistryVerdict entries)
    (hm : e ∈ entries) :
    registryTotalBudget (entries.map Prod.snd)
      = entries.length
        * (e.2.1.trialCount * e.2.1.budget) := by
  have hb := uniform_total_budget h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)
  rwa [List.length_map] at hb

/-- Two identified registries compose when their
    held-out lists are disjoint, neither tuning
    list touches the other's held-out list, every
    cross pair shares the protocol, and every
    cross pair carries the same identity:
    replications registered in two batches are
    one identified registry, checked across the
    seam. -/
theorem identified_append
    {a b : List IdentifiedEntry}
    (ha : identifiedRegistryVerdict a)
    (hb : identifiedRegistryVerdict b)
    (hheld : disjointTasks
      (registryHeldout (a.map Prod.snd))
      (registryHeldout (b.map Prod.snd)))
    (htune1 : disjointTasks
      (registryTuning (a.map Prod.snd))
      (registryHeldout (b.map Prod.snd)))
    (htune2 : disjointTasks
      (registryTuning (b.map Prod.snd))
      (registryHeldout (a.map Prod.snd)))
    (hproto : ∀ e ∈ a, ∀ f ∈ b,
      sameProtocol e.2.1 f.2.1)
    (hident : ∀ e ∈ a, ∀ f ∈ b, e.1 = f.1) :
    identifiedRegistryVerdict (a ++ b) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append]
    refine uniform_append ha.1 hb.1 hheld htune1
      htune2 ?_
    intro e he f hf
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    rcases List.mem_map.mp hf with ⟨f', hf', rfl⟩
    exact hproto e' he' f' hf'
  · intro e he f hf
    rcases List.mem_append.mp he with he | he <;>
      rcases List.mem_append.mp hf with hf | hf
    · exact ha.2 e he f hf
    · exact ⟨hident e he f hf,
        (ha.2 e he e he).2⟩
    · exact ⟨(hident f hf e he).symm,
        (hb.2 e he e he).2⟩
    · exact hb.2 e he f hf

/-- A passing combined identified registry
    restricts to its left part (when non-empty):
    splitting cannot manufacture an identity the
    whole did not have. -/
theorem identified_of_append_left
    {a b : List IdentifiedEntry}
    (h : identifiedRegistryVerdict (a ++ b))
    (hne : a ≠ []) :
    identifiedRegistryVerdict a := by
  refine ⟨?_, fun e he f hf => h.2 e
    (List.mem_append_left b he) f
    (List.mem_append_left b hf)⟩
  have h1 := h.1
  rw [List.map_append] at h1
  exact uniform_of_append_left h1 (fun hm => by
    apply hne
    cases a with
    | nil => rfl
    | cons x xs => simp at hm)

/-- Likewise for the right part. -/
theorem identified_of_append_right
    {a b : List IdentifiedEntry}
    (h : identifiedRegistryVerdict (a ++ b))
    (hne : b ≠ []) :
    identifiedRegistryVerdict b := by
  refine ⟨?_, fun e he f hf => h.2 e
    (List.mem_append_right a he) f
    (List.mem_append_right a hf)⟩
  have h1 := h.1
  rw [List.map_append] at h1
  exact uniform_of_append_right h1 (fun hm => by
    apply hne
    cases b with
    | nil => rfl
    | cons x xs => simp at hm)

/-- Concretely: the Phase 134 registry — two
    floor-2 entries on disjoint held-out tasks —
    under one identity (system 7, baseline 11,
    distribution 13, oracle 17) is an identified
    registry: two replications of one named
    comparison. Changing only the second entry's
    system label to 8 leaves the underlying
    entries untouched, so Phase 134 still passes,
    yet the identified claim fails: uniform
    numbers from a different system are not a
    replication of system 7's claim, and quoting
    them as two would pad the count with another
    system's pass. -/
theorem identified_registry_concrete :
    identifiedRegistryVerdict
        [(⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩])),
         (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩]))]
    ∧ uniformRegistryVerdict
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
    ∧ ¬ identifiedRegistryVerdict
        [(⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩])),
         (⟨8, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩]))] := by
  refine ⟨⟨uniform_registry_concrete.1, ?_⟩,
    uniform_registry_concrete.1,
    (by
      intro h
      have hId := h.2 _ (List.Mem.head _) _ (List.Mem.tail _ (List.Mem.head _))
      simp at hId)⟩
  intro e he f hf
  simp at he hf
  rcases he with rfl | rfl <;>
    rcases hf with rfl | rfl <;>
    exact ⟨rfl, by unfold identityNamed; decide⟩
