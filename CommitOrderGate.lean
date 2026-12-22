import IdentityBoundGate

/-! Phase 136: Commit-order gate — every
replication must be committed before any run
in the registry starts, not merely before its
own run.

Phase 135 bound replications to one named
system, baseline, distribution, and oracle.
Its honest scope still left registry
timestamping in the TCB, and that hole is
load-bearing: a registry where each entry is
committed before its own run can still be
built adaptively — run replication one, see
it pass, then register replication two;
had the first failed, no second entry would
exist and the failure would never be quoted.
Per-entry preregistration does not stop
optional stopping across entries; only
committing the whole registry before the
first run does.

This phase wraps each identified entry with a
commit tick and a run tick.
`commitOrderedVerdict entries` is a Phase 135
identified pass on the underlying entries plus
every commit tick strictly before every run
tick in the registry. Proved: a commit at or
after its own run kills the claim
(`late_commit_kills`), a commit at or after
*any* member's run kills it
(`adaptive_registration_kills`) — registering
after seeing an earlier replication's result
is exactly the excluded shape — and the
Phase 135 bounds carry over
(`commit_ordered_floor_bound`,
`commit_ordered_total_budget`). Registries
compose across a seam where every commit on
either side precedes every run on the other,
and restrict to each non-empty part.
Concretely (`commit_ordered_concrete`): the
Phase 135 two-entry registry committed at
ticks 1 and 2 with runs at 10 and 11 passes,
while moving only the second commit to tick
10 — the moment the first run starts — keeps
the Phase 135 verdict passing yet fails here.

Honest scope: ticks are labels here; that a
tick is a real timestamp from a clock nobody
in the experiment controls, that the registry
contains every commitment ever made (a
discarded registry is invisible to this gate),
artefact-hash binding from Phase 135, a real
frontier baseline, and all Phase 130-135 TCB
remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- An identified entry with its commit tick
    and run tick: when the commitment was
    registered, and when its trials ran. -/
abbrev TimedEntry :=
  Nat × Nat × IdentifiedEntry

/-- The quotable claim for a non-adaptive
    registry: a Phase 135 identified registry
    in which every commitment precedes every
    run, so no entry was registered with
    knowledge of any member's result. -/
def commitOrderedVerdict
    (entries : List TimedEntry) : Prop :=
  identifiedRegistryVerdict
      (entries.map (fun e => e.2.2))
  ∧ ∀ e ∈ entries, ∀ f ∈ entries, e.1 < f.2.1

/-- An empty registry replicates nothing. -/
theorem commit_ordered_empty_fails :
    ¬ commitOrderedVerdict [] :=
  fun h => identified_empty_fails h.1

/-- A commit-ordered registry is in particular
    a Phase 135 identified registry: the new
    clause only strengthens. -/
theorem identified_of_commit_ordered
    {entries : List TimedEntry}
    (h : commitOrderedVerdict entries) :
    identifiedRegistryVerdict
      (entries.map (fun e => e.2.2)) :=
  h.1

/-- Every entry of a commit-ordered registry
    is itself a Phase 131 pass. -/
theorem commit_ordered_member
    {entries : List TimedEntry}
    {e : TimedEntry}
    (h : commitOrderedVerdict entries)
    (hm : e ∈ entries) :
    preregisteredVerdict e.2.2.2.1 e.2.2.2.2 :=
  identified_member h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)

/-- Every commit precedes every run, including
    its own: the whole registry was fixed
    before any result existed. -/
theorem commit_before_any_run
    {entries : List TimedEntry}
    {e f : TimedEntry}
    (h : commitOrderedVerdict entries)
    (he : e ∈ entries) (hf : f ∈ entries) :
    e.1 < f.2.1 :=
  h.2 e he f hf

/-- In particular each commitment precedes its
    own run: ordinary preregistration is the
    special case, not the whole claim. -/
theorem commit_before_own_run
    {entries : List TimedEntry}
    {e : TimedEntry}
    (h : commitOrderedVerdict entries)
    (hm : e ∈ entries) :
    e.1 < e.2.1 :=
  h.2 e hm e hm

/-- A commitment registered at or after its own
    run kills the claim: that is a result
    dressed as a prediction. -/
theorem late_commit_kills
    {entries : List TimedEntry}
    {e : TimedEntry}
    (hm : e ∈ entries) (hlate : e.2.1 ≤ e.1) :
    ¬ commitOrderedVerdict entries :=
  fun h => Nat.not_lt.mpr hlate
    (commit_before_own_run h hm)

/-- A commitment registered at or after *any*
    member's run kills the claim, even if it
    precedes its own run: registering the next
    replication only after the previous one
    passed is optional stopping, and the
    resulting count is not quotable. -/
theorem adaptive_registration_kills
    {entries : List TimedEntry}
    {e f : TimedEntry}
    (he : e ∈ entries) (hf : f ∈ entries)
    (hlate : f.2.1 ≤ e.1) :
    ¬ commitOrderedVerdict entries :=
  fun h => Nat.not_lt.mpr hlate
    (commit_before_any_run h he hf)

/-- Headline bound carries over: N
    non-adaptively committed replications of
    one named comparison still need fresh
    held-out tasks scaling with N. -/
theorem commit_ordered_floor_bound
    {entries : List TimedEntry}
    {e : TimedEntry}
    (h : commitOrderedVerdict entries)
    (hm : e ∈ entries) :
    entries.length
        * (e.2.2.2.1.trialCount
          * e.2.2.2.1.floor)
      ≤ (registryHeldout
          ((entries.map (fun x => x.2.2)).map
            Prod.snd)).length := by
  have hb := identified_floor_bound h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)
  rwa [List.length_map] at hb

/-- Total budget carries over: exactly
    `entries.length` times the one protocol's
    `trialCount * budget`, now with the whole
    spend committed before the first run. -/
theorem commit_ordered_total_budget
    {entries : List TimedEntry}
    {e : TimedEntry}
    (h : commitOrderedVerdict entries)
    (hm : e ∈ entries) :
    registryTotalBudget
        ((entries.map (fun x => x.2.2)).map
          Prod.snd)
      = entries.length
        * (e.2.2.2.1.trialCount
          * e.2.2.2.1.budget) := by
  have hb := identified_total_budget h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)
  rwa [List.length_map] at hb

/-- Two commit-ordered registries compose when
    the Phase 135 seam conditions hold and
    every commit on either side precedes every
    run on the other: batches registered at
    different times are one non-adaptive
    registry only if neither batch saw the
    other's runs before committing. -/
theorem commit_ordered_append
    {a b : List TimedEntry}
    (ha : commitOrderedVerdict a)
    (hb : commitOrderedVerdict b)
    (hheld : disjointTasks
      (registryHeldout
        ((a.map (fun e => e.2.2)).map Prod.snd))
      (registryHeldout
        ((b.map (fun e => e.2.2)).map Prod.snd)))
    (htune1 : disjointTasks
      (registryTuning
        ((a.map (fun e => e.2.2)).map Prod.snd))
      (registryHeldout
        ((b.map (fun e => e.2.2)).map Prod.snd)))
    (htune2 : disjointTasks
      (registryTuning
        ((b.map (fun e => e.2.2)).map Prod.snd))
      (registryHeldout
        ((a.map (fun e => e.2.2)).map Prod.snd)))
    (hproto : ∀ e ∈ a, ∀ f ∈ b,
      sameProtocol e.2.2.2.1 f.2.2.2.1)
    (hident : ∀ e ∈ a, ∀ f ∈ b,
      e.2.2.1 = f.2.2.1)
    (hcross1 : ∀ e ∈ a, ∀ f ∈ b, e.1 < f.2.1)
    (hcross2 : ∀ e ∈ b, ∀ f ∈ a, e.1 < f.2.1) :
    commitOrderedVerdict (a ++ b) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append]
    refine identified_append ha.1 hb.1 hheld
      htune1 htune2 ?_ ?_
    · intro e he f hf
      rcases List.mem_map.mp he with ⟨e', he', rfl⟩
      rcases List.mem_map.mp hf with ⟨f', hf', rfl⟩
      exact hproto e' he' f' hf'
    · intro e he f hf
      rcases List.mem_map.mp he with ⟨e', he', rfl⟩
      rcases List.mem_map.mp hf with ⟨f', hf', rfl⟩
      exact hident e' he' f' hf'
  · intro e he f hf
    rcases List.mem_append.mp he with he | he <;>
      rcases List.mem_append.mp hf with hf | hf
    · exact ha.2 e he f hf
    · exact hcross1 e he f hf
    · exact hcross2 e he f hf
    · exact hb.2 e he f hf

/-- A passing combined commit-ordered registry
    restricts to its left part (when non-empty):
    splitting cannot manufacture a commit order
    the whole did not have. -/
theorem commit_ordered_of_append_left
    {a b : List TimedEntry}
    (h : commitOrderedVerdict (a ++ b))
    (hne : a ≠ []) :
    commitOrderedVerdict a := by
  refine ⟨?_, fun e he f hf => h.2 e
    (List.mem_append_left b he) f
    (List.mem_append_left b hf)⟩
  have h1 := h.1
  rw [List.map_append] at h1
  exact identified_of_append_left h1 (fun hm => by
    apply hne
    cases a with
    | nil => rfl
    | cons x xs => simp at hm)

/-- Likewise for the right part. -/
theorem commit_ordered_of_append_right
    {a b : List TimedEntry}
    (h : commitOrderedVerdict (a ++ b))
    (hne : b ≠ []) :
    commitOrderedVerdict b := by
  refine ⟨?_, fun e he f hf => h.2 e
    (List.mem_append_right a he) f
    (List.mem_append_right a hf)⟩
  have h1 := h.1
  rw [List.map_append] at h1
  exact identified_of_append_right h1 (fun hm => by
    apply hne
    cases b with
    | nil => rfl
    | cons x xs => simp at hm)

/-- Concretely: the Phase 135 two-entry
    registry committed at ticks 1 and 2, runs
    at 10 and 11, is commit-ordered — both
    replications were fixed before either ran.
    Moving only the second commit to tick 10,
    when the first run starts, leaves the
    underlying identified registry untouched, so
    Phase 135 still passes, yet the claim fails
    here: the second replication was registered
    with the first result in hand, and had the
    first failed it need never have existed. -/
theorem commit_ordered_concrete :
    commitOrderedVerdict
        [(1, 10, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]))),
         (2, 11, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩])))]
    ∧ identifiedRegistryVerdict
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
    ∧ ¬ commitOrderedVerdict
        [(1, 10, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]))),
         (10, 11, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩])))] := by
  refine ⟨⟨identified_registry_concrete.1, ?_⟩,
    identified_registry_concrete.1,
    (by
      intro h
      have hlt := h.2 _ (List.Mem.tail _
        (List.Mem.head _)) _ (List.Mem.head _)
      simp at hlt)⟩
  intro e he f hf
  simp at he hf
  rcases he with rfl | rfl <;>
    rcases hf with rfl | rfl <;> decide
