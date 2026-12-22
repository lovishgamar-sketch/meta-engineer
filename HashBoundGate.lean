import CommitOrderGate

/-! Phase 137: Artefact-hash binding gate —
the artefact committed is the artefact run.

Phase 136 forced every commitment to precede
every run, and Phase 135 bound replications to
one named system, baseline, distribution, and
oracle. Its honest scope still left
artefact-hash binding in the TCB, and that
hole is load-bearing: labels and ticks do not
stop a swap. Commit "system X" before any
run, then quietly run a tuned variant, a
different baseline build, or a patched grader
under the same labels — every earlier gate
still passes, because none of them ever asked
whether the thing that ran is the thing that
was committed.

This phase wraps each timed entry with a
committed artefact hash and a run artefact
hash. `hashBoundVerdict entries` is a Phase
136 commit-ordered pass on the underlying
timed entries plus, for every entry, the run
hash equal to the committed hash and non-zero
(zero is the unbound placeholder, not a hash).
Proved: a swapped artefact kills the claim
(`swapped_artefact_kills`), a zero hash kills
it (`zero_hash_kills`), the Phase 136 bounds
carry over (`hash_bound_floor_bound`,
`hash_bound_total_budget`), registries compose
across the Phase 136 seam and restrict to each
non-empty part. Concretely
(`hash_bound_concrete`): the Phase 136
two-entry registry with matching non-zero
hashes passes, while changing only the second
entry's run hash leaves the underlying timed
registry untouched, so Phase 136 still passes,
yet the claim fails here — what ran is not
what was committed.

Honest scope: hashes are labels here; that a
hash is a collision-resistant digest of the
actual system, baseline, distribution, and
grader artefacts, computed by someone the
experimenter does not control, registry
completeness, a real uncontrolled clock, a
real frontier baseline, and all Phase 130-136
TCB remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- A timed entry with its committed artefact
    hash and run artefact hash: what was
    registered, and what actually ran. -/
abbrev HashBoundEntry :=
  Nat × Nat × TimedEntry

/-- The quotable claim for a hash-bound
    registry: a Phase 136 commit-ordered
    registry in which every entry ran exactly
    the artefact it committed, under a real
    (non-zero) hash. -/
def hashBoundVerdict
    (entries : List HashBoundEntry) : Prop :=
  commitOrderedVerdict
      (entries.map (fun e => e.2.2))
  ∧ ∀ e ∈ entries, e.1 = e.2.1 ∧ e.1 ≠ 0

/-- An empty registry replicates nothing. -/
theorem hash_bound_empty_fails :
    ¬ hashBoundVerdict [] :=
  fun h => commit_ordered_empty_fails h.1

/-- A hash-bound registry is in particular a
    Phase 136 commit-ordered registry: the new
    clause only strengthens. -/
theorem commit_ordered_of_hash_bound
    {entries : List HashBoundEntry}
    (h : hashBoundVerdict entries) :
    commitOrderedVerdict
      (entries.map (fun e => e.2.2)) :=
  h.1

/-- Every entry of a hash-bound registry is
    itself a Phase 131 pass. -/
theorem hash_bound_member
    {entries : List HashBoundEntry}
    {e : HashBoundEntry}
    (h : hashBoundVerdict entries)
    (hm : e ∈ entries) :
    preregisteredVerdict e.2.2.2.2.2.1
      e.2.2.2.2.2.2 :=
  commit_ordered_member h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)

/-- What ran is what was committed, entry by
    entry. -/
theorem run_hash_eq_committed
    {entries : List HashBoundEntry}
    {e : HashBoundEntry}
    (h : hashBoundVerdict entries)
    (hm : e ∈ entries) :
    e.1 = e.2.1 :=
  (h.2 e hm).1

/-- And the binding is a real hash, not the
    zero placeholder. -/
theorem committed_hash_nonzero
    {entries : List HashBoundEntry}
    {e : HashBoundEntry}
    (h : hashBoundVerdict entries)
    (hm : e ∈ entries) :
    e.1 ≠ 0 :=
  (h.2 e hm).2

/-- A swapped artefact kills the claim: if
    the run hash differs from the committed
    hash, the quoted replication is of a system
    nobody committed to, however clean its
    labels and ticks look. -/
theorem swapped_artefact_kills
    {entries : List HashBoundEntry}
    {e : HashBoundEntry}
    (hm : e ∈ entries) (hswap : e.1 ≠ e.2.1) :
    ¬ hashBoundVerdict entries :=
  fun h => hswap (run_hash_eq_committed h hm)

/-- A zero committed hash kills the claim:
    an unbound placeholder binds nothing, even
    if the run hash is also zero. -/
theorem zero_hash_kills
    {entries : List HashBoundEntry}
    {e : HashBoundEntry}
    (hm : e ∈ entries) (hz : e.1 = 0) :
    ¬ hashBoundVerdict entries :=
  fun h => committed_hash_nonzero h hm hz

/-- Headline bound carries over: N hash-bound
    replications of one named comparison still
    need fresh held-out tasks scaling with N. -/
theorem hash_bound_floor_bound
    {entries : List HashBoundEntry}
    {e : HashBoundEntry}
    (h : hashBoundVerdict entries)
    (hm : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          (((entries.map (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length := by
  have hb := commit_ordered_floor_bound h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)
  rwa [List.length_map] at hb

/-- Total budget carries over: exactly
    `entries.length` times the one protocol's
    `trialCount * budget`, now for artefacts
    bound at commit time. -/
theorem hash_bound_total_budget
    {entries : List HashBoundEntry}
    {e : HashBoundEntry}
    (h : hashBoundVerdict entries)
    (hm : e ∈ entries) :
    registryTotalBudget
        (((entries.map (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.1.budget) := by
  have hb := commit_ordered_total_budget h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)
  rwa [List.length_map] at hb

/-- Two hash-bound registries compose across
    the Phase 136 seam: the seam conditions
    are stated on the underlying timed
    entries, and the hash clause is per-entry,
    so it composes for free. -/
theorem hash_bound_append
    {a b : List HashBoundEntry}
    (ha : hashBoundVerdict a)
    (hb : hashBoundVerdict b)
    (hheld : disjointTasks
      (registryHeldout
        (((a.map (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd))
      (registryHeldout
        (((b.map (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd)))
    (htune1 : disjointTasks
      (registryTuning
        (((a.map (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd))
      (registryHeldout
        (((b.map (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd)))
    (htune2 : disjointTasks
      (registryTuning
        (((b.map (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd))
      (registryHeldout
        (((a.map (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd)))
    (hproto : ∀ e ∈ a.map (fun x => x.2.2),
      ∀ f ∈ b.map (fun x => x.2.2),
      sameProtocol e.2.2.2.1 f.2.2.2.1)
    (hident : ∀ e ∈ a.map (fun x => x.2.2),
      ∀ f ∈ b.map (fun x => x.2.2),
      e.2.2.1 = f.2.2.1)
    (hcross1 : ∀ e ∈ a.map (fun x => x.2.2),
      ∀ f ∈ b.map (fun x => x.2.2), e.1 < f.2.1)
    (hcross2 : ∀ e ∈ b.map (fun x => x.2.2),
      ∀ f ∈ a.map (fun x => x.2.2), e.1 < f.2.1) :
    hashBoundVerdict (a ++ b) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append]
    exact commit_ordered_append ha.1 hb.1
      hheld htune1 htune2 hproto hident
      hcross1 hcross2
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact ha.2 e he
    · exact hb.2 e he

/-- A passing combined hash-bound registry
    restricts to its left part (when
    non-empty): splitting cannot manufacture a
    binding the whole did not have. -/
theorem hash_bound_of_append_left
    {a b : List HashBoundEntry}
    (h : hashBoundVerdict (a ++ b))
    (hne : a ≠ []) :
    hashBoundVerdict a := by
  refine ⟨?_, fun e he => h.2 e
    (List.mem_append_left b he)⟩
  have h1 := h.1
  rw [List.map_append] at h1
  exact commit_ordered_of_append_left h1
    (fun hm => by
      apply hne
      cases a with
      | nil => rfl
      | cons x xs => simp at hm)

/-- Likewise for the right part. -/
theorem hash_bound_of_append_right
    {a b : List HashBoundEntry}
    (h : hashBoundVerdict (a ++ b))
    (hne : b ≠ []) :
    hashBoundVerdict b := by
  refine ⟨?_, fun e he => h.2 e
    (List.mem_append_right a he)⟩
  have h1 := h.1
  rw [List.map_append] at h1
  exact commit_ordered_of_append_right h1
    (fun hm => by
      apply hne
      cases b with
      | nil => rfl
      | cons x xs => simp at hm)

/-- Concretely: the Phase 136 two-entry
    registry with matching non-zero artefact
    hashes (101 and 102, committed and run) is
    hash-bound. Changing only the second
    entry's run hash to 999 leaves the
    underlying timed registry untouched, so
    Phase 136 still passes, yet the claim
    fails here: the second replication ran an
    artefact nobody committed to. -/
theorem hash_bound_concrete :
    hashBoundVerdict
        [(101, 101, (1, 10, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩])))),
         (102, 102, (2, 11, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩]))))]
    ∧ commitOrderedVerdict
        [(1, 10, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩]))), (2, 11, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩])))]
    ∧ ¬ hashBoundVerdict
        [(101, 101, (1, 10, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [3, 4]⟩])))),
         (102, 999, (2, 11, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [7, 8]⟩]))))] := by
  refine ⟨⟨commit_ordered_concrete.1, ?_⟩,
    commit_ordered_concrete.1, ?_⟩
  · intro e he
    simp at he
    rcases he with rfl | rfl <;> decide
  · intro h
    have heq := (h.2 _ (List.Mem.tail _
      (List.Mem.head _))).1
    simp at heq
