import CompleteRegistryGate

/-! Phase 139: Anchored-manifest gate — the
registry must match a manifest committed
outside it.

Phase 138 made a presented registry internally
complete against its committed total: indices
exactly `0 … length-1`, length equal to the
total. But everything checked there is inside
the presented artefact. An experimenter who
controls the whole presentation can renumber a
surviving subset, rewrite the total to match,
or substitute different artefacts under fresh
hashes, and Phase 138 still passes — nothing
compared the registry against anything the
experimenter could not also rewrite.

This phase adds that external comparison. A
manifest is the list of `(index, committed
artefact hash)` pairs, committed before any
run to a party the experimenter does not
control (a timestamping service, a public
append-only log, a counterparty). 
`anchoredVerdict manifest entries` is a Phase
138 complete registry against `manifest.length`
whose own `(index, hash)` sequence equals the
manifest exactly. Proved: any mismatch kills
the claim (`manifest_mismatch_kills`), every
entry's pair occurs in the manifest
(`anchored_pair_mem_manifest`), the manifest's
indices are forced to `0 … length-1`
(`manifest_indices`) with non-zero hashes
(`manifest_hash_nonzero`), two registries
anchored to the same manifest agree on every
index and hash (`anchored_unique_manifest`),
the Phase 138 bounds carry over, and anchored
registries compose under the Phase 138 seam
with manifests concatenating (second shifted).
Concretely (`anchored_concrete`): the Phase 138
registry anchors to `[(0,101),(1,102)]`;
swapping only the two artefact hashes still
passes Phase 138 complete yet fails here,
because the presented registry no longer is
the committed one.

Honest scope: the manifest is a label list;
that it was really committed beforehand to an
independent party, that hashes are
collision-resistant digests of the actual
artefacts, registry completeness beyond this
manifest, a real uncontrolled clock, a real
frontier baseline, and all Phase 130-138 TCB
remain benchmark TCB. A manifest the
experimenter can rewrite anchors nothing. The
v1 proposer is still synthetic, not a frontier
LLM, and no lower-cost or superiority claim
is made.
-/

/-- The manifest a registry presents: its
    `(index, committed artefact hash)` pairs
    in order. -/
def manifestOf (entries : List IndexedEntry) :
    List (Nat × Nat) :=
  entries.map (fun e => (e.1, e.2.1))

/-- The quotable claim for an anchored
    registry: Phase 138 complete against the
    manifest's length, and presenting exactly
    the externally committed manifest. -/
def anchoredVerdict (manifest : List (Nat × Nat))
    (entries : List IndexedEntry) : Prop :=
  completeVerdict manifest.length entries
  ∧ manifestOf entries = manifest

/-- An empty registry replicates nothing,
    whatever manifest was committed. -/
theorem anchored_empty_fails
    (manifest : List (Nat × Nat)) :
    ¬ anchoredVerdict manifest [] :=
  fun h => complete_empty_fails _ h.1

/-- An anchored registry is in particular a
    Phase 138 complete registry: the manifest
    clause only strengthens. -/
theorem complete_of_anchored
    {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    (h : anchoredVerdict manifest entries) :
    completeVerdict manifest.length entries :=
  h.1

/-- Every entry of an anchored registry is
    itself a Phase 131 pass. -/
theorem anchored_member
    {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : anchoredVerdict manifest entries)
    (hm : e ∈ entries) :
    preregisteredVerdict e.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2 :=
  complete_member h.1 hm

/-- The presented length is the manifest
    length: the external commitment fixes the
    count, not the presenter. -/
theorem anchored_length
    {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    (h : anchoredVerdict manifest entries) :
    entries.length = manifest.length :=
  h.1.2.2

/-- Any deviation from the committed manifest
    kills the claim: a renumbered, reordered,
    substituted, or truncated presentation is
    not the registry that was committed. -/
theorem manifest_mismatch_kills
    {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    (hne : manifestOf entries ≠ manifest) :
    ¬ anchoredVerdict manifest entries :=
  fun h => hne h.2

/-- Every entry's `(index, hash)` pair occurs
    in the committed manifest. -/
theorem anchored_pair_mem_manifest
    {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : anchoredVerdict manifest entries)
    (hm : e ∈ entries) :
    (e.1, e.2.1) ∈ manifest := by
  rw [← h.2]
  exact List.mem_map.mpr ⟨e, hm, rfl⟩

/-- The manifest itself is forced gap-free:
    its indices are exactly `0 … length-1`, so
    a manifest with a hole can anchor nothing. -/
theorem manifest_indices
    {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    (h : anchoredVerdict manifest entries) :
    manifest.map Prod.fst
      = List.range manifest.length := by
  have hidx := h.1.2.1
  have hlen : manifest.length = entries.length := by
    rw [← h.2, manifestOf, List.length_map]
  rw [hlen, ← h.2, manifestOf, List.map_map]
  exact hidx

/-- Every hash in an anchored manifest is
    non-zero: no placeholder slot was
    committed. -/
theorem manifest_hash_nonzero
    {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {p : Nat × Nat}
    (h : anchoredVerdict manifest entries)
    (hm : p ∈ manifest) :
    p.2 ≠ 0 := by
  rw [← h.2] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact committed_hash_nonzero h.1.1
    (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- Two registries anchored to the same
    manifest agree on every index and committed
    hash, in order: the anchor pins the
    registry's identity, so a second, different
    presentation cannot also be the committed
    one. -/
theorem anchored_unique_manifest
    {manifest : List (Nat × Nat)}
    {a b : List IndexedEntry}
    (ha : anchoredVerdict manifest a)
    (hb : anchoredVerdict manifest b) :
    manifestOf a = manifestOf b := by
  rw [ha.2, hb.2]

/-- Headline bound carries over: N anchored
    replications of one named comparison still
    need fresh held-out tasks scaling with N. -/
theorem anchored_floor_bound
    {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : anchoredVerdict manifest entries)
    (hm : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          ((((entries.map Prod.snd).map
            (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length :=
  complete_floor_bound h.1 hm

/-- Total budget carries over: exactly
    `entries.length` times the one protocol's
    `trialCount * budget`, now for a registry
    matching its external manifest. -/
theorem anchored_total_budget
    {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : anchoredVerdict manifest entries)
    (hm : e ∈ entries) :
    registryTotalBudget
        ((((entries.map Prod.snd).map
          (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.budget) :=
  complete_total_budget h.1 hm

/-- Anchored registries compose under the
    Phase 138 seam: the combined registry
    anchors to the first manifest followed by
    the second manifest shifted by the first
    manifest's length. -/
theorem anchored_append_shifted
    {ma mb : List (Nat × Nat)}
    {a b : List IndexedEntry}
    (ha : anchoredVerdict ma a)
    (hb : anchoredVerdict mb b)
    (hheld : disjointTasks
      (registryHeldout
        ((((a.map Prod.snd).map
          (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd))
      (registryHeldout
        ((((b.map Prod.snd).map
          (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd)))
    (htune1 : disjointTasks
      (registryTuning
        ((((a.map Prod.snd).map
          (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd))
      (registryHeldout
        ((((b.map Prod.snd).map
          (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd)))
    (htune2 : disjointTasks
      (registryTuning
        ((((b.map Prod.snd).map
          (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd))
      (registryHeldout
        ((((a.map Prod.snd).map
          (fun e => e.2.2)).map
          (fun e => e.2.2)).map Prod.snd)))
    (hproto : ∀ e ∈ (a.map Prod.snd).map
        (fun x => x.2.2),
      ∀ f ∈ (b.map Prod.snd).map
        (fun x => x.2.2),
      sameProtocol e.2.2.2.1 f.2.2.2.1)
    (hident : ∀ e ∈ (a.map Prod.snd).map
        (fun x => x.2.2),
      ∀ f ∈ (b.map Prod.snd).map
        (fun x => x.2.2),
      e.2.2.1 = f.2.2.1)
    (hcross1 : ∀ e ∈ (a.map Prod.snd).map
        (fun x => x.2.2),
      ∀ f ∈ (b.map Prod.snd).map
        (fun x => x.2.2), e.1 < f.2.1)
    (hcross2 : ∀ e ∈ (b.map Prod.snd).map
        (fun x => x.2.2),
      ∀ f ∈ (a.map Prod.snd).map
        (fun x => x.2.2), e.1 < f.2.1) :
    anchoredVerdict
      (ma ++ mb.map (fun p => (p.1 + ma.length, p.2)))
      (a ++ b.map (fun e => (e.1 + ma.length, e.2))) := by
  refine ⟨?_, ?_⟩
  · have hcomp := complete_append_shifted
      ha.1 hb.1 hheld htune1 htune2 hproto
      hident hcross1 hcross2
    rw [List.length_append, List.length_map]
    exact hcomp
  · rw [manifestOf, List.map_append, ← ha.2,
      ← hb.2]
    congr 1
    rw [manifestOf, manifestOf, List.map_map,
      List.map_map]
    rfl

/-- Concretely: the Phase 138 two-entry
    registry anchors to manifest
    `[(0,101),(1,102)]`. Swapping only the two
    artefact hashes (each entry still runs what
    it commits, indices and total untouched)
    still passes Phase 138 complete, yet fails
    here: the presented registry is not the
    committed one. -/
theorem anchored_concrete :
    anchoredVerdict [(0, 101), (1, 102)]
        [(0, (101, 101, (1, 10, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩,
             [3, 4]⟩]))))),
         (1, (102, 102, (2, 11, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩,
             [7, 8]⟩])))))]
    ∧ completeVerdict 2
        [(0, (102, 102, (1, 10, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩,
             [3, 4]⟩]))))),
         (1, (101, 101, (2, 11, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩,
             [7, 8]⟩])))))]
    ∧ ¬ anchoredVerdict [(0, 101), (1, 102)]
        [(0, (102, 102, (1, 10, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩,
             [3, 4]⟩]))))),
         (1, (101, 101, (2, 11, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩,
             [7, 8]⟩])))))] := by
  refine ⟨⟨complete_concrete.1, rfl⟩, ?_, ?_⟩
  · refine ⟨⟨hash_bound_concrete.1.1, ?_⟩,
      rfl, rfl⟩
    decide
  · exact manifest_mismatch_kills (by decide)
