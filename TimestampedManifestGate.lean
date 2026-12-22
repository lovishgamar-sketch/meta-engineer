import AnchoredManifestGate

/-! Phase 140: Timestamped-manifest gate — the
manifest must be committed before any entry.

Phase 139 anchored the registry to a manifest
committed outside it, but the manifest carried
no time. An experimenter who ran the trials
first, saw which artefacts passed, and only
then wrote a manifest naming exactly those
artefacts would still pass Phase 139: the
anchor was forged after the results existed,
and nothing in the gate ordered the manifest
against the entries it claims to pre-commit.

This phase adds that ordering.
`timestampedVerdict tick manifest entries` is
a Phase 139 anchored registry whose manifest
tick is strictly before every entry's commit
tick — hence, by Phase 136, strictly before
every run tick too. Proved: a manifest tick at
or after any entry's commit kills the claim
(`late_manifest_kills`), a tick at or after
any run kills it (`manifest_after_run_kills`),
the manifest precedes every commit and every
run (`manifest_before_commit`,
`manifest_before_run`), two registries under
the same manifest still agree
(`timestamped_unique_manifest`), the Phase 139
bounds carry over, and timestamped registries
under one manifest tick compose under the
Phase 139 seam. Concretely
(`timestamped_concrete`): the Phase 139
registry under manifest `[(0,101),(1,102)]`
passes at tick 0 (commits at 1 and 2), while
tick 1 — the moment the first entry commits —
still passes Phase 139 anchored yet fails
here.

Honest scope: the tick is a label; that it is
a real timestamp from a clock the experimenter
does not control, that the manifest was really
lodged with an independent party at that tick
rather than backdated, that no other manifest
was lodged and discarded, collision-resistant
hashes, a real frontier baseline, and all
Phase 130-139 TCB remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier
LLM, and no lower-cost or superiority claim
is made.
-/

/-- The quotable claim for a timestamped
    manifest: Phase 139 anchored, with the
    manifest tick strictly before every
    entry's commit tick. -/
def timestampedVerdict (tick : Nat)
    (manifest : List (Nat × Nat))
    (entries : List IndexedEntry) : Prop :=
  anchoredVerdict manifest entries
  ∧ ∀ e ∈ entries, tick < e.2.2.2.1

/-- An empty registry replicates nothing,
    whatever tick and manifest are claimed. -/
theorem timestamped_empty_fails
    (tick : Nat) (manifest : List (Nat × Nat)) :
    ¬ timestampedVerdict tick manifest [] :=
  fun h => anchored_empty_fails manifest h.1

/-- A timestamped registry is in particular a
    Phase 139 anchored registry: the tick
    clause only strengthens. -/
theorem anchored_of_timestamped
    {tick : Nat} {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    (h : timestampedVerdict tick manifest entries) :
    anchoredVerdict manifest entries :=
  h.1

/-- Every entry of a timestamped registry is
    itself a Phase 131 pass. -/
theorem timestamped_member
    {tick : Nat} {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : timestampedVerdict tick manifest entries)
    (hm : e ∈ entries) :
    preregisteredVerdict e.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2 :=
  anchored_member h.1 hm

/-- The manifest precedes every entry's
    commitment: the whole registry was named
    before any part of it was registered. -/
theorem manifest_before_commit
    {tick : Nat} {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : timestampedVerdict tick manifest entries)
    (hm : e ∈ entries) :
    tick < e.2.2.2.1 :=
  h.2 e hm

/-- Hence the manifest also precedes every
    run: by Phase 136 each commit precedes its
    own run, so no result existed when the
    manifest was lodged. -/
theorem manifest_before_run
    {tick : Nat} {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : timestampedVerdict tick manifest entries)
    (hm : e ∈ entries) :
    tick < e.2.2.2.2.1 := by
  have htimed : e.2.2.2 ∈
      (entries.map Prod.snd).map
        (fun x => x.2.2) :=
    List.mem_map.mpr
      ⟨e.2, List.mem_map.mpr ⟨e, hm, rfl⟩, rfl⟩
  have hcommit := h.1.1.1.1.2 e.2.2.2 htimed
    e.2.2.2 htimed
  exact Nat.lt_trans (h.2 e hm) hcommit

/-- A manifest tick at or after any entry's
    commit kills the claim: that manifest was
    written with knowledge of a registration
    it claims to have pre-committed. -/
theorem late_manifest_kills
    {tick : Nat} {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (hm : e ∈ entries) (hlate : e.2.2.2.1 ≤ tick) :
    ¬ timestampedVerdict tick manifest entries :=
  fun h => Nat.not_lt.mpr hlate
    (manifest_before_commit h hm)

/-- A manifest tick at or after any run kills
    the claim a fortiori: results already
    existed when the manifest appeared. -/
theorem manifest_after_run_kills
    {tick : Nat} {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (hm : e ∈ entries) (hlate : e.2.2.2.2.1 ≤ tick) :
    ¬ timestampedVerdict tick manifest entries :=
  fun h => Nat.not_lt.mpr hlate
    (manifest_before_run h hm)

/-- The manifest is still forced gap-free with
    the registry's length: Phase 139's shape
    constraints are untouched by the tick. -/
theorem timestamped_manifest_indices
    {tick : Nat} {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    (h : timestampedVerdict tick manifest entries) :
    manifest.map Prod.fst
      = List.range manifest.length :=
  manifest_indices h.1

/-- Two timestamped registries under the same
    manifest agree on every index and hash,
    whatever their ticks: the anchor still
    pins the registry's identity. -/
theorem timestamped_unique_manifest
    {ta tb : Nat} {manifest : List (Nat × Nat)}
    {a b : List IndexedEntry}
    (ha : timestampedVerdict ta manifest a)
    (hb : timestampedVerdict tb manifest b) :
    manifestOf a = manifestOf b :=
  anchored_unique_manifest ha.1 hb.1

/-- Headline bound carries over: N
    timestamped replications of one named
    comparison still need fresh held-out tasks
    scaling with N. -/
theorem timestamped_floor_bound
    {tick : Nat} {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : timestampedVerdict tick manifest entries)
    (hm : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          ((((entries.map Prod.snd).map
            (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length :=
  anchored_floor_bound h.1 hm

/-- Total budget carries over: exactly
    `entries.length` times the one protocol's
    `trialCount * budget`, now for a registry
    named before any of it was committed. -/
theorem timestamped_total_budget
    {tick : Nat} {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : timestampedVerdict tick manifest entries)
    (hm : e ∈ entries) :
    registryTotalBudget
        ((((entries.map Prod.snd).map
          (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.budget) :=
  anchored_total_budget h.1 hm

/-- Timestamped registries under one manifest
    tick compose under the Phase 139 seam:
    shifting the second registry's indices
    does not move its commit ticks, so the
    shared tick still precedes every commit
    in the combined registry. -/
theorem timestamped_append_shifted
    {tick : Nat}
    {ma mb : List (Nat × Nat)}
    {a b : List IndexedEntry}
    (ha : timestampedVerdict tick ma a)
    (hb : timestampedVerdict tick mb b)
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
    timestampedVerdict tick
      (ma ++ mb.map (fun p => (p.1 + ma.length, p.2)))
      (a ++ b.map (fun e => (e.1 + ma.length, e.2))) := by
  refine ⟨anchored_append_shifted ha.1 hb.1
    hheld htune1 htune2 hproto hident hcross1
    hcross2, ?_⟩
  intro e he
  rcases List.mem_append.mp he with hea | heb
  · exact ha.2 e hea
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp heb
    exact hb.2 f hf

/-- Concretely: the Phase 139 two-entry
    registry (commits at ticks 1 and 2) under
    manifest `[(0,101),(1,102)]` passes at
    manifest tick 0. The same registry at tick
    1 — the moment the first entry commits —
    still passes Phase 139 anchored, yet fails
    here: a manifest lodged no earlier than
    the first commitment pre-commits nothing. -/
theorem timestamped_concrete :
    timestampedVerdict 0 [(0, 101), (1, 102)]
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
    ∧ anchoredVerdict [(0, 101), (1, 102)]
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
    ∧ ¬ timestampedVerdict 1 [(0, 101), (1, 102)]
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
             [7, 8]⟩])))))] := by
  refine ⟨⟨anchored_concrete.1, ?_⟩,
    anchored_concrete.1, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl <;> decide
  · intro h
    have hlt := h.2 _ (List.mem_cons_self)
    exact Nat.lt_irrefl _ hlt
