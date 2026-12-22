import HashBoundGate

/-! Phase 138: Complete-registry gate — no
silent gaps, no silent truncation.

Phase 137 bound each run to its committed
artefact, but registry completeness stayed in
the TCB, and that hole is load-bearing: every
earlier gate quantifies only over the entries
presented. Run five replications, quietly drop
the two that failed, present three clean ones —
labels, ticks, and hashes all still pass,
because nothing ever asked whether the
presented registry is the whole registry.

This phase numbers the entries. Each entry
carries a sequence index, and
`completeVerdict total entries` is a Phase 137
hash-bound pass plus indices exactly
`0, 1, …, length-1` in order (no gap where a
dropped entry used to be, no duplicate, no
reordering) plus `length = total`, where
`total` is the count committed before any run.
Proved: an index at or past the presented
length kills the claim
(`out_of_range_index_kills`), a missing index
below the length kills it
(`missing_index_kills`), presenting fewer (or
more) entries than the committed total kills
it (`truncation_kills`), the Phase 137 bounds
carry over (`complete_floor_bound`,
`complete_total_budget`), and two complete
registries compose when the second is shifted
by the first's committed total
(`complete_append_shifted`). Concretely
(`complete_concrete`): the Phase 137 registry
numbered 0,1 with committed total 2 passes;
renumbering the second entry to 2 — the shape
left by dropping entry 1 — still passes Phase
137 yet fails here, and presenting only the
first entry against total 2 fails too.

Honest scope: indices and the total are
labels; that the total was really committed
before the runs to someone the experimenter
does not control, that indices were assigned
by that same party at commit time rather than
renumbered afterwards, a real uncontrolled
clock, collision-resistant hashes, a real
frontier baseline, and all Phase 130-137 TCB
remain benchmark TCB. A wholly discarded
registry is still invisible here — this gate
makes a presented registry internally complete
against its committed total, nothing more. The
v1 proposer is still synthetic, not a frontier
LLM, and no lower-cost or superiority claim
is made.
-/

/-- A hash-bound entry with its sequence
    index in the committed registry. -/
abbrev IndexedEntry := Nat × HashBoundEntry

/-- The quotable claim for a complete
    registry: a Phase 137 hash-bound registry
    whose indices are exactly `0 … length-1`
    in order, presented in full against the
    total committed before any run. -/
def completeVerdict (total : Nat)
    (entries : List IndexedEntry) : Prop :=
  hashBoundVerdict (entries.map Prod.snd)
  ∧ entries.map Prod.fst
      = List.range entries.length
  ∧ entries.length = total

/-- An empty registry replicates nothing,
    whatever total was committed. -/
theorem complete_empty_fails (total : Nat) :
    ¬ completeVerdict total [] :=
  fun h => hash_bound_empty_fails h.1

/-- A complete registry is in particular a
    Phase 137 hash-bound registry: the new
    clauses only strengthen. -/
theorem hash_bound_of_complete
    {total : Nat} {entries : List IndexedEntry}
    (h : completeVerdict total entries) :
    hashBoundVerdict (entries.map Prod.snd) :=
  h.1

/-- Every entry of a complete registry is
    itself a Phase 131 pass. -/
theorem complete_member
    {total : Nat} {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : completeVerdict total entries)
    (hm : e ∈ entries) :
    preregisteredVerdict e.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2 :=
  hash_bound_member h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)

/-- The presented length is the committed
    total: nothing was held back. -/
theorem complete_length_eq_total
    {total : Nat} {entries : List IndexedEntry}
    (h : completeVerdict total entries) :
    entries.length = total :=
  h.2.2

/-- An index at or past the presented length
    kills the claim: in a registry numbered
    from 0 with no gaps, that slot cannot
    exist — its presence means some lower slot
    was dropped. -/
theorem out_of_range_index_kills
    {total : Nat} {entries : List IndexedEntry}
    {e : IndexedEntry}
    (hm : e ∈ entries)
    (hge : entries.length ≤ e.1) :
    ¬ completeVerdict total entries := by
  intro h
  have hmem : e.1 ∈ entries.map Prod.fst :=
    List.mem_map.mpr ⟨e, hm, rfl⟩
  rw [h.2.1] at hmem
  exact Nat.not_lt.mpr hge
    (List.mem_range.mp hmem)

/-- A missing index below the presented length
    kills the claim: that slot was committed
    and is not being presented. -/
theorem missing_index_kills
    {total : Nat} {entries : List IndexedEntry}
    {k : Nat}
    (hk : k < entries.length)
    (hmiss : k ∉ entries.map Prod.fst) :
    ¬ completeVerdict total entries := by
  intro h
  apply hmiss
  rw [h.2.1]
  exact List.mem_range.mpr hk

/-- Presenting a different number of entries
    than the committed total kills the claim:
    truncation (or padding) against the
    pre-committed count is exactly the excluded
    shape. -/
theorem truncation_kills
    {total : Nat} {entries : List IndexedEntry}
    (hne : entries.length ≠ total) :
    ¬ completeVerdict total entries :=
  fun h => hne h.2.2

/-- Headline bound carries over: N complete
    replications of one named comparison still
    need fresh held-out tasks scaling with N. -/
theorem complete_floor_bound
    {total : Nat} {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : completeVerdict total entries)
    (hm : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          ((((entries.map Prod.snd).map
            (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length := by
  have hb := hash_bound_floor_bound h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)
  rwa [List.length_map] at hb

/-- Total budget carries over: exactly
    `entries.length` times the one protocol's
    `trialCount * budget`, now for a registry
    presented complete against its committed
    total. -/
theorem complete_total_budget
    {total : Nat} {entries : List IndexedEntry}
    {e : IndexedEntry}
    (h : completeVerdict total entries)
    (hm : e ∈ entries) :
    registryTotalBudget
        ((((entries.map Prod.snd).map
          (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.budget) := by
  have hb := hash_bound_total_budget h.1
    (List.mem_map.mpr ⟨e, hm, rfl⟩)
  rwa [List.length_map] at hb

/-- Two complete registries compose when the
    second registry's indices are shifted by
    the first's committed total: the combined
    registry is complete against the sum of
    the totals, given the Phase 137 seam
    conditions on the underlying entries. -/
theorem complete_append_shifted
    {n m : Nat}
    {a b : List IndexedEntry}
    (ha : completeVerdict n a)
    (hb : completeVerdict m b)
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
    completeVerdict (n + m)
      (a ++ b.map (fun e => (e.1 + n, e.2))) := by
  have hshift_snd :
      (b.map (fun e => (e.1 + n, e.2))).map
          Prod.snd
        = b.map Prod.snd := by
    rw [List.map_map]
    rfl
  have hshift_fst :
      (b.map (fun e => (e.1 + n, e.2))).map
          Prod.fst
        = (List.range m).map (fun x => n + x) := by
    rw [List.map_map]
    show b.map (fun e => e.1 + n) = _
    have hcomp : b.map (fun e => e.1 + n)
        = (b.map Prod.fst).map
          (fun x => x + n) := by
      rw [List.map_map]
      rfl
    rw [hcomp, hb.2.1, hb.2.2]
    apply List.map_congr_left
    intro x _
    exact Nat.add_comm x n
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, hshift_snd]
    exact hash_bound_append ha.1 hb.1
      hheld htune1 htune2 hproto hident
      hcross1 hcross2
  · rw [List.map_append, hshift_fst,
      List.length_append, List.length_map,
      ha.2.2, hb.2.2, List.range_add,
      ha.2.1, ha.2.2]
  · rw [List.length_append, List.length_map,
      ha.2.2, hb.2.2]

/-- A passing complete registry restricts to
    a non-empty prefix's hash-bound pass with
    gap-free indices: splitting cannot
    manufacture completeness the whole did not
    have. -/
theorem complete_prefix
    {total : Nat}
    {a b : List IndexedEntry}
    (h : completeVerdict total (a ++ b))
    (hne : a ≠ []) :
    hashBoundVerdict (a.map Prod.snd)
    ∧ a.map Prod.fst = List.range a.length := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    rw [List.map_append] at h1
    exact hash_bound_of_append_left h1
      (fun hm => by
        apply hne
        cases a with
        | nil => rfl
        | cons x xs => simp at hm)
  · have hidx := h.2.1
    rw [List.map_append, List.length_append,
      List.range_add] at hidx
    have hlen : (a.map Prod.fst).length
        = a.length := List.length_map ..
    rcases List.append_eq_append_iff.mp hidx
      with ⟨w, h1, -⟩ | ⟨k, h1, -⟩
    · have hw : w = [] := by
        have h2 := congrArg List.length h1
        rw [List.length_range, List.length_append,
          hlen] at h2
        exact List.length_eq_zero_iff.mp
          (by omega)
      rw [hw, List.append_nil] at h1
      exact h1.symm
    · have hk : k = [] := by
        have h2 := congrArg List.length h1
        rw [hlen, List.length_append,
          List.length_range] at h2
        exact List.length_eq_zero_iff.mp
          (by omega)
      rw [hk, List.append_nil] at h1
      exact h1

/-- Concretely: the Phase 137 two-entry
    registry numbered 0,1 against committed
    total 2 is complete. Renumbering only the
    second entry to 2 — the shape left when
    entry 1 was dropped — leaves the
    underlying hash-bound registry untouched,
    so Phase 137 still passes, yet the claim
    fails here. Presenting only the first
    entry against total 2 fails too:
    truncation against the committed count. -/
theorem complete_concrete :
    completeVerdict 2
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
    ∧ hashBoundVerdict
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
    ∧ ¬ completeVerdict 2
        [(0, (101, 101, (1, 10, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩,
             [3, 4]⟩]))))),
         (2, (102, 102, (2, 11, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [5, 6, 7, 8], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [5, 6]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩,
             [7, 8]⟩])))))]
    ∧ ¬ completeVerdict 2
        [(0, (101, 101, (1, 10, (⟨7, 11, 13, 17⟩,
          (⟨2, [9], [1, 2, 3, 4], 2, 10⟩,
           [⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩, [1, 2]⟩,
            ⟨⟨2, 2, 0, 4, 10, 10, 15⟩,
             ⟨2, 2, 0, 6, 10, 10, 14⟩,
             [3, 4]⟩])))))] := by
  refine ⟨⟨hash_bound_concrete.1, rfl, rfl⟩,
    hash_bound_concrete.1, ?_, ?_⟩
  · exact out_of_range_index_kills
      (List.Mem.tail _ (List.Mem.head _))
      (by decide)
  · exact truncation_kills (by decide)
