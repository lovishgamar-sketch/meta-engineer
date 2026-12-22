import TimestampedManifestGate

/-! Phase 141: Lodged-manifests gate — no
discarded manifest.

Phase 140 required the presented manifest to
be timestamped before every commit, but it
judged only the one manifest presented. An
experimenter could lodge many manifests early,
run the trials, and afterwards present the
single manifest that happened to match the
passing artefacts, discarding the rest: Phase
140 still passed, because the discarded
manifests were never shown to the gate.

This phase judges the whole lodged list.
`lodgedVerdict lodged entries` is a non-empty
list of `(tick, manifest)` lodgements, every
one of which is a Phase 140 timestamped
verdict for the same entries. Proved: an empty
lodged list fails (`lodged_empty_fails`), any
single lodgement that fails Phase 140 kills
the claim (`discarded_manifest_kills`) — a
discarded manifest cannot be hidden by
presenting a good one beside it — all lodged
manifests are forced identical
(`lodged_manifests_agree`), every lodgement
precedes every commit and run
(`lodged_before_commit`, `lodged_before_run`),
the Phase 140 bounds carry over, lodged lists
compose by append and restrict to sublists,
and a singleton is exactly Phase 140.
Concretely (`lodged_concrete`): the Phase 140
registry passes with its manifest lodged
twice at tick 0, while adding one further
lodgement at tick 1 — invisible to Phase 140
when only the tick-0 manifest is presented —
kills the claim here.

Honest scope: the lodged list is a label list;
that it really is the complete list of
manifests lodged with an independent party,
that no manifest was lodged off-list or with a
second party and discarded, that ticks are
real timestamps from an uncontrolled clock,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-140 TCB remain
benchmark TCB. A wholly off-list manifest is
still invisible. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- The quotable claim for a lodged-manifest
    registry: at least one manifest was
    lodged, and every lodged manifest is a
    Phase 140 timestamped verdict for these
    entries — none discarded. -/
def lodgedVerdict
    (lodged : List (Nat × List (Nat × Nat)))
    (entries : List IndexedEntry) : Prop :=
  lodged ≠ []
  ∧ ∀ m ∈ lodged, timestampedVerdict m.1 m.2 entries

/-- No lodgement, no claim: an empty lodged
    list anchors nothing. -/
theorem lodged_empty_fails
    (entries : List IndexedEntry) :
    ¬ lodgedVerdict [] entries :=
  fun h => h.1 rfl

/-- Every lodgement of a passing registry is
    itself a Phase 140 timestamped verdict. -/
theorem timestamped_of_lodged
    {lodged : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry}
    {m : Nat × List (Nat × Nat)}
    (h : lodgedVerdict lodged entries)
    (hm : m ∈ lodged) :
    timestampedVerdict m.1 m.2 entries :=
  h.2 m hm

/-- A singleton lodged list is exactly
    Phase 140: the strengthening is purely
    about the other lodgements. -/
theorem lodged_singleton_iff
    {tick : Nat} {manifest : List (Nat × Nat)}
    {entries : List IndexedEntry} :
    lodgedVerdict [(tick, manifest)] entries
      ↔ timestampedVerdict tick manifest entries := by
  constructor
  · intro h
    exact h.2 _ (List.mem_cons_self)
  · intro h
    refine ⟨by simp, ?_⟩
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hm
    rw [hm]
    exact h

/-- Headline: one failing lodgement kills the
    whole claim. A discarded manifest cannot
    be hidden by presenting a good one: if it
    is on the lodged list and fails Phase 140,
    the registry fails. -/
theorem discarded_manifest_kills
    {lodged : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry}
    {m : Nat × List (Nat × Nat)}
    (hm : m ∈ lodged)
    (hbad : ¬ timestampedVerdict m.1 m.2 entries) :
    ¬ lodgedVerdict lodged entries :=
  fun h => hbad (h.2 m hm)

/-- All lodged manifests are forced identical:
    each equals the registry's own manifest,
    so lodging variants and picking the
    matching one afterwards is impossible —
    there is only one manifest on the list,
    repeated. -/
theorem lodged_manifests_agree
    {lodged : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry}
    {a b : Nat × List (Nat × Nat)}
    (h : lodgedVerdict lodged entries)
    (ha : a ∈ lodged) (hb : b ∈ lodged) :
    a.2 = b.2 := by
  have h1 := (h.2 a ha).1.2
  have h2 := (h.2 b hb).1.2
  rw [← h1, ← h2]

/-- Every lodgement precedes every entry's
    commit: no lodged manifest was written
    with knowledge of a registration. -/
theorem lodged_before_commit
    {lodged : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lodgedVerdict lodged entries)
    (hm : m ∈ lodged) (he : e ∈ entries) :
    m.1 < e.2.2.2.1 :=
  manifest_before_commit (h.2 m hm) he

/-- Hence every lodgement also precedes every
    run: no result existed when any manifest
    on the list was lodged. -/
theorem lodged_before_run
    {lodged : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lodgedVerdict lodged entries)
    (hm : m ∈ lodged) (he : e ∈ entries) :
    m.1 < e.2.2.2.2.1 :=
  manifest_before_run (h.2 m hm) he

/-- A lodgement at or after any commit kills
    the claim, however good the presented
    manifest is. -/
theorem late_lodgement_kills
    {lodged : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (hm : m ∈ lodged) (he : e ∈ entries)
    (hlate : e.2.2.2.1 ≤ m.1) :
    ¬ lodgedVerdict lodged entries :=
  discarded_manifest_kills hm
    (late_manifest_kills he hlate)

/-- Headline bound carries over via any one
    lodgement: N replications still need fresh
    held-out tasks scaling with N. -/
theorem lodged_floor_bound
    {lodged : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lodgedVerdict lodged entries)
    (hm : m ∈ lodged) (he : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          ((((entries.map Prod.snd).map
            (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length :=
  timestamped_floor_bound (h.2 m hm) he

/-- Total budget carries over via any one
    lodgement. -/
theorem lodged_total_budget
    {lodged : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lodgedVerdict lodged entries)
    (hm : m ∈ lodged) (he : e ∈ entries) :
    registryTotalBudget
        ((((entries.map Prod.snd).map
          (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.budget) :=
  timestamped_total_budget (h.2 m hm) he

/-- Lodged lists compose: if two lodged lists
    each pass for the same entries, their
    concatenation passes — splitting the list
    across presenters hides nothing. -/
theorem lodged_append
    {a b : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry}
    (ha : lodgedVerdict a entries)
    (hb : lodgedVerdict b entries) :
    lodgedVerdict (a ++ b) entries := by
  refine ⟨?_, ?_⟩
  · intro hempty
    cases a with
    | nil => exact ha.1 rfl
    | cons x xs => simp at hempty
  · intro m hm
    rcases List.mem_append.mp hm with hma | hmb
    · exact ha.2 m hma
    · exact hb.2 m hmb

/-- Restriction: any non-empty sublist of a
    passing lodged list still passes — but by
    `discarded_manifest_kills` the converse
    fails, which is the point: presenting a
    sublist is exactly the discard move, and
    it is only sound when the full list
    passes. -/
theorem lodged_restrict
    {lodged sub : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry}
    (h : lodgedVerdict lodged entries)
    (hne : sub ≠ [])
    (hsub : ∀ m ∈ sub, m ∈ lodged) :
    lodgedVerdict sub entries :=
  ⟨hne, fun m hm => h.2 m (hsub m hm)⟩

/-- Concretely: the Phase 140 registry passes
    with its manifest lodged twice at tick 0.
    Adding one further lodgement at tick 1
    kills the claim here, even though
    presenting only the tick-0 manifest still
    passes Phase 140 — the discarded lodgement
    is exactly what Phase 140 could not see. -/
theorem lodged_concrete :
    ∃ entries : List IndexedEntry,
      lodgedVerdict
          [(0, [(0, 101), (1, 102)]),
           (0, [(0, 101), (1, 102)])] entries
      ∧ timestampedVerdict 0 [(0, 101), (1, 102)]
          entries
      ∧ ¬ lodgedVerdict
          [(0, [(0, 101), (1, 102)]),
           (1, [(0, 101), (1, 102)])] entries := by
  refine ⟨_, ?_, timestamped_concrete.1, ?_⟩
  · refine ⟨by simp, ?_⟩
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hm
    rcases hm with rfl | rfl <;>
      exact timestamped_concrete.1
  · intro h
    have hbad := h.2 (1, [(0, 101), (1, 102)])
      (by simp)
    exact timestamped_concrete.2.2 hbad
