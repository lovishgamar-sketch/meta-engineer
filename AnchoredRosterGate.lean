import RosterBoundGate

/-! Phase 144: Anchored roster gate — the
roster itself committed before any lodgement.

Phase 143 bound the presented parties to a
committed roster, but the roster was still a
label the presenter supplied at presentation
time: lodge variant manifests with parties 1,
2 and 3, run the trials, discard party 3, and
then simply present roster `[1, 2]` — the
roster written after the fact matches the
survivors exactly and Phase 143 still passes.
A roster that can be rewritten after the runs
binds nothing.

This phase anchors the roster in time.
`anchoredRosterVerdict anchorTick roster
parties entries` requires a Phase 143
roster-bound verdict and `anchorTick` no later
than every lodgement tick at every roster
party: the roster was fixed before (or at the
moment) any manifest was lodged with any party
on it, so it cannot have been trimmed to the
survivors afterwards. Proved: an empty roster
fails, a late anchor kills the claim
(`late_anchor_kills`), the anchor precedes
every commit and every run, manifests still
agree across parties, presented ids are still
duplicate-free, the Phase 143 bounds carry
over, anchored lists compose under append at a
shared anchor tick with disjoint rosters, and
moving the anchor earlier preserves the claim
(`anchored_roster_mono`). Concretely
(`anchored_roster_concrete`): the Phase 143
registry passes anchored at tick 0 against
roster `[1, 2]`, while anchor tick 1 — one
tick after the lodgements, the shape left by
writing the roster after seeing who survived —
still passes Phase 143 yet fails here.

Honest scope: the anchor tick and roster are
labels; that the roster really was committed
at that tick to a party the experimenter does
not control, that the tick comes from a real
uncontrolled clock, that ids are really
independent parties, that no party was lodged
with off-roster, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-143 TCB remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- The quotable claim for an anchored-roster
    registry: a Phase 143 roster-bound verdict
    whose roster was anchored no later than
    every lodgement at every roster party —
    the roster predates the lodgements, so it
    cannot be trimmed to the survivors. -/
def anchoredRosterVerdict
    (anchorTick : Nat)
    (roster : List Nat)
    (parties :
      List (Nat × List (Nat × List (Nat × Nat))))
    (entries : List IndexedEntry) : Prop :=
  rosterBoundVerdict roster parties entries
  ∧ ∀ p ∈ parties, ∀ m ∈ p.2, anchorTick ≤ m.1

/-- An empty roster anchors no parties, at any
    anchor tick. -/
theorem anchored_roster_empty_roster_fails
    {anchorTick : Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry} :
    ¬ anchoredRosterVerdict anchorTick []
        parties entries :=
  fun h => roster_bound_empty_roster_fails h.1

/-- Every anchored-roster registry is itself a
    Phase 143 roster-bound verdict. -/
theorem roster_bound_of_anchored_roster
    {anchorTick : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : anchoredRosterVerdict anchorTick roster
      parties entries) :
    rosterBoundVerdict roster parties entries :=
  h.1

/-- The anchor is no later than any lodgement
    at any roster party. -/
theorem anchored_roster_anchor_le_lodgement
    {anchorTick : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    (h : anchoredRosterVerdict anchorTick roster
      parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2) :
    anchorTick ≤ m.1 :=
  h.2 p hp m hm

/-- Headline: an anchor later than even one
    lodgement kills the claim — that roster
    was written after lodging began, so it
    could have been trimmed to the survivors. -/
theorem late_anchor_kills
    {anchorTick : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (hlate : m.1 < anchorTick) :
    ¬ anchoredRosterVerdict anchorTick roster
        parties entries :=
  fun h =>
    Nat.not_lt_of_ge (h.2 p hp m hm) hlate

/-- The anchor precedes every entry's commit:
    anchor ≤ lodgement < commit. -/
theorem anchored_roster_anchor_before_commit
    {anchorTick : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : anchoredRosterVerdict anchorTick roster
      parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    anchorTick < e.2.2.2.1 :=
  Nat.lt_of_le_of_lt (h.2 p hp m hm)
    (roster_bound_before_commit h.1 hp hm he)

/-- Hence the anchor also precedes every run. -/
theorem anchored_roster_anchor_before_run
    {anchorTick : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : anchoredRosterVerdict anchorTick roster
      parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    anchorTick < e.2.2.2.2.1 :=
  Nat.lt_of_le_of_lt (h.2 p hp m hm)
    (roster_bound_before_run h.1 hp hm he)

/-- Manifests still agree across parties. -/
theorem anchored_roster_manifests_agree
    {anchorTick : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p q : Nat × List (Nat × List (Nat × Nat))}
    {a b : Nat × List (Nat × Nat)}
    (h : anchoredRosterVerdict anchorTick roster
      parties entries)
    (hp : p ∈ parties) (hq : q ∈ parties)
    (ha : a ∈ p.2) (hb : b ∈ q.2) :
    a.2 = b.2 :=
  roster_bound_manifests_agree h.1 hp hq ha hb

/-- Presented party ids are still
    duplicate-free. -/
theorem anchored_roster_party_ids_nodup
    {anchorTick : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : anchoredRosterVerdict anchorTick roster
      parties entries) :
    (parties.map Prod.fst).Nodup :=
  roster_bound_party_ids_nodup h.1

/-- Headline bound carries over via any one
    roster party's lodgement. -/
theorem anchored_roster_floor_bound
    {anchorTick : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : anchoredRosterVerdict anchorTick roster
      parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          ((((entries.map Prod.snd).map
            (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length :=
  roster_bound_floor_bound h.1 hp hm he

/-- Total budget carries over via any one
    roster party's lodgement. -/
theorem anchored_roster_total_budget
    {anchorTick : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : anchoredRosterVerdict anchorTick roster
      parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    registryTotalBudget
        ((((entries.map Prod.snd).map
          (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.budget) :=
  roster_bound_total_budget h.1 hp hm he

/-- Anchored lists compose: two presentations
    anchored at the same tick to disjoint
    rosters concatenate into one anchored at
    that tick to the concatenated roster. -/
theorem anchored_roster_append
    {anchorTick : Nat}
    {ra rb : List Nat}
    {a b :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (ha : anchoredRosterVerdict anchorTick ra a
      entries)
    (hb : anchoredRosterVerdict anchorTick rb b
      entries)
    (hdisj : ∀ x ∈ ra, x ∉ rb) :
    anchoredRosterVerdict anchorTick (ra ++ rb)
        (a ++ b) entries := by
  refine ⟨roster_bound_append ha.1 hb.1 hdisj,
    ?_⟩
  intro p hp m hm
  rcases List.mem_append.mp hp with hp | hp
  · exact ha.2 p hp m hm
  · exact hb.2 p hp m hm

/-- Moving the anchor earlier preserves the
    claim: an earlier commitment is only
    stronger. -/
theorem anchored_roster_mono
    {t t' : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : anchoredRosterVerdict t roster parties
      entries)
    (hle : t' ≤ t) :
    anchoredRosterVerdict t' roster parties
        entries :=
  ⟨h.1, fun p hp m hm =>
    Nat.le_trans hle (h.2 p hp m hm)⟩

/-- Concretely: the Phase 143 registry passes
    anchored at tick 0 against roster `[1, 2]`.
    Anchor tick 1 — after the tick-0
    lodgements, the shape left by writing the
    roster once the survivors are known — still
    passes Phase 143 yet fails here. -/
theorem anchored_roster_concrete :
    ∃ entries : List IndexedEntry,
      anchoredRosterVerdict 0 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ rosterBoundVerdict [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ ¬ anchoredRosterVerdict 1 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries := by
  obtain ⟨entries, h143, -, -, -⟩ :=
    roster_bound_concrete
  refine ⟨entries, ⟨h143, ?_⟩, h143, ?_⟩
  · intro p hp m hm
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;>
      simp at hm <;> omega
  · exact late_anchor_kills
      (p := (1, [(0, [(0, 101), (1, 102)])]))
      (m := (0, [(0, 101), (1, 102)]))
      (by simp) (by simp) (by decide)
