import MultiPartyGate

/-! Phase 143: Roster-bound gate — no party
discarded from a committed roster.

Phase 142 judged every party presented and
required two distinct parties, but the party
list itself was chosen by the presenter:
lodge variant manifests with parties 1, 2
and 3, run the trials, then present only
parties 1 and 2 whose lists match the passing
artefacts and discard party 3 entirely.
Phase 142 still passed, because the discarded
party was never shown to the gate — the same
discard move Phase 138 closed for registry
entries and Phase 139 for artefact hashes,
one level up.

This phase binds the presented parties to a
roster committed before any run.
`rosterBoundVerdict roster parties entries`
requires a Phase 142 multi-party verdict,
the presented party ids exactly `roster` in
order, and `roster` duplicate-free. Proved:
an empty roster fails, any roster mismatch
kills the claim (`roster_mismatch_kills`), a
roster party missing from the presentation
kills it (`missing_party_kills`), a presented
party off the roster kills it
(`extra_party_kills`), a duplicated roster id
kills it (`duplicate_roster_kills`) and
presented ids are duplicate-free, the roster
itself contains two distinct parties,
manifests still agree across parties, every
lodgement still precedes every commit and
run, the Phase 142 bounds carry over, and
roster-bound lists compose under append when
the rosters are disjoint. Concretely
(`roster_bound_concrete`): the Phase 142
registry passes against roster `[1, 2]`,
while roster `[1, 2, 3]` — the shape left by
discarding party 3 — still passes Phase 142
yet fails here, as does roster `[1, 1]`.

Honest scope: the roster is a label list;
that it was really committed beforehand to a
party the experimenter does not control,
that ids are really independent parties
rather than one experimenter under several
names, that no party was lodged with
off-roster, complete lodged lists, real
uncontrolled-clock timestamps,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-142 TCB remain
benchmark TCB; a roster the experimenter can
rewrite binds nothing. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- The quotable claim for a roster-bound
    registry: a Phase 142 multi-party verdict
    whose presented party ids are exactly the
    committed, duplicate-free roster — no
    party discarded, none added. -/
def rosterBoundVerdict
    (roster : List Nat)
    (parties :
      List (Nat × List (Nat × List (Nat × Nat))))
    (entries : List IndexedEntry) : Prop :=
  multiPartyVerdict parties entries
  ∧ parties.map Prod.fst = roster
  ∧ roster.Nodup

/-- An empty roster anchors no parties: the
    presentation would be empty, which
    Phase 142 already rejects. -/
theorem roster_bound_empty_roster_fails
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry} :
    ¬ rosterBoundVerdict [] parties entries := by
  intro h
  have hparties : parties = [] := by
    cases parties with
    | nil => rfl
    | cons p ps =>
        have hmap := h.2.1
        simp at hmap
  rw [hparties] at h
  exact multi_party_empty_fails entries h.1

/-- Every roster-bound registry is itself a
    Phase 142 multi-party verdict. -/
theorem multi_party_of_roster_bound
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : rosterBoundVerdict roster parties entries) :
    multiPartyVerdict parties entries :=
  h.1

/-- Every presented party's id is on the
    roster. -/
theorem roster_bound_member_id_mem_roster
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    (h : rosterBoundVerdict roster parties entries)
    (hp : p ∈ parties) :
    p.1 ∈ roster := by
  rw [← h.2.1]
  exact List.mem_map_of_mem hp

/-- The presentation has exactly as many
    parties as the roster committed to. -/
theorem roster_bound_length_eq
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : rosterBoundVerdict roster parties entries) :
    parties.length = roster.length := by
  rw [← h.2.1, List.length_map]

/-- Headline: any mismatch between the
    presented party ids and the committed
    roster kills the claim. -/
theorem roster_mismatch_kills
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (hne : parties.map Prod.fst ≠ roster) :
    ¬ rosterBoundVerdict roster parties entries :=
  fun h => hne h.2.1

/-- A roster party missing from the
    presentation kills the claim: discarding
    a party is exactly this shape. -/
theorem missing_party_kills
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {id : Nat}
    (hmem : id ∈ roster)
    (hmissing : id ∉ parties.map Prod.fst) :
    ¬ rosterBoundVerdict roster parties entries := by
  intro h
  exact hmissing (h.2.1 ▸ hmem)

/-- A presented party off the roster kills
    the claim: parties cannot be added after
    the roster was committed either. -/
theorem extra_party_kills
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    (hp : p ∈ parties)
    (hoff : p.1 ∉ roster) :
    ¬ rosterBoundVerdict roster parties entries :=
  fun h => hoff (roster_bound_member_id_mem_roster h hp)

/-- A duplicated roster id kills the claim:
    one party listed twice is not two
    parties, at roster level too. -/
theorem duplicate_roster_kills
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (hdup : ¬ roster.Nodup) :
    ¬ rosterBoundVerdict roster parties entries :=
  fun h => hdup h.2.2

/-- Presented party ids are duplicate-free:
    no party can be counted twice. -/
theorem roster_bound_party_ids_nodup
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : rosterBoundVerdict roster parties entries) :
    (parties.map Prod.fst).Nodup := by
  rw [h.2.1]
  exact h.2.2

/-- The roster itself contains two distinct
    parties, inherited from Phase 142. -/
theorem roster_bound_roster_distinct
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : rosterBoundVerdict roster parties entries) :
    ∃ a ∈ roster, ∃ b ∈ roster, a ≠ b := by
  obtain ⟨x, hx, y, hy, hne⟩ := h.1.1
  exact ⟨x.1, roster_bound_member_id_mem_roster h hx,
    y.1, roster_bound_member_id_mem_roster h hy, hne⟩

/-- Manifests still agree across parties. -/
theorem roster_bound_manifests_agree
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p q : Nat × List (Nat × List (Nat × Nat))}
    {a b : Nat × List (Nat × Nat)}
    (h : rosterBoundVerdict roster parties entries)
    (hp : p ∈ parties) (hq : q ∈ parties)
    (ha : a ∈ p.2) (hb : b ∈ q.2) :
    a.2 = b.2 :=
  multi_party_manifests_agree h.1 hp hq ha hb

/-- Every lodgement at every roster party
    precedes every entry's commit. -/
theorem roster_bound_before_commit
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : rosterBoundVerdict roster parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    m.1 < e.2.2.2.1 :=
  multi_party_before_commit h.1 hp hm he

/-- Hence every lodgement also precedes
    every run. -/
theorem roster_bound_before_run
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : rosterBoundVerdict roster parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    m.1 < e.2.2.2.2.1 :=
  multi_party_before_run h.1 hp hm he

/-- Headline bound carries over via any one
    roster party's lodgement. -/
theorem roster_bound_floor_bound
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : rosterBoundVerdict roster parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          ((((entries.map Prod.snd).map
            (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length :=
  multi_party_floor_bound h.1 hp hm he

/-- Total budget carries over via any one
    roster party's lodgement. -/
theorem roster_bound_total_budget
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : rosterBoundVerdict roster parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    registryTotalBudget
        ((((entries.map Prod.snd).map
          (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.budget) :=
  multi_party_total_budget h.1 hp hm he

/-- Roster-bound lists compose: two
    presentations bound to disjoint rosters
    concatenate into one bound to the
    concatenated roster — splitting the
    roster across presenters hides nothing. -/
theorem roster_bound_append
    {ra rb : List Nat}
    {a b :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (ha : rosterBoundVerdict ra a entries)
    (hb : rosterBoundVerdict rb b entries)
    (hdisj : ∀ x ∈ ra, x ∉ rb) :
    rosterBoundVerdict (ra ++ rb) (a ++ b) entries := by
  refine ⟨multi_party_append ha.1 hb.1, ?_, ?_⟩
  · rw [List.map_append, ha.2.1, hb.2.1]
  · rw [List.nodup_append]
    refine ⟨ha.2.2, hb.2.2, ?_⟩
    intro x hx y hy hxy
    exact hdisj x hx (hxy ▸ hy)

/-- Concretely: the Phase 142 registry passes
    against roster `[1, 2]`. Roster
    `[1, 2, 3]` — the shape left by discarding
    party 3 — still passes Phase 142 yet
    fails here, as does roster `[1, 1]`. -/
theorem roster_bound_concrete :
    ∃ entries : List IndexedEntry,
      rosterBoundVerdict [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ multiPartyVerdict
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ ¬ rosterBoundVerdict [1, 2, 3]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ ¬ rosterBoundVerdict [1, 1]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries := by
  obtain ⟨entries, h142, -, -, -⟩ :=
    multi_party_concrete
  refine ⟨entries, ⟨h142, rfl, by decide⟩, h142,
    ?_, ?_⟩
  · exact missing_party_kills (id := 3) (by simp) (by simp)
  · exact roster_mismatch_kills (by decide)
