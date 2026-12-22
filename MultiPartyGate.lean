import LodgedManifestsGate

/-! Phase 142: Multi-party gate — no second
party to hide a discarded manifest with.

Phase 141 judged the whole lodged list, but
only one party's list. An experimenter could
lodge variant manifests with several parties,
run the trials, and afterwards present the
single party whose lodged list matched the
passing artefacts, discarding the other
parties entirely: Phase 141 still passed,
because the discarded parties were never shown
to the gate.

This phase judges every party presented, and
requires at least two distinct parties.
`multiPartyVerdict parties entries` is a list
of `(partyId, lodged)` pairs containing two
entries with distinct party ids, every one of
which is a Phase 141 lodged verdict for the
same entries. Proved: an empty party list and
a single party (or the same party listed
twice) fail (`multi_party_empty_fails`,
`multi_party_singleton_fails`,
`multi_party_same_party_fails`), any one
party failing Phase 141 kills the claim
(`failing_party_kills`) — a discarded party
cannot be hidden by presenting a good one
beside it — manifests agree across parties
(`multi_party_manifests_agree`), every
lodgement at every party precedes every commit
and run, the Phase 141 bounds carry over, and
party lists compose by append and restrict to
sublists that keep two distinct parties.
Concretely (`multi_party_concrete`): the
Phase 141 registry passes lodged at tick 0
with two distinct parties, while a second
party holding a tick-1 lodgement kills the
claim here even though the first party alone
still passes Phase 141, and listing the same
party twice does not count as two parties.

Honest scope: party ids and lodged lists are
labels; that the ids are really independent
parties rather than one experimenter under two
names, that the party list is complete and no
further party holds a discarded manifest
off-list, that each lodged list is complete,
real uncontrolled-clock timestamps,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-141 TCB remain
benchmark TCB. A wholly off-list party is
still invisible. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- The quotable claim for a multi-party
    registry: at least two distinct parties
    hold lodgements, and every party's lodged
    list is a Phase 141 verdict for these
    entries — no party discarded. -/
def multiPartyVerdict
    (parties :
      List (Nat × List (Nat × List (Nat × Nat))))
    (entries : List IndexedEntry) : Prop :=
  (∃ a ∈ parties, ∃ b ∈ parties, a.1 ≠ b.1)
  ∧ ∀ p ∈ parties, lodgedVerdict p.2 entries

/-- No parties, no claim. -/
theorem multi_party_empty_fails
    (entries : List IndexedEntry) :
    ¬ multiPartyVerdict [] entries := by
  intro h
  obtain ⟨a, ha, -⟩ := h.1
  simp at ha

/-- One party is not two parties: a singleton
    party list fails however good its lodged
    list is. -/
theorem multi_party_singleton_fails
    {party : Nat × List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry} :
    ¬ multiPartyVerdict [party] entries := by
  intro h
  obtain ⟨a, ha, b, hb, hne⟩ := h.1
  simp only [List.mem_cons, List.not_mem_nil,
    or_false] at ha hb
  rw [ha, hb] at hne
  exact hne rfl

/-- Listing the same party twice is still one
    party: duplicate ids do not manufacture
    independence. -/
theorem multi_party_same_party_fails
    {id : Nat}
    {lodged : List (Nat × List (Nat × Nat))}
    {entries : List IndexedEntry} :
    ¬ multiPartyVerdict
        [(id, lodged), (id, lodged)] entries := by
  intro h
  obtain ⟨a, ha, b, hb, hne⟩ := h.1
  simp only [List.mem_cons, List.not_mem_nil,
    or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    exact hne rfl

/-- Every party of a passing registry is
    itself a Phase 141 lodged verdict. -/
theorem lodged_of_multi_party
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    (h : multiPartyVerdict parties entries)
    (hp : p ∈ parties) :
    lodgedVerdict p.2 entries :=
  h.2 p hp

/-- Headline: one failing party kills the
    whole claim. A discarded party cannot be
    hidden by presenting a good one: if it is
    on the party list and fails Phase 141,
    the registry fails. -/
theorem failing_party_kills
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    (hp : p ∈ parties)
    (hbad : ¬ lodgedVerdict p.2 entries) :
    ¬ multiPartyVerdict parties entries :=
  fun h => hbad (h.2 p hp)

/-- Manifests agree across parties: any
    lodgement held by any party names the same
    manifest, so lodging variants with
    different parties and presenting the
    matching party afterwards is impossible. -/
theorem multi_party_manifests_agree
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p q : Nat × List (Nat × List (Nat × Nat))}
    {a b : Nat × List (Nat × Nat)}
    (h : multiPartyVerdict parties entries)
    (hp : p ∈ parties) (hq : q ∈ parties)
    (ha : a ∈ p.2) (hb : b ∈ q.2) :
    a.2 = b.2 := by
  have h1 :=
    (timestamped_of_lodged (h.2 p hp) ha).1.2
  have h2 :=
    (timestamped_of_lodged (h.2 q hq) hb).1.2
  rw [← h1, ← h2]

/-- Every lodgement at every party precedes
    every entry's commit. -/
theorem multi_party_before_commit
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : multiPartyVerdict parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    m.1 < e.2.2.2.1 :=
  lodged_before_commit (h.2 p hp) hm he

/-- Hence every lodgement at every party also
    precedes every run. -/
theorem multi_party_before_run
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : multiPartyVerdict parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    m.1 < e.2.2.2.2.1 :=
  lodged_before_run (h.2 p hp) hm he

/-- A late lodgement at any party kills the
    claim, however good the presented party
    is. -/
theorem late_party_lodgement_kills
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries)
    (hlate : e.2.2.2.1 ≤ m.1) :
    ¬ multiPartyVerdict parties entries :=
  failing_party_kills hp
    (late_lodgement_kills hm he hlate)

/-- Headline bound carries over via any one
    party's lodgement. -/
theorem multi_party_floor_bound
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : multiPartyVerdict parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          ((((entries.map Prod.snd).map
            (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length :=
  lodged_floor_bound (h.2 p hp) hm he

/-- Total budget carries over via any one
    party's lodgement. -/
theorem multi_party_total_budget
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : multiPartyVerdict parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    registryTotalBudget
        ((((entries.map Prod.snd).map
          (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.budget) :=
  lodged_total_budget (h.2 p hp) hm he

/-- Party lists compose: if two party lists
    each pass for the same entries, their
    concatenation passes — splitting parties
    across presenters hides nothing. -/
theorem multi_party_append
    {a b :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (ha : multiPartyVerdict a entries)
    (hb : multiPartyVerdict b entries) :
    multiPartyVerdict (a ++ b) entries := by
  obtain ⟨x, hx, y, hy, hne⟩ := ha.1
  refine ⟨⟨x, List.mem_append_left b hx, y,
    List.mem_append_left b hy, hne⟩, ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with hpa | hpb
  · exact ha.2 p hpa
  · exact hb.2 p hpb

/-- Restriction: any sublist of a passing
    party list that still contains two
    distinct parties still passes — but by
    `failing_party_kills` the converse fails,
    which is the point: presenting a sublist
    is exactly the discard move, and it is
    only sound when the full list passes. -/
theorem multi_party_restrict
    {parties sub :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : multiPartyVerdict parties entries)
    (hdistinct :
      ∃ a ∈ sub, ∃ b ∈ sub, a.1 ≠ b.1)
    (hsub : ∀ p ∈ sub, p ∈ parties) :
    multiPartyVerdict sub entries :=
  ⟨hdistinct, fun p hp => h.2 p (hsub p hp)⟩

/-- Concretely: the Phase 141 registry passes
    lodged at tick 0 with two distinct parties.
    A second party holding a tick-1 lodgement
    kills the claim here, even though the
    first party alone still passes Phase 141;
    and the same party listed twice does not
    count as two parties. -/
theorem multi_party_concrete :
    ∃ entries : List IndexedEntry,
      multiPartyVerdict
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ lodgedVerdict [(0, [(0, 101), (1, 102)])]
          entries
      ∧ ¬ multiPartyVerdict
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(1, [(0, 101), (1, 102)])])] entries
      ∧ ¬ multiPartyVerdict
          [(1, [(0, [(0, 101), (1, 102)])]),
           (1, [(0, [(0, 101), (1, 102)])])] entries := by
  obtain ⟨entries, h141, -, hbad⟩ := lodged_concrete
  have hgood :
      lodgedVerdict [(0, [(0, 101), (1, 102)])]
        entries := by
    apply lodged_restrict h141
    · simp
    · intro m hm
      simp only [List.mem_cons, List.not_mem_nil,
        or_false] at hm
      rw [hm]
      simp
  refine ⟨entries, ?_, hgood, ?_,
    multi_party_same_party_fails⟩
  · refine ⟨⟨(1, [(0, [(0, 101), (1, 102)])]),
      by simp, (2, [(0, [(0, 101), (1, 102)])]),
      by simp, by simp⟩, ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hgood
  · intro h
    have hbad2 := h.2 (2, [(1, [(0, 101), (1, 102)])])
      (by simp)
    exact hbad (lodged_append hgood hbad2)
