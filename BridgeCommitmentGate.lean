import ConnectedCommitmentGate

/-! Phase 154: Bridge-commitment gate — the
connected components are exactly the fibres of
(roster, base, hash), and one intermediary
always suffices.

Phase 153 proved linked presentations agree on
roster, committed base and committed hash, so
each component lies inside one fibre of that
triple. This phase proves the converse, which
is not obvious: two presentations with the
same triple but disjoint records, different
anchors, parties and entries are still linked.
The bridge is explicit (`bridgePresentation`):
take the presentation with the later anchor as
host — its parties, entries and anchor — and
give it the union of both lodged records. Every
lodgement in the union was lodged by the host's
anchor (the guest's lodgements by the guest's
earlier anchor), names a party on the shared
roster, and carries the shared base and hash,
so the union is a valid quorum record for the
host. The bridge overlaps both ends, so any
two presentations with the same triple are
joined by a relay of at most two links
(`two_link_relay`), and linking is exactly
triple equality (`linked_iff_eq`): components
are neither smaller nor larger than fibres.

The boundary is exact in every coordinate:
differing in roster, base or hash each alone
makes linking impossible by any relay
(`ne_roster_not_linked` from Phase 153,
`ne_base_not_linked`, `ne_hash_not_linked`
here), while agreeing in all three always
links. Concretely (`bridge_concrete`), the
Phase 148 registry presented with only party
1's lodgement and only party 2's — disjoint
records, no direct pin — admits a single
bridge presentation overlapping both.

Honest scope: the bridge is a constructed
presentation, not evidence that any real party
ever presented the union record; that every
lodgement really was lodged at that tick with
a party the experimenter does not control,
that no further commitment was lodged
off-record, that relay intermediaries are
really independent parties rather than one
party presenting repeatedly, a real
uncontrolled clock, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-153 TCB
remain benchmark TCB. `wideHash` is still a
toy polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or
superiority claim is made.
-/

/-- The bridge presentation: the host (later
    anchor) presenting the union of both lodged
    records. Valid exactly when host and guest
    agree on roster, base and hash and the
    guest's anchor is no later than the host's,
    so every guest lodgement was lodged by the
    host's anchor tick. -/
def bridgePresentation
    (host guest : QuorumPresentation)
    (hanchor : guest.anchorTick ≤ host.anchorTick)
    (hroster : host.roster = guest.roster)
    (hbase :
      host.committedBase = guest.committedBase)
    (hhash :
      host.committedHash = guest.committedHash) :
    QuorumPresentation where
  anchorTick := host.anchorTick
  committedBase := host.committedBase
  committedHash := host.committedHash
  roster := host.roster
  parties := host.parties
  entries := host.entries
  record := host.record ++ guest.record
  verdict := by
    refine ⟨host.verdict.1, ?_, ?_, ?_⟩
    · intro hnil
      simp at hnil
      exact host.verdict.2.1 hnil.1
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact host.verdict.2.2.1 c hc
      · rw [hroster]
        exact guest.verdict.2.2.1 c hc
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact host.verdict.2.2.2 c hc
      · obtain ⟨htick, hb, hh⟩ :=
          guest.verdict.2.2.2 c hc
        exact
          ⟨Nat.le_trans htick hanchor,
           hb.trans hbase.symm,
           hh.trans hhash.symm⟩

/-- The bridge carries the union record and the
    host's roster and parameters. -/
theorem bridge_record
    (host guest : QuorumPresentation)
    (hanchor : guest.anchorTick ≤ host.anchorTick)
    (hroster : host.roster = guest.roster)
    (hbase :
      host.committedBase = guest.committedBase)
    (hhash :
      host.committedHash = guest.committedHash) :
    (bridgePresentation host guest hanchor hroster
        hbase hhash).record
      = host.record ++ guest.record
    ∧ (bridgePresentation host guest hanchor
        hroster hbase hhash).roster = host.roster :=
  ⟨rfl, rfl⟩

/-- The bridge overlaps the host: the host's own
    nonempty record sits inside the union. -/
theorem overlap_bridge_host
    (host guest : QuorumPresentation)
    (hanchor : guest.anchorTick ≤ host.anchorTick)
    (hroster : host.roster = guest.roster)
    (hbase :
      host.committedBase = guest.committedBase)
    (hhash :
      host.committedHash = guest.committedHash) :
    presentationsOverlap host
      (bridgePresentation host guest hanchor
        hroster hbase hhash) := by
  obtain ⟨c, hc⟩ :=
    List.exists_mem_of_ne_nil _ host.verdict.2.1
  exact ⟨c, hc, List.mem_append_left _ hc⟩

/-- The bridge overlaps the guest too: the
    guest's nonempty record also sits inside
    the union, disjoint from the host's or not. -/
theorem overlap_bridge_guest
    (host guest : QuorumPresentation)
    (hanchor : guest.anchorTick ≤ host.anchorTick)
    (hroster : host.roster = guest.roster)
    (hbase :
      host.committedBase = guest.committedBase)
    (hhash :
      host.committedHash = guest.committedHash) :
    presentationsOverlap guest
      (bridgePresentation host guest hanchor
        hroster hbase hhash) := by
  obtain ⟨c, hc⟩ :=
    List.exists_mem_of_ne_nil _ guest.verdict.2.1
  exact ⟨c, hc, List.mem_append_right _ hc⟩

/-- Headline construction: any two presentations
    agreeing on roster, base and hash admit a
    single bridge overlapping both — whichever
    anchor is later hosts the union record. No
    agreement of anchors, parties, entries or
    records is needed. -/
theorem bridge_exists_of_eq
    {p q : QuorumPresentation}
    (hroster : p.roster = q.roster)
    (hbase : p.committedBase = q.committedBase)
    (hhash : p.committedHash = q.committedHash) :
    ∃ r : QuorumPresentation,
      presentationsOverlap p r
      ∧ presentationsOverlap q r
      ∧ (r.record = p.record ++ q.record
        ∨ r.record = q.record ++ p.record)
      ∧ r.roster = p.roster := by
  rcases Nat.le_total q.anchorTick p.anchorTick with
    hanchor | hanchor
  · exact
      ⟨bridgePresentation p q hanchor hroster
          hbase hhash,
       overlap_bridge_host p q hanchor hroster
         hbase hhash,
       overlap_bridge_guest p q hanchor hroster
         hbase hhash,
       Or.inl rfl, rfl⟩
  · exact
      ⟨bridgePresentation q p hanchor hroster.symm
          hbase.symm hhash.symm,
       overlap_bridge_guest q p hanchor
         hroster.symm hbase.symm hhash.symm,
       overlap_bridge_host q p hanchor
         hroster.symm hbase.symm hhash.symm,
       Or.inr rfl, hroster.symm⟩

/-- Converse of Phase 153: agreeing on roster,
    base and hash is enough to be linked, via
    the two-link relay through the bridge. -/
theorem linked_of_eq
    {p q : QuorumPresentation}
    (hroster : p.roster = q.roster)
    (hbase : p.committedBase = q.committedBase)
    (hhash : p.committedHash = q.committedHash) :
    OverlapLinked p q := by
  obtain ⟨r, hp, hq, -, -⟩ :=
    bridge_exists_of_eq hroster hbase hhash
  exact linked_trans (overlap_linked hp)
    (linked_symm (overlap_linked hq))

/-- Linking is exactly triple equality: the
    connected components of Phase 153 are
    precisely the fibres of (roster, base,
    hash) — no component is smaller, none
    larger. -/
theorem linked_iff_eq
    {p q : QuorumPresentation} :
    OverlapLinked p q
    ↔ p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash :=
  ⟨linked_eq,
   fun ⟨hroster, hbase, hhash⟩ =>
     linked_of_eq hroster hbase hhash⟩

/-- One intermediary always suffices: linked
    presentations are joined by a relay of at
    most two links through a single bridge,
    however long the original relay was. -/
theorem two_link_relay
    {p q : QuorumPresentation}
    (h : OverlapLinked p q) :
    ∃ r : QuorumPresentation,
      presentationsOverlap p r
      ∧ presentationsOverlap q r := by
  obtain ⟨hroster, hbase, hhash⟩ := linked_eq h
  obtain ⟨r, hp, hq, -, -⟩ :=
    bridge_exists_of_eq hroster hbase hhash
  exact ⟨r, hp, hq⟩

/-- Adversarial boundary, base coordinate:
    different committed bases are never linked,
    by any relay. -/
theorem ne_base_not_linked
    {p q : QuorumPresentation}
    (hne : p.committedBase ≠ q.committedBase) :
    ¬ OverlapLinked p q :=
  fun h => hne (linked_eq h).2.1

/-- Adversarial boundary, hash coordinate:
    different committed hashes are never
    linked, by any relay. -/
theorem ne_hash_not_linked
    {p q : QuorumPresentation}
    (hne : p.committedHash ≠ q.committedHash) :
    ¬ OverlapLinked p q :=
  fun h => hne (linked_eq h).2.2

/-- Concretely: the Phase 148 registry presented
    with only party 1's lodgement and only
    party 2's has disjoint records and no
    direct pin, yet a single bridge presentation
    overlaps both ends. -/
theorem bridge_concrete :
    ∃ p q r : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ q.record = [(2, 0, 100, 70203)]
      ∧ ¬ presentationsOverlap p q
      ∧ presentationsOverlap p r
      ∧ presentationsOverlap q r
      ∧ r.roster = p.roster := by
  obtain ⟨p, q, hp, hq, hno, hlink, -⟩ :=
    linked_concrete
  obtain ⟨r, hpr, hqr⟩ := two_link_relay hlink
  exact
    ⟨p, q, r, hp, hq, hno, hpr, hqr,
     (linked_eq (overlap_linked hpr)).1.symm⟩
