import BridgeCommitmentGate

/-! Phase 155: Finite-hub gate — any finite
family in one fibre has a single hub
presentation overlapping every member, and
no hub exists across fibres.

Phase 154 showed two presentations agreeing on
(roster, base, hash) admit one bridge
overlapping both. This phase generalises the
bridge from a pair to any finite family: given
a nonempty list of presentations pairwise
agreeing on the triple, the member with the
latest anchor hosts the union of all records
(`hubPresentation`, `finite_family_hub`). Every
lodgement in the union was lodged by its own
member's anchor, hence by the host's later
anchor, names a party on the shared roster and
carries the shared base and hash, so the union
is a valid quorum record for the host, and the
hub overlaps every member at once — however
disjoint their records are pairwise. So a whole
finite component is pinned by one presentation,
not merely pairwise by relays.

The characterisation is exact
(`finite_family_hub_iff`): a nonempty family
admits a common hub iff its members pairwise
agree on the triple. Across fibres no hub can
exist (`no_common_hub_of_ne`,
`ne_hash_no_common_hub`): a common hub would
link its members, contradicting Phase 153/154.
Concretely (`hub_concrete`), the Phase 148
registry presented with only party 1's
lodgement and only party 2's — disjoint, no
direct pin — admits a hub whose record is
exactly the two lodgements together.

Honest scope: the hub is a constructed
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
frontier baseline, and all Phase 130-154 TCB
remain benchmark TCB. `wideHash` is still a
toy polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or
superiority claim is made.
-/

/-- The hub presentation: the host (a member
    with the latest anchor) presenting the union
    of the whole family's lodged records. Valid
    exactly when every member agrees with the
    host on roster, base and hash and no member
    anchors later than the host, so every
    lodgement in the union was lodged by the
    host's anchor tick. -/
def hubPresentation
    (host : QuorumPresentation)
    (family : List QuorumPresentation)
    (hhost : host ∈ family)
    (hsame : ∀ q ∈ family,
      q.roster = host.roster
      ∧ q.committedBase = host.committedBase
      ∧ q.committedHash = host.committedHash)
    (hanchor : ∀ q ∈ family,
      q.anchorTick ≤ host.anchorTick) :
    QuorumPresentation where
  anchorTick := host.anchorTick
  committedBase := host.committedBase
  committedHash := host.committedHash
  roster := host.roster
  parties := host.parties
  entries := host.entries
  record := family.flatMap
    (fun q => q.record)
  verdict := by
    refine ⟨host.verdict.1, ?_, ?_, ?_⟩
    · intro hnil
      obtain ⟨c, hc⟩ :=
        List.exists_mem_of_ne_nil _
          host.verdict.2.1
      have hmem : c ∈ family.flatMap
          (fun q => q.record) :=
        List.mem_flatMap.mpr ⟨host, hhost, hc⟩
      rw [hnil] at hmem
      simp at hmem
    · intro c hc
      obtain ⟨q, hq, hcq⟩ :=
        List.mem_flatMap.mp hc
      rw [← (hsame q hq).1]
      exact q.verdict.2.2.1 c hcq
    · intro c hc
      obtain ⟨q, hq, hcq⟩ :=
        List.mem_flatMap.mp hc
      obtain ⟨htick, hb, hh⟩ :=
        q.verdict.2.2.2 c hcq
      exact
        ⟨Nat.le_trans htick (hanchor q hq),
         hb.trans (hsame q hq).2.1,
         hh.trans (hsame q hq).2.2⟩

/-- The hub carries the union record and the
    host's roster and parameters. -/
theorem hub_record
    (host : QuorumPresentation)
    (family : List QuorumPresentation)
    (hhost : host ∈ family)
    (hsame : ∀ q ∈ family,
      q.roster = host.roster
      ∧ q.committedBase = host.committedBase
      ∧ q.committedHash = host.committedHash)
    (hanchor : ∀ q ∈ family,
      q.anchorTick ≤ host.anchorTick) :
    (hubPresentation host family hhost hsame
        hanchor).record
      = family.flatMap (fun q => q.record)
    ∧ (hubPresentation host family hhost hsame
        hanchor).roster = host.roster :=
  ⟨rfl, rfl⟩

/-- The hub overlaps every member of the
    family: each member's own nonempty record
    sits inside the union, however disjoint the
    members are from each other. -/
theorem overlap_hub_of_mem
    (host : QuorumPresentation)
    (family : List QuorumPresentation)
    (hhost : host ∈ family)
    (hsame : ∀ q ∈ family,
      q.roster = host.roster
      ∧ q.committedBase = host.committedBase
      ∧ q.committedHash = host.committedHash)
    (hanchor : ∀ q ∈ family,
      q.anchorTick ≤ host.anchorTick)
    {q : QuorumPresentation} (hq : q ∈ family) :
    presentationsOverlap q
      (hubPresentation host family hhost hsame
        hanchor) := by
  obtain ⟨c, hc⟩ :=
    List.exists_mem_of_ne_nil _ q.verdict.2.1
  exact
    ⟨c, hc, List.mem_flatMap.mpr ⟨q, hq, hc⟩⟩

/-- Every nonempty family has a member whose
    anchor is no earlier than every member's:
    the natural host for the union record. -/
theorem exists_max_anchor_member :
    ∀ {family : List QuorumPresentation},
      family ≠ [] →
      ∃ host ∈ family, ∀ q ∈ family,
        q.anchorTick ≤ host.anchorTick := by
  intro family
  induction family with
  | nil => intro h; exact absurd rfl h
  | cons p rest ih =>
      intro _
      cases rest with
      | nil =>
          exact
            ⟨p, by simp, fun q hq => by
              simp at hq
              subst hq
              exact Nat.le_refl _⟩
      | cons r rest' =>
          obtain ⟨host, hhost, hmax⟩ :=
            ih (by simp)
          rcases Nat.le_total host.anchorTick
              p.anchorTick with h | h
          · exact
              ⟨p, by simp, fun q hq => by
                rcases List.mem_cons.mp hq with
                  rfl | hq
                · exact Nat.le_refl _
                · exact
                    Nat.le_trans (hmax q hq) h⟩
          · exact
              ⟨host, List.mem_cons_of_mem p hhost,
               fun q hq => by
                rcases List.mem_cons.mp hq with
                  rfl | hq
                · exact h
                · exact hmax q hq⟩

/-- Headline construction: any nonempty finite
    family pairwise agreeing on roster, base
    and hash admits a single hub presentation
    overlapping every member at once, carrying
    the union of all records and the family's
    shared triple. No agreement of anchors,
    parties, entries or records is needed. -/
theorem finite_family_hub
    {family : List QuorumPresentation}
    (hne : family ≠ [])
    (hsame : ∀ p ∈ family, ∀ q ∈ family,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash) :
    ∃ hub : QuorumPresentation,
      (∀ q ∈ family,
        presentationsOverlap q hub)
      ∧ hub.record
        = family.flatMap (fun q => q.record)
      ∧ ∀ q ∈ family,
          hub.roster = q.roster
          ∧ hub.committedBase
            = q.committedBase
          ∧ hub.committedHash
            = q.committedHash := by
  obtain ⟨host, hhost, hmax⟩ :=
    exists_max_anchor_member hne
  refine
    ⟨hubPresentation host family hhost
        (fun q hq => hsame q hq host hhost)
        hmax,
     fun q hq =>
       overlap_hub_of_mem host family hhost
         (fun q hq => hsame q hq host hhost)
         hmax hq,
     rfl,
     fun q hq => hsame host hhost q hq⟩

/-- Converse: a common hub pins the whole
    family to one triple — members overlapping
    one presentation pairwise agree on roster,
    base and hash. -/
theorem common_hub_pairwise_eq
    {family : List QuorumPresentation}
    {hub : QuorumPresentation}
    (hover : ∀ q ∈ family,
      presentationsOverlap q hub) :
    ∀ p ∈ family, ∀ q ∈ family,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash := by
  intro p hp q hq
  have h1 := overlap_eq (hover p hp)
  have h2 := overlap_eq (hover q hq)
  exact
    ⟨h1.1.trans h2.1.symm,
     h1.2.1.trans h2.2.1.symm,
     h1.2.2.trans h2.2.2.symm⟩

/-- The characterisation is exact: a nonempty
    finite family admits a common hub iff its
    members pairwise agree on roster, base and
    hash — the hub exists precisely inside one
    fibre of Phase 154. -/
theorem finite_family_hub_iff
    {family : List QuorumPresentation}
    (hne : family ≠ []) :
    (∃ hub : QuorumPresentation,
      ∀ q ∈ family,
        presentationsOverlap q hub)
    ↔ ∀ p ∈ family, ∀ q ∈ family,
        p.roster = q.roster
        ∧ p.committedBase = q.committedBase
        ∧ p.committedHash = q.committedHash :=
  ⟨fun ⟨hub, hover⟩ =>
     common_hub_pairwise_eq hover,
   fun hsame => by
     obtain ⟨hub, hover, -, -⟩ :=
       finite_family_hub hne hsame
     exact ⟨hub, hover⟩⟩

/-- Adversarial boundary: presentations
    disagreeing on the triple admit no common
    hub — a hub overlapping both would link
    them, contradicting Phase 153/154. -/
theorem no_common_hub_of_ne
    {p q : QuorumPresentation}
    (hne : ¬ (p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)) :
    ¬ ∃ hub : QuorumPresentation,
      presentationsOverlap p hub
      ∧ presentationsOverlap q hub :=
  fun ⟨hub, hp, hq⟩ =>
    hne (common_hub_pairwise_eq
      (family := [p, q]) (hub := hub)
      (fun x hx => by
        simp at hx
        rcases hx with rfl | rfl
        · exact hp
        · exact hq)
      p (by simp) q (by simp))

/-- Adversarial boundary, hash coordinate:
    different committed hashes admit no common
    hub, however the records are arranged. -/
theorem ne_hash_no_common_hub
    {p q : QuorumPresentation}
    (hne : p.committedHash ≠ q.committedHash) :
    ¬ ∃ hub : QuorumPresentation,
      presentationsOverlap p hub
      ∧ presentationsOverlap q hub :=
  no_common_hub_of_ne
    (fun h => hne h.2.2)

/-- Concretely: the Phase 148 registry presented
    with only party 1's lodgement and only
    party 2's has disjoint records and no
    direct pin, yet a single hub overlaps both
    ends and its record is exactly the two
    lodgements together. -/
theorem hub_concrete :
    ∃ p q hub : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ q.record = [(2, 0, 100, 70203)]
      ∧ ¬ presentationsOverlap p q
      ∧ presentationsOverlap p hub
      ∧ presentationsOverlap q hub
      ∧ hub.record
        = [(1, 0, 100, 70203),
           (2, 0, 100, 70203)] := by
  obtain ⟨p, q, hp, hq, hno, hlink, -⟩ :=
    linked_concrete
  have htriple := linked_eq hlink
  have hsame : ∀ a ∈ [p, q], ∀ b ∈ [p, q],
      a.roster = b.roster
      ∧ a.committedBase = b.committedBase
      ∧ a.committedHash = b.committedHash := by
    intro a ha b hb
    simp at ha hb
    rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact htriple
    · exact
        ⟨htriple.1.symm, htriple.2.1.symm,
         htriple.2.2.symm⟩
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hub, hover, hrec, -⟩ :=
    finite_family_hub (by simp) hsame
  refine
    ⟨p, q, hub, hp, hq, hno,
     hover p (by simp), hover q (by simp), ?_⟩
  rw [hrec]
  simp [hp, hq]
