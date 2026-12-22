import ChainCommitmentGate

/-! Phase 153: Connected-commitment gate —
overlap pinning is an equivalence relation.
Phase 152 proved a chain of overlapping quorum
presentations pins every member to one roster,
base and hash. This phase takes the closure:
`OverlapLinked p q` holds when a finite relay
of overlap links connects `p` to `q` (or they
are the same presentation). The headline facts
are that linked presentations always agree on
roster, base and hash (`linked_eq`), that the
relation is reflexive, symmetric and transitive
(`linked_equivalence`) — so presentations split
into connected components, each component
carrying exactly one roster and parameter pair
(`component_unique`) — and that the closure is
exactly chain membership from the head
(`linked_iff_chain`): no relay, no pin, and
every relay is a chain.

The boundary is exact, proved adversarially:
presentations with different rosters are never
linked, by any relay of any length
(`ne_roster_not_linked`), and the Phase 152 gap
pair admits no relay at all
(`gap_not_linked`) — components for different
rosters are genuinely disjoint, not merely
unconnected by a direct link. Concretely
(`linked_concrete`), the Phase 148 registry
presented with only party 1's lodgement and
only party 2's is linked through the full
record while the two ends share no lodgement.

Honest scope: that every shared lodgement
really was lodged at that tick with a party the
experimenter does not control, that no further
commitment was lodged off-record, that relay
intermediaries are really independent parties
rather than one party presenting repeatedly, a
real uncontrolled clock, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-152 TCB
remain benchmark TCB. `wideHash` is still a toy
polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or superiority
claim is made.
-/

/-- Two presentations are linked when a finite
    relay of overlap links connects them. The
    reflexive case needs no lodgement: a
    presentation is trivially in its own
    component. -/
inductive OverlapLinked :
    QuorumPresentation → QuorumPresentation → Prop
  | refl (p : QuorumPresentation) :
      OverlapLinked p p
  | step {p q r : QuorumPresentation} :
      presentationsOverlap p q →
      OverlapLinked q r →
      OverlapLinked p r

/-- A single overlap link is a relay of length
    one. -/
theorem overlap_linked
    {p q : QuorumPresentation}
    (h : presentationsOverlap p q) :
    OverlapLinked p q :=
  OverlapLinked.step h (OverlapLinked.refl q)

/-- Headline: linked presentations agree on
    roster, committed base and committed hash,
    however long the relay between them. -/
theorem linked_eq
    {p q : QuorumPresentation}
    (h : OverlapLinked p q) :
    p.roster = q.roster
    ∧ p.committedBase = q.committedBase
    ∧ p.committedHash = q.committedHash := by
  induction h with
  | refl p => exact ⟨rfl, rfl, rfl⟩
  | step hov _ ih =>
      have hpp := overlap_eq hov
      exact
        ⟨hpp.1.trans ih.1,
         hpp.2.1.trans ih.2.1,
         hpp.2.2.trans ih.2.2⟩

/-- Linked presentations present the same
    roster. -/
theorem linked_roster_eq
    {p q : QuorumPresentation}
    (h : OverlapLinked p q) :
    p.roster = q.roster :=
  (linked_eq h).1

/-- A relay can be extended by one overlap link
    at its far end. -/
theorem linked_append_overlap :
    ∀ {p q : QuorumPresentation},
      OverlapLinked p q →
      ∀ {r : QuorumPresentation},
        presentationsOverlap q r →
        OverlapLinked p r
  | _, _, OverlapLinked.refl p, _, hov =>
      OverlapLinked.step hov (OverlapLinked.refl _)
  | _, _, OverlapLinked.step hov hlink, _, hov' =>
      OverlapLinked.step hov
        (linked_append_overlap hlink hov')

/-- Linking is symmetric: every relay runs
    backwards, link by link. -/
theorem linked_symm
    {p q : QuorumPresentation}
    (h : OverlapLinked p q) :
    OverlapLinked q p := by
  induction h with
  | refl p => exact OverlapLinked.refl p
  | step hov _ ih =>
      exact linked_append_overlap ih (overlap_symm hov)

/-- Linking is transitive: relays concatenate. -/
theorem linked_trans :
    ∀ {p q r : QuorumPresentation},
      OverlapLinked p q → OverlapLinked q r →
      OverlapLinked p r
  | _, _, _, OverlapLinked.refl _, h => h
  | _, _, _, OverlapLinked.step hov hlink, h =>
      OverlapLinked.step hov (linked_trans hlink h)

/-- Overlap linking is an equivalence relation,
    so presentations partition into connected
    components. -/
theorem linked_equivalence :
    Equivalence OverlapLinked :=
  ⟨OverlapLinked.refl, linked_symm, linked_trans⟩

/-- One component, one roster and parameter
    pair: anything linked to a common
    presentation agrees with anything else
    linked to it. -/
theorem component_unique
    {p q r : QuorumPresentation}
    (hq : OverlapLinked p q)
    (hr : OverlapLinked p r) :
    q.roster = r.roster
    ∧ q.committedBase = r.committedBase
    ∧ q.committedHash = r.committedHash := by
  have h1 := linked_eq hq
  have h2 := linked_eq hr
  exact
    ⟨h1.1.symm.trans h2.1,
     h1.2.1.symm.trans h2.2.1,
     h1.2.2.symm.trans h2.2.2⟩

/-- The head of a chain is linked to every
    member: a chain is a relay. -/
theorem chain_head_linked :
    ∀ (ps : List QuorumPresentation)
      (p q : QuorumPresentation),
      overlapChain (p :: ps) → q ∈ p :: ps →
      OverlapLinked p q
  | [], p, q, _, hq => by
      simp at hq
      subst hq
      exact OverlapLinked.refl q
  | q' :: ps', p, q, h, hq => by
      obtain ⟨hov, hrest⟩ := h
      simp at hq
      rcases hq with rfl | hq
      · exact OverlapLinked.refl q
      · exact OverlapLinked.step hov
          (chain_head_linked ps' q' q hrest
            (List.mem_cons.mpr hq))

/-- Any two members of one chain are linked,
    even when their records are disjoint. -/
theorem chain_mem_linked
    {ps : List QuorumPresentation}
    {p q : QuorumPresentation}
    (h : overlapChain ps)
    (hp : p ∈ ps) (hq : q ∈ ps) :
    OverlapLinked p q := by
  cases ps with
  | nil => simp at hp
  | cons head ps' =>
      exact linked_trans
        (linked_symm (chain_head_linked ps' head p h hp))
        (chain_head_linked ps' head q h hq)

/-- Every relay is a chain: linked presentations
    sit in one overlap chain with the first as
    head. Together with `chain_head_linked` this
    says the closure adds nothing beyond chains. -/
theorem linked_chain_exists
    {p q : QuorumPresentation}
    (h : OverlapLinked p q) :
    ∃ ps : List QuorumPresentation,
      overlapChain (p :: ps) ∧ q ∈ p :: ps := by
  induction h with
  | refl p => exact ⟨[], trivial, by simp⟩
  | step hov _ ih =>
      obtain ⟨ps, hchain, hmem⟩ := ih
      exact
        ⟨_ :: ps, ⟨hov, hchain⟩,
         List.mem_cons_of_mem _ hmem⟩

/-- Linking is exactly chain membership from the
    head — the equivalence closure of overlap is
    precisely Phase 152's relay, no more. -/
theorem linked_iff_chain
    {p q : QuorumPresentation} :
    OverlapLinked p q
    ↔ ∃ ps : List QuorumPresentation,
        overlapChain (p :: ps) ∧ q ∈ p :: ps :=
  ⟨linked_chain_exists,
   fun ⟨ps, hchain, hmem⟩ =>
     chain_head_linked ps p q hchain hmem⟩

/-- Adversarial boundary: different rosters are
    never linked, by a relay of any length
    through any intermediaries. Components for
    different rosters are disjoint. -/
theorem ne_roster_not_linked
    {p q : QuorumPresentation}
    (hne : p.roster ≠ q.roster) :
    ¬ OverlapLinked p q :=
  fun h => hne (linked_roster_eq h)

/-- The Phase 152 gap pair admits no relay at
    all: two anchored rosters that differ have
    quorum presentations that are not linked, so
    no chain of intermediaries can pin them
    together after the fact. -/
theorem gap_not_linked
    {t₁ t₂ : Nat} {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    (h₁ : anchoredRosterVerdict t₁ r₁ p₁ e₁)
    (h₂ : anchoredRosterVerdict t₂ r₂ p₂ e₂)
    (hne : r₁ ≠ r₂) :
    ∃ p q : QuorumPresentation,
      p.roster ≠ q.roster
      ∧ ¬ presentationsOverlap p q
      ∧ ¬ OverlapLinked p q := by
  obtain ⟨p, q, hne', hno, -⟩ :=
    gap_can_pin_different h₁ h₂ hne
  exact ⟨p, q, hne', hno, ne_roster_not_linked hne'⟩

/-- Concretely: the Phase 148 registry presented
    with only party 1's lodgement and only
    party 2's shares no lodgement between the
    ends, yet the ends are linked through the
    full record and pinned to the same roster. -/
theorem linked_concrete :
    ∃ p r : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ r.record = [(2, 0, 100, 70203)]
      ∧ ¬ presentationsOverlap p r
      ∧ OverlapLinked p r
      ∧ p.roster = r.roster := by
  obtain ⟨p, q, r, hp, -, hr, hchain, hno, hroster⟩ :=
    chain_relay_concrete
  exact
    ⟨p, r, hp, hr, hno,
     chain_head_linked [q, r] p r hchain (by simp),
     hroster⟩
