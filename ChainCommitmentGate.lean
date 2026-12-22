import OverlapCommitmentGate

/-! Phase 152: Chain-commitment gate — overlap
pinning relays. Phase 151 proved one lodgement
in common pins two quorum presentations to the
same roster, and disjoint records pin nothing
against each other. This phase proves the relay
form: in a list of presentations where each
consecutive pair shares a lodgement, *every*
member is pinned to the head's roster, base and
hash (`chain_mem_eq_head`, `chain_all_roster_eq`,
`chain_all_params_eq`) — including members whose
records are disjoint from the head's and from
each other's. Direct overlap is therefore not
needed between the two presentations being
compared; a chain of intermediaries, each sharing
one lodgement with its neighbour, carries the
pin across any distance.

The boundary is still exact, proved
adversarially: a single gap breaks the relay.
Two anchored rosters that differ admit quorum
presentations with disjoint records, and that
pair is not a chain and does not overlap
(`gap_can_pin_different`) — so the pin travels
only along unbroken overlap links, never across
a missing one. Concretely
(`chain_relay_concrete`), the Phase 148 registry
presented with only party 1's lodgement, then
with both, then with only party 2's, forms a
chain whose two ends share no lodgement at all,
yet the chain pins both ends to `[1, 2]`;
deleting the middle presentation would leave
exactly the disjoint pair Phase 151 proved pins
nothing.

Honest scope: that every shared lodgement
really was lodged at that tick with a party the
experimenter does not control, that no further
commitment was lodged off-record, that the
intermediaries are really independent parties
rather than one party presenting three times, a
real uncontrolled clock, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-151 TCB
remain benchmark TCB. `wideHash` is still a toy
polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or superiority
claim is made.
-/

/-- One quorum presentation, packaged with its
    verdict so presentations can be listed and
    chained. -/
structure QuorumPresentation where
  anchorTick : Nat
  committedBase : Nat
  committedHash : Nat
  roster : List Nat
  parties :
    List (Nat × List (Nat × List (Nat × Nat)))
  entries : List IndexedEntry
  record : List (Nat × Nat × Nat × Nat)
  verdict : quorumCommitmentVerdict anchorTick
    committedBase committedHash roster parties
    entries record

/-- Two presentations overlap when some lodgement
    lies in both records (Phase 151's pin). -/
def presentationsOverlap
    (p q : QuorumPresentation) : Prop :=
  ∃ c, c ∈ p.record ∧ c ∈ q.record

/-- A chain of presentations: every consecutive
    pair overlaps. Empty and singleton lists are
    chains vacuously. -/
def overlapChain :
    List QuorumPresentation → Prop
  | [] => True
  | [_] => True
  | p :: q :: ps =>
      presentationsOverlap p q
      ∧ overlapChain (q :: ps)

/-- Overlap is symmetric. -/
theorem overlap_symm
    {p q : QuorumPresentation}
    (h : presentationsOverlap p q) :
    presentationsOverlap q p := by
  obtain ⟨c, hc₁, hc₂⟩ := h
  exact ⟨c, hc₂, hc₁⟩

/-- One overlap link already forces roster, base
    and hash to agree (Phase 151, packaged). -/
theorem overlap_eq
    {p q : QuorumPresentation}
    (h : presentationsOverlap p q) :
    p.roster = q.roster
    ∧ p.committedBase = q.committedBase
    ∧ p.committedHash = q.committedHash := by
  obtain ⟨c, hc₁, hc₂⟩ := h
  exact
    ⟨quorum_unique_of_shared p.verdict q.verdict
       hc₁ hc₂,
     (quorum_shared_params_agree p.verdict
       q.verdict hc₁ hc₂).1,
     (quorum_shared_params_agree p.verdict
       q.verdict hc₁ hc₂).2⟩

/-- A singleton is a chain. -/
theorem chain_single (p : QuorumPresentation) :
    overlapChain [p] :=
  trivial

/-- Prepending a presentation that overlaps the
    head of a chain keeps it a chain: the relay
    extends one link at a time. -/
theorem chain_cons
    {p q : QuorumPresentation}
    {ps : List QuorumPresentation}
    (hov : presentationsOverlap p q)
    (h : overlapChain (q :: ps)) :
    overlapChain (p :: q :: ps) :=
  ⟨hov, h⟩

/-- Dropping the head of a chain leaves a chain:
    every suffix of a relay is itself a relay. -/
theorem chain_tail
    {p : QuorumPresentation}
    {ps : List QuorumPresentation}
    (h : overlapChain (p :: ps)) :
    overlapChain ps := by
  cases ps with
  | nil => trivial
  | cons q ps' => exact h.2

/-- A two-presentation list is a chain exactly
    when the pair overlaps: with no intermediary,
    Phase 151's direct pin is the whole story. -/
theorem chain_two_iff_overlap
    {p q : QuorumPresentation} :
    overlapChain [p, q]
    ↔ presentationsOverlap p q :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- Headline relay: every member of a chain is
    pinned to the head's roster, base and hash,
    however far along the chain it sits and
    whatever its own record contains. The pin
    is carried link by link; no member needs to
    overlap the head directly. -/
theorem chain_mem_eq_head :
    ∀ (ps : List QuorumPresentation)
      (p q : QuorumPresentation),
      overlapChain (p :: ps) → q ∈ p :: ps →
      q.roster = p.roster
      ∧ q.committedBase = p.committedBase
      ∧ q.committedHash = p.committedHash
  | [], p, q, _, hq => by
      simp at hq
      subst hq
      exact ⟨rfl, rfl, rfl⟩
  | q' :: ps', p, q, h, hq => by
      obtain ⟨hov, hrest⟩ := h
      simp at hq
      rcases hq with rfl | hq
      · exact ⟨rfl, rfl, rfl⟩
      · have hmem :=
          chain_mem_eq_head ps' q' q hrest
            (List.mem_cons.mpr hq)
        have hpp := overlap_eq hov
        exact
          ⟨hmem.1.trans hpp.1.symm,
           hmem.2.1.trans hpp.2.1.symm,
           hmem.2.2.trans hpp.2.2.symm⟩

/-- Every member of a chain has the head's
    roster. -/
theorem chain_mem_roster_eq_head
    {p q : QuorumPresentation}
    {ps : List QuorumPresentation}
    (h : overlapChain (p :: ps))
    (hq : q ∈ p :: ps) :
    q.roster = p.roster :=
  (chain_mem_eq_head ps p q h hq).1

/-- Every member of a chain presents the head's
    committed base and hash. -/
theorem chain_mem_params_eq_head
    {p q : QuorumPresentation}
    {ps : List QuorumPresentation}
    (h : overlapChain (p :: ps))
    (hq : q ∈ p :: ps) :
    q.committedBase = p.committedBase
    ∧ q.committedHash = p.committedHash :=
  ⟨(chain_mem_eq_head ps p q h hq).2.1,
   (chain_mem_eq_head ps p q h hq).2.2⟩

/-- Any two members of one chain present the
    identical roster, even if their records are
    disjoint: the intermediaries between them
    carry the pin. -/
theorem chain_all_roster_eq
    {ps : List QuorumPresentation}
    {p q : QuorumPresentation}
    (h : overlapChain ps)
    (hp : p ∈ ps) (hq : q ∈ ps) :
    p.roster = q.roster := by
  cases ps with
  | nil => simp at hp
  | cons head ps' =>
      exact
        (chain_mem_roster_eq_head h hp).trans
          (chain_mem_roster_eq_head h hq).symm

/-- Any two members of one chain present the
    identical committed base and hash. -/
theorem chain_all_params_eq
    {ps : List QuorumPresentation}
    {p q : QuorumPresentation}
    (h : overlapChain ps)
    (hp : p ∈ ps) (hq : q ∈ ps) :
    p.committedBase = q.committedBase
    ∧ p.committedHash = q.committedHash := by
  cases ps with
  | nil => simp at hp
  | cons head ps' =>
      have hp' := chain_mem_params_eq_head h hp
      have hq' := chain_mem_params_eq_head h hq
      exact
        ⟨hp'.1.trans hq'.1.symm,
         hp'.2.trans hq'.2.symm⟩

/-- Adversarial boundary: one gap breaks the
    relay. Two anchored rosters that differ admit
    quorum presentations that neither overlap nor
    form a chain, so no pin crosses a missing
    link — chain membership, not mere
    presentation, is what carries the pin. -/
theorem gap_can_pin_different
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
      ∧ ¬ overlapChain [p, q] := by
  obtain ⟨b₁, hh₁, b₂, hh₂, C₁, C₂,
    hv₁, hv₂, hdisj⟩ :=
    disjoint_records_can_pin_different h₁ h₂ hne
  refine
    ⟨⟨t₁, b₁, hh₁, r₁, p₁, e₁, C₁, hv₁⟩,
     ⟨t₂, b₂, hh₂, r₂, p₂, e₂, C₂, hv₂⟩,
     hne, ?_, ?_⟩
  · rintro ⟨c, hc₁, hc₂⟩
    exact hdisj c hc₁ hc₂
  · intro hchain
    obtain ⟨c, hc₁, hc₂⟩ := hchain.1
    exact hdisj c hc₁ hc₂

/-- Concretely: the Phase 148 registry presented
    with only party 1's lodgement, then with
    both lodgements, then with only party 2's,
    is a chain whose two ends share no lodgement
    at all — yet the relay pins both ends to the
    same roster. Without the middle presentation
    the ends are exactly Phase 151's disjoint,
    unpinned pair. -/
theorem chain_relay_concrete :
    ∃ p q r : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ q.record =
          [(1, 0, 100, 70203),
           (2, 0, 100, 70203)]
      ∧ r.record = [(2, 0, 100, 70203)]
      ∧ overlapChain [p, q, r]
      ∧ ¬ presentationsOverlap p r
      ∧ p.roster = r.roster := by
  obtain ⟨entries, h148, -, -, -⟩ :=
    length_free_concrete
  have hv₁ :
      quorumCommitmentVerdict 0 100 70203 [1, 2]
        [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
        entries [(1, 0, 100, 70203)] :=
    single_lodgement_suffices h148 (by decide)
      (by decide) rfl rfl
  have hv₂ :
      quorumCommitmentVerdict 0 100 70203 [1, 2]
        [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
        entries
        [(1, 0, 100, 70203),
         (2, 0, 100, 70203)] :=
    quorum_extend hv₁
      (by intro c hc; simp at hc; subst hc; simp)
      (by intro c hc; simp at hc;
          rcases hc with rfl | rfl <;> decide)
      (by intro c hc; simp at hc;
          rcases hc with rfl | rfl <;>
            exact ⟨by decide, rfl, rfl⟩)
  have hv₃ :
      quorumCommitmentVerdict 0 100 70203 [1, 2]
        [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
        entries [(2, 0, 100, 70203)] :=
    single_lodgement_suffices h148 (by decide)
      (by decide) rfl rfl
  refine
    ⟨⟨0, 100, 70203, [1, 2],
       [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])], entries,
       [(1, 0, 100, 70203)], hv₁⟩,
     ⟨0, 100, 70203, [1, 2],
       [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])], entries,
       [(1, 0, 100, 70203),
        (2, 0, 100, 70203)], hv₂⟩,
     ⟨0, 100, 70203, [1, 2],
       [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])], entries,
       [(2, 0, 100, 70203)], hv₃⟩,
     rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact
      ⟨⟨(1, 0, 100, 70203), by simp, by simp⟩,
       ⟨(2, 0, 100, 70203), by simp, by simp⟩,
       trivial⟩
  · rintro ⟨c, hc₁, hc₂⟩
    simp at hc₁ hc₂
    subst hc₁
    exact absurd hc₂ (by decide)
  · rfl
