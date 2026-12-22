import PartyDistinctGate

/-! Phase 162: Party-quorum gate — a distinct-party
count nobody is required to meet certifies nothing.

Phase 161 supplied the replay-proof distinct party
count, but no verdict anywhere consumed it: a claim
could still be quoted on the strength of one party's
presentation listed a hundred times, because nothing
required the count to reach any threshold. This phase
adds the missing predicate. `partyQuorum k family`
holds iff at least `k` distinct party ids occur across
the family's union record, and `partyQuorumVerdict`
adds the Phase 155 hub conditions (nonempty,
pairwise-agreeing fibre), so a passing family admits
one hub overlapping every member whose record is at
least `k` long (`partyQuorumVerdict_hub`).

Proved: lowering the threshold is the only direction
that preserves a quorum (`partyQuorum_mono_k`) —
raising `k` only refuses more; the count is monotone
under taking super-families (`distinctParties_le_of_subset`),
so appending presentations never destroys a quorum
(`partyQuorum_append_left`, `partyQuorum_append_right`);
and the headline replay facts: repeating a member
already present neither creates nor destroys a quorum
at any threshold (`duplicate_partyQuorum_iff`), and a
single-party presentation replicated any positive
number of times never reaches quorum 2
(`replicate_single_party_fails`) — replay volume is
not party multiplicity. The threshold is bounded by
everything it must be bounded by: a quorum `k` forces
at least `k` distinct lodgements
(`partyQuorum_le_distinctLodgements`), and if every
lodged party id lies in a roster list then
`k` cannot exceed that roster's length
(`partyQuorum_le_roster`), so a threshold above the
roster size is unmeetable however the record is
padded (`partyQuorumVerdict_fails_above_roster`).
The gate is live, not reject-all: every nonempty
family meets quorum 1 (`partyQuorum_one_of_nonempty`),
the empty family meets no positive quorum
(`partyQuorum_empty_fails`), and concretely
(`party_quorum_concrete`) the party-1 presentation
listed twice passes the quorum-1 verdict, fails the
quorum-2 verdict, and still fails quorum 2 listed a
hundred times.

Honest scope: `k` distinct party *ids in the record*
are still not `k` distinct real parties — one real
party can present under several ids and several can
share one — so this certifies no independence or
Sybil resistance; it proves only that, once ids are
honest, no amount of replay, regrouping or padding
manufactures a quorum the record does not contain.
Every hub is a constructed presentation; real
lodgement, uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-161 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority claim
is made.
-/

/-- At least `k` distinct party ids occur across
    the family's union record. -/
def partyQuorum (k : Nat)
    (family : List QuorumPresentation) : Prop :=
  k ≤ distinctParties family

/-- The quotable party-quorum claim: a nonempty,
    pairwise-agreeing family (so the Phase 155 hub
    exists) meeting the distinct-party threshold. -/
def partyQuorumVerdict (k : Nat)
    (family : List QuorumPresentation) : Prop :=
  family ≠ []
  ∧ (∀ p ∈ family, ∀ q ∈ family,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)
  ∧ partyQuorum k family

/-- Lowering the threshold preserves a quorum;
    raising it only refuses more. -/
theorem partyQuorum_mono_k {k j : Nat}
    {family : List QuorumPresentation}
    (hkj : k ≤ j) (h : partyQuorum j family) :
    partyQuorum k family :=
  Nat.le_trans hkj h

/-- The distinct party count is monotone in the
    family: a sub-family never counts more parties
    than a family containing it. -/
theorem distinctParties_le_of_subset
    {f g : List QuorumPresentation}
    (h : ∀ q ∈ f, q ∈ g) :
    distinctParties f ≤ distinctParties g := by
  unfold distinctParties distinctPartiesOfRecord
  apply List.Nodup.length_le_of_subset
    (nodup_distinctNats _)
  intro x hx
  rw [mem_party_family] at hx ⊢
  obtain ⟨q, hq, c, hc, hcx⟩ := hx
  exact ⟨q, h q hq, c, hc, hcx⟩

/-- Appending presentations never destroys a
    quorum, on either side. -/
theorem partyQuorum_append_left {k : Nat}
    {f g : List QuorumPresentation}
    (h : partyQuorum k f) :
    partyQuorum k (f ++ g) :=
  Nat.le_trans h
    (distinctParties_le_of_subset
      (fun _q hq => List.mem_append_left g hq))

theorem partyQuorum_append_right {k : Nat}
    {f g : List QuorumPresentation}
    (h : partyQuorum k f) :
    partyQuorum k (g ++ f) :=
  Nat.le_trans h
    (distinctParties_le_of_subset
      (fun _q hq => List.mem_append_right g hq))

/-- Headline replay invariance at the verdict
    level: repeating a member already present
    neither creates nor destroys a quorum, at any
    threshold. -/
theorem duplicate_partyQuorum_iff {k : Nat}
    {family : List QuorumPresentation}
    {q : QuorumPresentation} (hq : q ∈ family) :
    partyQuorum k (q :: family)
      ↔ partyQuorum k family := by
  unfold partyQuorum
  rw [duplicate_party_invariant hq]

/-- A single-party presentation replicated any
    positive number of times never reaches
    quorum 2: replay volume is not party
    multiplicity. -/
theorem replicate_single_party_fails
    {q : QuorumPresentation} {n : Nat}
    (hn : 0 < n)
    (h1 : distinctParties [q] = 1) :
    ¬ partyQuorum 2 (List.replicate n q) := by
  unfold partyQuorum
  rw [replicate_party_invariant q hn]
  have hrec : distinctPartiesOfRecord q.record
      = 1 := by
    have := h1
    unfold distinctParties at this
    simpa using this
  omega

/-- A quorum of `k` parties needs at least `k`
    distinct lodgements behind it. -/
theorem partyQuorum_le_distinctLodgements
    {k : Nat}
    {family : List QuorumPresentation}
    (h : partyQuorum k family) :
    k ≤ distinctLodgements family :=
  Nat.le_trans h
    (party_le_distinct_lodgements family)

/-- If every lodged party id lies in a roster
    list, no quorum can exceed that roster's
    length. -/
theorem partyQuorum_le_roster {k : Nat}
    {family : List QuorumPresentation}
    {roster : List Nat}
    (hmem : ∀ q ∈ family, ∀ c ∈ q.record,
      c.1 ∈ roster)
    (h : partyQuorum k family) :
    k ≤ roster.length := by
  unfold partyQuorum distinctParties
    distinctPartiesOfRecord at h
  refine Nat.le_trans h ?_
  apply List.Nodup.length_le_of_subset
    (nodup_distinctNats _)
  intro x hx
  rw [mem_party_family] at hx
  obtain ⟨q, hq, c, hc, rfl⟩ := hx
  exact hmem q hq c hc

/-- A passing verdict admits one hub overlapping
    every member, and the threshold is bounded by
    that hub record's length. -/
theorem partyQuorumVerdict_hub {k : Nat}
    {family : List QuorumPresentation}
    (h : partyQuorumVerdict k family) :
    ∃ hub : QuorumPresentation,
      (∀ q ∈ family,
        presentationsOverlap q hub)
      ∧ hub.record
        = family.flatMap (fun q => q.record)
      ∧ k ≤ hub.record.length := by
  obtain ⟨hne, hsame, hquorum⟩ := h
  obtain ⟨hub, hover, hrec, hle⟩ :=
    party_le_hub hne hsame
  exact ⟨hub, hover, hrec,
    Nat.le_trans hquorum hle⟩

/-- A threshold above the roster size is
    unmeetable: no padding of the record makes
    the verdict pass. -/
theorem partyQuorumVerdict_fails_above_roster
    {k : Nat}
    {family : List QuorumPresentation}
    {roster : List Nat}
    (hmem : ∀ q ∈ family, ∀ c ∈ q.record,
      c.1 ∈ roster)
    (hk : roster.length < k) :
    ¬ partyQuorumVerdict k family :=
  fun h => absurd
    (partyQuorum_le_roster hmem h.2.2)
    (Nat.not_le_of_gt hk)

/-- The gate is live: every nonempty family
    meets quorum 1. -/
theorem partyQuorum_one_of_nonempty
    {family : List QuorumPresentation}
    (hne : family ≠ []) :
    partyQuorum 1 family :=
  party_positive hne

/-- The empty family meets no positive quorum. -/
theorem partyQuorum_empty_fails {k : Nat}
    (hk : 0 < k) :
    ¬ partyQuorum k [] := by
  unfold partyQuorum distinctParties
    distinctPartiesOfRecord
  simp [distinctNats]
  omega

/-- Concretely: the party-1 presentation listed
    twice passes the quorum-1 verdict, fails the
    quorum-2 verdict, and still fails quorum 2
    listed a hundred times — replay cannot
    manufacture the second party. -/
theorem party_quorum_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ ¬ partyQuorumVerdict 2 [p, p]
      ∧ ¬ partyQuorum 2
          (List.replicate 100 p) := by
  obtain ⟨p, -, -, hp, -, -, -, -, h1, h2⟩ :=
    party_hub_concrete
  have hsame : ∀ a ∈ [p, p], ∀ b ∈ [p, p],
      a.roster = b.roster
      ∧ a.committedBase = b.committedBase
      ∧ a.committedHash = b.committedHash := by
    intro a ha b hb
    simp at ha hb
    rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl <;>
      exact ⟨rfl, rfl, rfl⟩
  have h100 : ¬ partyQuorum 2
      (List.replicate 100 p) :=
    replicate_single_party_fails (q := p)
      (n := 100) (by omega) h1
  refine ⟨p, hp,
    ⟨by simp, hsame, by
      unfold partyQuorum; omega⟩,
    fun h => by
      have := h.2.2
      unfold partyQuorum at this
      omega,
    h100⟩
