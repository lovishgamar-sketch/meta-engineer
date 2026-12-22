import PartyAccountabilityGate

/-! Phase 166: Party-exclusion gate — slashing the
equivocators costs exactly their count, no more.

Phase 165 computed the accountability list
`equivocatorIds f g`: every party id of `f` that
lodged both sides. Naming them is not yet a remedy.
This phase proves the remedy is safe and priced
exactly. `cleanPartyIds f g` is the complementary
filter of `f`'s deduplicated party ids — those that
do not equivocate against `g` — and the two lists
partition the distinct party count exactly
(`equivocator_add_clean`): excluding every
equivocator removes precisely
`(equivocatorIds f g).length` parties, never a
clean one, however often lodgements were replayed.

Two consequences. First, quorum survival with a
margin (`clean_quorum_of_margin`): if `f`'s distinct
party count exceeds the threshold `k` by at least
the equivocator count, the clean parties alone still
meet `k` — accountability cannot be weaponised to
break a quorum that had the margin. Second, a clean
party lodged in both families pins agreement
(`common_clean_agree`): if some id is clean in `f`
and also lodged in `g`, the two verdicts agree on
committed base and hash, with no majority hypothesis
needed. Contrapositively, under a genuine conflict
every clean party of `f` is absent from `g`
(`conflict_clean_disjoint`) — the overlap of two
conflicting verdicts consists entirely of
equivocators. The Byzantine form prices both
exclusions at once (`honest_clean_quorum_of_margin`):
removing equivocators and a compromised list `bad`
still leaves a `k`-quorum of honest clean parties
whenever the distinct count carries both margins.
Concretely (`party_exclusion_concrete`) the party-1
presentation listed twice keeps a clean quorum of 1
against itself with an empty accountability list.

Honest scope: "clean" means only "not shown
equivocating between these two records" — an id
absent from `g`, or equivocating off-record, counts
as clean here, and ids can be shared or multiplied.
Exclusion is proved at the party-id count level; no
real stake is slashed and no party is proved
dishonest. Real lodgement, uncontrolled
parties/clock, no off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier baseline,
and all Phase 130-165 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold. The v1
proposer is still synthetic, not a frontier LLM, and
no lower-cost or superiority claim is made.
-/

/-- The clean party ids of `f` against `g`: `f`'s
    deduplicated party ids that do not equivocate
    between the two families. -/
def cleanPartyIds
    (f g : List QuorumPresentation) : List Nat :=
  (partyIds f).filter
    (fun x => !equivocatesBool f g x)

/-- Membership is exact: clean iff lodged in `f`
    and not equivocating against `g`. -/
theorem mem_cleanPartyIds
    {f g : List QuorumPresentation} {x : Nat} :
    x ∈ cleanPartyIds f g
      ↔ x ∈ partyIds f
        ∧ ¬ partyEquivocates f g x := by
  simp only [cleanPartyIds, List.mem_filter]
  constructor
  · rintro ⟨hx, hbool⟩
    exact ⟨hx, fun h =>
      by rw [equivocatesBool_iff.mpr h] at hbool
         exact Bool.noConfusion hbool⟩
  · rintro ⟨hx, hno⟩
    refine ⟨hx, ?_⟩
    cases hb : equivocatesBool f g x with
    | false => rfl
    | true =>
        exact absurd (equivocatesBool_iff.mp hb) hno

/-- The clean list has no repeats, however often a
    clean party's lodgements are replayed. -/
theorem nodup_cleanPartyIds
    (f g : List QuorumPresentation) :
    (cleanPartyIds f g).Nodup :=
  nodup_filter_of_nodup _ (nodup_partyIds f)

/-- Exact partition: equivocators plus clean
    parties is precisely `f`'s distinct party
    count. Exclusion is priced exactly. -/
theorem equivocator_add_clean
    (f g : List QuorumPresentation) :
    (equivocatorIds f g).length
        + (cleanPartyIds f g).length
      = distinctParties f := by
  have h := length_filter_partition (partyIds f)
    (equivocatesBool f g)
  rw [length_partyIds] at h
  exact h

/-- Clean parties never outnumber all distinct
    parties of `f`. -/
theorem clean_le_distinct
    (f g : List QuorumPresentation) :
    (cleanPartyIds f g).length
      ≤ distinctParties f := by
  have h := equivocator_add_clean f g
  omega

/-- A clean quorum of size `k`: at least `k` party
    ids of `f` do not equivocate against `g`. -/
def cleanQuorum (k : Nat)
    (f g : List QuorumPresentation) : Prop :=
  k ≤ (cleanPartyIds f g).length

/-- Quorum survival: if `f`'s distinct party count
    beats `k` by at least the equivocator count,
    excluding every equivocator still leaves a
    clean `k`-quorum. -/
theorem clean_quorum_of_margin
    {k : Nat} {f g : List QuorumPresentation}
    (hmargin : k + (equivocatorIds f g).length
      ≤ distinctParties f) :
    cleanQuorum k f g := by
  have h := equivocator_add_clean f g
  unfold cleanQuorum
  omega

/-- The same survival read off a verdict: a
    party-quorum verdict at threshold
    `k + equivocator count` leaves a clean
    `k`-quorum after exclusion. -/
theorem clean_quorum_of_verdict_margin
    {k : Nat} {f g : List QuorumPresentation}
    (hf : partyQuorumVerdict
      (k + (equivocatorIds f g).length) f) :
    cleanQuorum k f g :=
  clean_quorum_of_margin hf.2.2

/-- A clean party lodged in both families pins
    agreement: the two verdicts share committed
    base and hash, no majority hypothesis needed. -/
theorem common_clean_agree
    {k : Nat} {f g : List QuorumPresentation}
    {p q : QuorumPresentation} {x : Nat}
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hp : p ∈ f) (hq : q ∈ g)
    (hclean : x ∈ cleanPartyIds f g)
    (hxg : x ∈ partyIds g) :
    p.committedBase = q.committedBase
    ∧ p.committedHash = q.committedHash := by
  obtain ⟨hxf, hno⟩ := mem_cleanPartyIds.mp hclean
  exact Classical.byContradiction (fun hne =>
    hno (equivocates_of_common_of_params_ne
      hf hg hp hq hxf hxg hne))

/-- Contrapositive: under a genuine conflict, no
    clean party of `f` lodged in `g` — the overlap
    of two conflicting verdicts is equivocators
    only. -/
theorem conflict_clean_disjoint
    {k : Nat} {f g : List QuorumPresentation}
    {p q : QuorumPresentation}
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hp : p ∈ f) (hq : q ∈ g)
    (hne : ¬ (p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)) :
    ∀ x ∈ cleanPartyIds f g, x ∉ partyIds g :=
  fun _x hxclean hxg =>
    hne (common_clean_agree hf hg hp hq hxclean hxg)

/-- Clean-and-common is symmetric: an id clean in
    `f` and lodged in `g` is clean in `g` and
    lodged in `f`, and conversely. -/
theorem clean_common_symm
    {f g : List QuorumPresentation} {x : Nat} :
    (x ∈ cleanPartyIds f g ∧ x ∈ partyIds g)
      ↔ (x ∈ cleanPartyIds g f
        ∧ x ∈ partyIds f) := by
  rw [mem_cleanPartyIds, mem_cleanPartyIds]
  constructor
  · rintro ⟨⟨hxf, hno⟩, hxg⟩
    exact ⟨⟨hxg, fun h =>
      hno (partyEquivocates_symm h)⟩, hxf⟩
  · rintro ⟨⟨hxg, hno⟩, hxf⟩
    exact ⟨⟨hxf, fun h =>
      hno (partyEquivocates_symm h)⟩, hxg⟩

/-- Honest clean parties: clean ids of `f` outside
    a compromised list `bad`. -/
def honestCleanIds (bad : List Nat)
    (f g : List QuorumPresentation) : List Nat :=
  (cleanPartyIds f g).filter
    (fun x => !(bad.contains x))

/-- Removing the compromised list costs at most
    its length: clean parties are bounded by
    honest clean parties plus `bad`. -/
theorem clean_le_honest_add_bad
    (bad : List Nat)
    (f g : List QuorumPresentation) :
    (cleanPartyIds f g).length
      ≤ (honestCleanIds bad f g).length
        + bad.length := by
  have hpart := length_filter_partition
    (cleanPartyIds f g) (fun x => bad.contains x)
  have hbadle :
      ((cleanPartyIds f g).filter
        (fun x => bad.contains x)).length
        ≤ bad.length := by
    apply nodup_subset_length_le
      (nodup_filter_of_nodup _
        (nodup_cleanPartyIds f g))
    intro x hx
    have hcontains := (List.mem_filter.mp hx).2
    show x ∈ bad
    exact List.contains_iff_mem.mp hcontains
  unfold honestCleanIds
  omega

/-- Byzantine quorum survival: with margin for
    both the equivocators and the compromised list,
    exclusion still leaves `k` honest clean
    parties. -/
theorem honest_clean_quorum_of_margin
    {k : Nat} {bad : List Nat}
    {f g : List QuorumPresentation}
    (hmargin : k + (equivocatorIds f g).length
        + bad.length
      ≤ distinctParties f) :
    k ≤ (honestCleanIds bad f g).length := by
  have hpart := equivocator_add_clean f g
  have hbad := clean_le_honest_add_bad bad f g
  omega

/-- Concretely: the party-1 presentation listed
    twice has an empty accountability list against
    itself and keeps a clean quorum of 1. -/
theorem party_exclusion_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ equivocatorIds [p, p] [p, p] = []
      ∧ cleanQuorum 1 [p, p] [p, p] := by
  obtain ⟨p, hp, hverdict, hempty⟩ :=
    party_accountability_concrete
  refine ⟨p, hp, hverdict, hempty, ?_⟩
  apply clean_quorum_of_margin
  rw [hempty]
  simp only [List.length_nil, Nat.add_zero]
  exact hverdict.2.2
