import PartyIntersectionGate

/-! Phase 164: Party-equivocation gate — a split
majority verdict names its equivocator.

Phase 163 proved two strict-majority party-quorum
verdicts share a party id, but stopped there: the
common id might have lodged one commitment on one
side and a conflicting commitment on the other, and
nothing in the accounting said so. This phase names
that event and proves it is forced. A party id `x`
equivocates between families `f` and `g`
(`partyEquivocates f g x`) when some member of `f`
records a lodgement under `x` and some member of
`g` records a lodgement under `x` whose
`(base, hash)` pair differs.

Headline (`majority_conflict_equivocator`): if two
families pass `partyQuorumVerdict` at a
strict-majority threshold over one roster bound and
their committed base/hash disagree, then some party
id equivocates between them — conflicting majority
verdicts cannot be blamed on disjoint parties; the
intersection party itself lodged both sides.
Contrapositive (`majority_no_equivocation_agree`):
if no party id equivocates between the families,
the two verdicts agree on base and hash. Byzantine
form (`honest_conflict_equivocator`,
`honest_no_equivocation_agree`): under the Phase 163
bound `bad.length + roster.length < 2 * k`, a
conflict forces an equivocator outside `bad`, so if
no non-compromised id equivocates the verdicts
agree — safety rests exactly on the honest ids not
double-lodging, nothing else.

The no-equivocation hypothesis is not vacuous: a
verdict family never equivocates against itself
(`no_self_equivocation`), because every recorded
lodgement carries the family's one base/hash pair
(`entry_params_eq_of_verdict`). Equivocation is
symmetric (`partyEquivocates_symm`) and an
equivocator is a common party id
(`partyEquivocates_common`). Boundary: party id
plus tick plus base/hash is one exact lodgement, so
that much agreement across two presentations pins
roster, base and hash outright
(`same_tick_agreement_pins`) — what equivocation
withholds is precisely the roster pin, since a
common id at different ticks is not a shared
lodgement. Concretely (`party_equivocation_concrete`)
the party-1 presentation listed twice passes the
quorum-1 verdict and equivocates against itself
under no party id.

Honest scope: an equivocating party *id in the
record* is not thereby a proved dishonest real
party — one real party can use several ids, several
can share one, and a base/hash change across ticks
may be an honest update; the theorem proves only
that a majority conflict cannot exist in the record
without some id having lodged both sides. Real
lodgement, uncontrolled parties/clock, no
off-record commitment, independent intermediaries,
complete lodged lists, collision-resistant hashes,
a real frontier baseline, and all Phase 130-163 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still synthetic,
not a frontier LLM, and no lower-cost or superiority
claim is made.
-/

/-- Party id `x` equivocates between two families
    when it lodged under both with different
    `(base, hash)` pairs. -/
def partyEquivocates
    (f g : List QuorumPresentation) (x : Nat) :
    Prop :=
  ∃ q ∈ f, ∃ c ∈ q.record,
    ∃ r ∈ g, ∃ d ∈ r.record,
      c.1 = x ∧ d.1 = x ∧ c.2.2 ≠ d.2.2

/-- Every lodgement recorded by a member of a
    verdict family carries that family's one
    committed base and hash. -/
theorem entry_params_eq_of_verdict
    {k : Nat} {f : List QuorumPresentation}
    {p q : QuorumPresentation}
    {c : Nat × Nat × Nat × Nat}
    (h : partyQuorumVerdict k f)
    (hp : p ∈ f) (hq : q ∈ f) (hc : c ∈ q.record) :
    c.2.2.1 = p.committedBase
    ∧ c.2.2.2 = p.committedHash := by
  have hparams := (q.verdict.2.2.2 c hc).2
  obtain ⟨-, hbase, hhash⟩ := h.2.1 p hp q hq
  exact ⟨hparams.1.trans hbase.symm,
    hparams.2.trans hhash.symm⟩

/-- Equivocation is symmetric in the two
    families. -/
theorem partyEquivocates_symm
    {f g : List QuorumPresentation} {x : Nat}
    (h : partyEquivocates f g x) :
    partyEquivocates g f x := by
  obtain ⟨q, hq, c, hc, r, hr, d, hd,
    hcx, hdx, hne⟩ := h
  exact ⟨r, hr, d, hd, q, hq, c, hc,
    hdx, hcx, fun he => hne he.symm⟩

/-- An equivocator is a party id lodged in both
    families. -/
theorem partyEquivocates_common
    {f g : List QuorumPresentation} {x : Nat}
    (h : partyEquivocates f g x) :
    x ∈ partyIds f ∧ x ∈ partyIds g := by
  obtain ⟨q, hq, c, hc, r, hr, d, hd,
    hcx, hdx, -⟩ := h
  exact ⟨mem_partyIds.mpr ⟨q, hq, c, hc, hcx⟩,
    mem_partyIds.mpr ⟨r, hr, d, hd, hdx⟩⟩

/-- A verdict family never equivocates against
    itself: every recorded lodgement carries the
    same base/hash pair, so the no-equivocation
    hypothesis is satisfiable, not vacuous. -/
theorem no_self_equivocation
    {k : Nat} {f : List QuorumPresentation}
    (h : partyQuorumVerdict k f) (x : Nat) :
    ¬ partyEquivocates f f x := by
  rintro ⟨q, hq, c, hc, r, hr, d, hd, -, -, hne⟩
  apply hne
  have hcparams :=
    entry_params_eq_of_verdict h hq hq hc
  have hdparams :=
    entry_params_eq_of_verdict h hq hr hd
  exact Prod.ext (hcparams.1.trans hdparams.1.symm)
    (hcparams.2.trans hdparams.2.symm)

/-- A common party id between two verdict families
    whose committed base/hash disagree has lodged
    both sides: it equivocates. -/
theorem equivocates_of_common_of_params_ne
    {k : Nat} {f g : List QuorumPresentation}
    {p q : QuorumPresentation} {x : Nat}
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hp : p ∈ f) (hq : q ∈ g)
    (hxf : x ∈ partyIds f) (hxg : x ∈ partyIds g)
    (hne : ¬ (p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)) :
    partyEquivocates f g x := by
  obtain ⟨a, ha, c, hc, hcx⟩ := mem_partyIds.mp hxf
  obtain ⟨b, hb, d, hd, hdx⟩ := mem_partyIds.mp hxg
  have hcparams :=
    entry_params_eq_of_verdict hf hp ha hc
  have hdparams :=
    entry_params_eq_of_verdict hg hq hb hd
  refine ⟨a, ha, c, hc, b, hb, d, hd, hcx, hdx, ?_⟩
  intro hpair
  apply hne
  constructor
  · exact hcparams.1.symm.trans
      ((congrArg Prod.fst hpair).trans hdparams.1)
  · exact hcparams.2.symm.trans
      ((congrArg Prod.snd hpair).trans hdparams.2)

/-- Headline: conflicting strict-majority verdicts
    force an equivocator. If the committed
    base/hash of two majority verdict families
    disagree, some party id lodged both sides. -/
theorem majority_conflict_equivocator
    {roster : List Nat} {k : Nat}
    {f g : List QuorumPresentation}
    {p q : QuorumPresentation}
    (hrosterf : ∀ a ∈ f, ∀ c ∈ a.record,
      c.1 ∈ roster)
    (hrosterg : ∀ a ∈ g, ∀ c ∈ a.record,
      c.1 ∈ roster)
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hmaj : roster.length < 2 * k)
    (hp : p ∈ f) (hq : q ∈ g)
    (hne : ¬ (p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)) :
    ∃ x, partyEquivocates f g x := by
  obtain ⟨x, hxf, hxg⟩ :=
    partyQuorum_intersect_of_majority
      hrosterf hrosterg hf.2.2 hg.2.2 hmaj
  exact ⟨x, equivocates_of_common_of_params_ne
    hf hg hp hq hxf hxg hne⟩

/-- Contrapositive: strict-majority verdicts
    between which no party id equivocates agree
    on committed base and hash. -/
theorem majority_no_equivocation_agree
    {roster : List Nat} {k : Nat}
    {f g : List QuorumPresentation}
    {p q : QuorumPresentation}
    (hrosterf : ∀ a ∈ f, ∀ c ∈ a.record,
      c.1 ∈ roster)
    (hrosterg : ∀ a ∈ g, ∀ c ∈ a.record,
      c.1 ∈ roster)
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hmaj : roster.length < 2 * k)
    (hp : p ∈ f) (hq : q ∈ g)
    (hno : ∀ x, ¬ partyEquivocates f g x) :
    p.committedBase = q.committedBase
    ∧ p.committedHash = q.committedHash :=
  Classical.byContradiction (fun hne => by
    obtain ⟨x, hx⟩ := majority_conflict_equivocator
      hrosterf hrosterg hf hg hmaj hp hq hne
    exact hno x hx)

/-- Byzantine form: under
    `bad.length + roster.length < 2 * k`, a
    conflict between verdicts forces an
    equivocator outside the compromised list. -/
theorem honest_conflict_equivocator
    {roster bad : List Nat} {k : Nat}
    {f g : List QuorumPresentation}
    {p q : QuorumPresentation}
    (hrosterf : ∀ a ∈ f, ∀ c ∈ a.record,
      c.1 ∈ roster)
    (hrosterg : ∀ a ∈ g, ∀ c ∈ a.record,
      c.1 ∈ roster)
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hbad : bad.length + roster.length < 2 * k)
    (hp : p ∈ f) (hq : q ∈ g)
    (hne : ¬ (p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)) :
    ∃ x, x ∉ bad ∧ partyEquivocates f g x := by
  obtain ⟨x, hxf, hxg, hxbad⟩ :=
    partyQuorum_honest_common
      hrosterf hrosterg hf.2.2 hg.2.2 hbad
  exact ⟨x, hxbad,
    equivocates_of_common_of_params_ne
      hf hg hp hq hxf hxg hne⟩

/-- Byzantine safety: if no non-compromised party
    id equivocates between the families, the two
    verdicts agree on base and hash. -/
theorem honest_no_equivocation_agree
    {roster bad : List Nat} {k : Nat}
    {f g : List QuorumPresentation}
    {p q : QuorumPresentation}
    (hrosterf : ∀ a ∈ f, ∀ c ∈ a.record,
      c.1 ∈ roster)
    (hrosterg : ∀ a ∈ g, ∀ c ∈ a.record,
      c.1 ∈ roster)
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hbad : bad.length + roster.length < 2 * k)
    (hp : p ∈ f) (hq : q ∈ g)
    (hno : ∀ x, x ∉ bad
      → ¬ partyEquivocates f g x) :
    p.committedBase = q.committedBase
    ∧ p.committedHash = q.committedHash :=
  Classical.byContradiction (fun hne => by
    obtain ⟨x, hxbad, hx⟩ :=
      honest_conflict_equivocator
        hrosterf hrosterg hf hg hbad hp hq hne
    exact hno x hxbad hx)

/-- Boundary: same party id, same tick and same
    base/hash across two presentations is one
    exact shared lodgement, and that pins roster,
    base and hash outright. A common id at
    different ticks — the equivocation case —
    pins none of these by itself. -/
theorem same_tick_agreement_pins
    {p q : QuorumPresentation}
    {c d : Nat × Nat × Nat × Nat}
    (hc : c ∈ p.record) (hd : d ∈ q.record)
    (hparty : c.1 = d.1) (htick : c.2.1 = d.2.1)
    (hparams : c.2.2 = d.2.2) :
    p.roster = q.roster
    ∧ p.committedBase = q.committedBase
    ∧ p.committedHash = q.committedHash := by
  have hcd : c = d := by
    obtain ⟨a, b, e, i⟩ := c
    obtain ⟨a', b', e', i'⟩ := d
    simp only [] at hparty htick hparams
    obtain ⟨he, hi⟩ := Prod.mk.injEq .. |>.mp hparams
    simp [hparty, htick, he, hi]
  exact overlap_eq ⟨c, hc, hcd ▸ hd⟩

/-- Concretely: the party-1 presentation listed
    twice passes the quorum-1 verdict and
    equivocates against itself under no party
    id. -/
theorem party_equivocation_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ ∀ x, ¬ partyEquivocates [p, p] [p, p] x := by
  obtain ⟨p, hp, hverdict, -, -⟩ :=
    party_quorum_concrete
  exact ⟨p, hp, hverdict,
    fun x => no_self_equivocation hverdict x⟩
