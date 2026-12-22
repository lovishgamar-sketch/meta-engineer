import PartyEquivocationGate

/-! Phase 165: Party-accountability gate — the
equivocator is computable, not just existential.

Phase 164 proved conflicting strict-majority verdicts
force *some* party id to have lodged both sides, but
only as an existence statement: an auditor holding the
two families still had no named, checkable list of who
equivocated. This phase makes accountability concrete.
`equivocatesBool f g x` is a decidable boolean scan of
the two union records, proved exactly equivalent to
Phase 164's proposition (`equivocatesBool_iff`), which
also yields a `Decidable (partyEquivocates f g x)`
instance. `equivocatorIds f g` filters the deduplicated
party ids of `f` by that scan, and membership is exact:
`x ∈ equivocatorIds f g ↔ partyEquivocates f g x`
(`mem_equivocatorIds`) — no equivocator is missed and
none is falsely listed. The list is duplicate-free
(`nodup_equivocatorIds`), every listed id lodged in
both families (`equivocatorIds_common`), and its length
is bounded by each side's distinct party count
(`length_equivocatorIds_le`), so replay volume cannot
inflate the accountability list. Emptiness is exact
too: `equivocatorIds f g = []` iff no id equivocates
(`equivocatorIds_eq_nil_iff`).

Headline (`majority_conflict_equivocatorIds`): under
Phase 164's strict-majority hypotheses, conflicting
verdicts make the computed list nonempty, and every
id on it genuinely equivocates. Byzantine form
(`honest_conflict_equivocatorIds`): under
`bad.length + roster.length < 2 * k` some listed id
lies outside `bad`. Membership is symmetric
(`mem_equivocatorIds_symm`), so swapping the families
changes at most the list's order, never who is named.
Concretely (`party_accountability_concrete`) the
party-1 presentation listed twice has an empty
equivocator list against itself.

Honest scope: the computed list names party *ids in
the record*, not proved dishonest real parties — ids
can be shared or multiplied, and a base/hash change
across ticks may be an honest update. Real lodgement,
uncontrolled parties/clock, no off-record commitment,
independent intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier baseline,
and all Phase 130-164 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold. The v1
proposer is still synthetic, not a frontier LLM, and
no lower-cost or superiority claim is made.
-/

/-- Decidable scan: does party id `x` appear in both
    families' union records with different
    `(base, hash)` pairs? -/
def equivocatesBool
    (f g : List QuorumPresentation) (x : Nat) :
    Bool :=
  (f.flatMap (fun q => q.record)).any (fun c =>
    (g.flatMap (fun q => q.record)).any (fun d =>
      decide (c.1 = x ∧ d.1 = x ∧ c.2.2 ≠ d.2.2)))

/-- The boolean scan is exact: it fires iff `x`
    equivocates in Phase 164's sense. -/
theorem equivocatesBool_iff
    {f g : List QuorumPresentation} {x : Nat} :
    equivocatesBool f g x = true
      ↔ partyEquivocates f g x := by
  simp only [equivocatesBool, List.any_eq_true,
    List.mem_flatMap, decide_eq_true_eq,
    partyEquivocates]
  constructor
  · rintro ⟨c, ⟨q, hq, hc⟩, d, ⟨r, hr, hd⟩,
      hcx, hdx, hne⟩
    exact ⟨q, hq, c, hc, r, hr, d, hd, hcx, hdx, hne⟩
  · rintro ⟨q, hq, c, hc, r, hr, d, hd,
      hcx, hdx, hne⟩
    exact ⟨c, ⟨q, hq, hc⟩, d, ⟨r, hr, hd⟩,
      hcx, hdx, hne⟩

/-- Equivocation is decidable by the scan. -/
instance decidablePartyEquivocates
    (f g : List QuorumPresentation) (x : Nat) :
    Decidable (partyEquivocates f g x) :=
  decidable_of_iff (equivocatesBool f g x = true)
    equivocatesBool_iff

/-- The computed accountability list: every party id
    of `f` that equivocates against `g`, once. -/
def equivocatorIds
    (f g : List QuorumPresentation) : List Nat :=
  (partyIds f).filter (equivocatesBool f g)

/-- Membership is exact: listed iff equivocating —
    nobody missed, nobody falsely named. -/
theorem mem_equivocatorIds
    {f g : List QuorumPresentation} {x : Nat} :
    x ∈ equivocatorIds f g
      ↔ partyEquivocates f g x := by
  simp only [equivocatorIds, List.mem_filter]
  constructor
  · rintro ⟨-, hbool⟩
    exact equivocatesBool_iff.mp hbool
  · intro h
    exact ⟨(partyEquivocates_common h).1,
      equivocatesBool_iff.mpr h⟩

/-- The accountability list has no repeats, however
    often an equivocator's lodgements are replayed. -/
theorem nodup_equivocatorIds
    (f g : List QuorumPresentation) :
    (equivocatorIds f g).Nodup :=
  nodup_filter_of_nodup _ (nodup_partyIds f)

/-- Every listed id lodged in both families. -/
theorem equivocatorIds_common
    {f g : List QuorumPresentation} {x : Nat}
    (hx : x ∈ equivocatorIds f g) :
    x ∈ partyIds f ∧ x ∈ partyIds g :=
  partyEquivocates_common (mem_equivocatorIds.mp hx)

/-- The list is no longer than either side's
    distinct party count. -/
theorem length_equivocatorIds_le
    (f g : List QuorumPresentation) :
    (equivocatorIds f g).length ≤ distinctParties f
    ∧ (equivocatorIds f g).length
      ≤ distinctParties g := by
  constructor
  · rw [← length_partyIds f]
    exact nodup_subset_length_le
      (nodup_equivocatorIds f g)
      (fun x hx => (equivocatorIds_common hx).1)
  · rw [← length_partyIds g]
    exact nodup_subset_length_le
      (nodup_equivocatorIds f g)
      (fun x hx => (equivocatorIds_common hx).2)

/-- The computed list is empty iff no party id
    equivocates between the families. -/
theorem equivocatorIds_eq_nil_iff
    {f g : List QuorumPresentation} :
    equivocatorIds f g = []
      ↔ ∀ x, ¬ partyEquivocates f g x := by
  constructor
  · intro h x hx
    have : x ∈ equivocatorIds f g :=
      mem_equivocatorIds.mpr hx
    rw [h] at this
    exact List.not_mem_nil this
  · intro h
    cases heq : equivocatorIds f g with
    | nil => rfl
    | cons y ys =>
        exact absurd
          (mem_equivocatorIds.mp (heq ▸ (List.mem_cons_self : y ∈ y :: ys)))
          (h y)

/-- Swapping the families names exactly the same
    ids; at most the order can differ. -/
theorem mem_equivocatorIds_symm
    {f g : List QuorumPresentation} {x : Nat} :
    x ∈ equivocatorIds f g
      ↔ x ∈ equivocatorIds g f := by
  rw [mem_equivocatorIds, mem_equivocatorIds]
  exact ⟨partyEquivocates_symm, partyEquivocates_symm⟩

/-- Headline: conflicting strict-majority verdicts
    make the computed accountability list nonempty,
    and every listed id genuinely equivocates. -/
theorem majority_conflict_equivocatorIds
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
    equivocatorIds f g ≠ []
    ∧ ∀ x ∈ equivocatorIds f g,
        partyEquivocates f g x := by
  obtain ⟨x, hx⟩ := majority_conflict_equivocator
    hrosterf hrosterg hf hg hmaj hp hq hne
  refine ⟨?_, fun y hy => mem_equivocatorIds.mp hy⟩
  intro hempty
  have hxmem : x ∈ equivocatorIds f g :=
    mem_equivocatorIds.mpr hx
  rw [hempty] at hxmem
  exact List.not_mem_nil hxmem

/-- Byzantine form: under
    `bad.length + roster.length < 2 * k`, a conflict
    puts some id outside `bad` on the computed
    accountability list. -/
theorem honest_conflict_equivocatorIds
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
    ∃ x ∈ equivocatorIds f g, x ∉ bad := by
  obtain ⟨x, hxbad, hx⟩ := honest_conflict_equivocator
    hrosterf hrosterg hf hg hbad hp hq hne
  exact ⟨x, mem_equivocatorIds.mpr hx, hxbad⟩

/-- Concretely: the party-1 presentation listed
    twice has an empty accountability list against
    itself, and passes the quorum-1 verdict. -/
theorem party_accountability_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ equivocatorIds [p, p] [p, p] = [] := by
  obtain ⟨p, hp, hverdict, hno⟩ :=
    party_equivocation_concrete
  exact ⟨p, hp, hverdict,
    equivocatorIds_eq_nil_iff.mpr hno⟩
