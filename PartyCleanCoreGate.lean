import PartyExclusionGate

/-! Phase 167: Party clean-core gate — exclusion
against two rival verdicts at once.

Phase 166 priced excluding the equivocators against
one rival family `g`: the clean parties of `f`
partition its distinct party count with the
equivocators, so a margin of the equivocator count
keeps a clean quorum alive. A real auditor rarely
faces one rival verdict; conflicting verdicts arrive
in pairs. This phase excludes against two rivals
`g` and `h` simultaneously. `cleanCoreIds f g h`
is the clean list against `g` filtered again for
non-equivocation against `h`, with exact membership
(`mem_cleanCoreIds`): lodged in `f` and equivocating
against neither rival. The core sits inside each
single-rival clean list (`cleanCore_subset_left`,
`cleanCore_subset_right`) and swapping the rivals
names the same ids (`mem_cleanCoreIds_swap`).

The price is at most additive, never worse
(`distinct_le_cleanCore_add`): `f`'s distinct party
count is bounded by the clean core plus the two
equivocator counts, so a margin covering both
counts keeps a clean-core quorum alive
(`cleanCore_quorum_of_margin`, and read off a
verdict in `cleanCore_quorum_of_verdict_margin`).
Double-counted equivocators — ids that equivocated
against both rivals — only make the true price
lower; the bound never understates the core. A core
party lodged in both rivals pins agreement with
both (`common_cleanCore_agree_both`), and under a
genuine conflict with `g` no core party lodged in
`g` (`conflict_cleanCore_disjoint`). The Byzantine
form adds a compromised list `bad` to the margin
(`honest_cleanCore_quorum_of_margin`). Concretely
(`party_clean_core_concrete`) the party-1
presentation listed twice keeps a clean core of 1
against itself twice over.

Honest scope: "clean core" means only "not shown
equivocating against either of these two records" —
off-record equivocation, or equivocation against a
third family, still counts as clean here, and ids
can be shared or multiplied. Exclusion is proved at
the party-id count level; no real stake is slashed
and no party is proved dishonest. Real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-166 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority
claim is made.
-/

/-- The clean core of `f` against two rival
    families `g` and `h`: party ids of `f` that
    equivocate against neither. -/
def cleanCoreIds
    (f g h : List QuorumPresentation) : List Nat :=
  (cleanPartyIds f g).filter
    (fun x => !equivocatesBool f h x)

/-- Membership is exact: in the core iff lodged
    in `f` and equivocating against neither
    rival. -/
theorem mem_cleanCoreIds
    {f g h : List QuorumPresentation} {x : Nat} :
    x ∈ cleanCoreIds f g h
      ↔ x ∈ partyIds f
        ∧ ¬ partyEquivocates f g x
        ∧ ¬ partyEquivocates f h x := by
  simp only [cleanCoreIds, List.mem_filter]
  constructor
  · rintro ⟨hxclean, hbool⟩
    obtain ⟨hxf, hnog⟩ := mem_cleanPartyIds.mp hxclean
    refine ⟨hxf, hnog, fun hev =>
      by rw [equivocatesBool_iff.mpr hev] at hbool
         exact Bool.noConfusion hbool⟩
  · rintro ⟨hxf, hnog, hnoh⟩
    refine ⟨mem_cleanPartyIds.mpr ⟨hxf, hnog⟩, ?_⟩
    cases hb : equivocatesBool f h x with
    | false => rfl
    | true =>
        exact absurd (equivocatesBool_iff.mp hb) hnoh

/-- The clean core has no repeats, however often
    lodgements are replayed. -/
theorem nodup_cleanCoreIds
    (f g h : List QuorumPresentation) :
    (cleanCoreIds f g h).Nodup :=
  nodup_filter_of_nodup _ (nodup_cleanPartyIds f g)

/-- The core sits inside the clean list against
    the first rival. -/
theorem cleanCore_subset_left
    {f g h : List QuorumPresentation} {x : Nat}
    (hx : x ∈ cleanCoreIds f g h) :
    x ∈ cleanPartyIds f g := by
  obtain ⟨hxf, hnog, -⟩ := mem_cleanCoreIds.mp hx
  exact mem_cleanPartyIds.mpr ⟨hxf, hnog⟩

/-- The core also sits inside the clean list
    against the second rival. -/
theorem cleanCore_subset_right
    {f g h : List QuorumPresentation} {x : Nat}
    (hx : x ∈ cleanCoreIds f g h) :
    x ∈ cleanPartyIds f h := by
  obtain ⟨hxf, -, hnoh⟩ := mem_cleanCoreIds.mp hx
  exact mem_cleanPartyIds.mpr ⟨hxf, hnoh⟩

/-- Swapping the two rivals names exactly the
    same core ids; at most the order can
    differ. -/
theorem mem_cleanCoreIds_swap
    {f g h : List QuorumPresentation} {x : Nat} :
    x ∈ cleanCoreIds f g h
      ↔ x ∈ cleanCoreIds f h g := by
  rw [mem_cleanCoreIds, mem_cleanCoreIds]
  constructor
  · rintro ⟨hxf, hnog, hnoh⟩
    exact ⟨hxf, hnoh, hnog⟩
  · rintro ⟨hxf, hnoh, hnog⟩
    exact ⟨hxf, hnog, hnoh⟩

/-- The price of double exclusion is at most
    additive: distinct parties are bounded by
    the clean core plus both equivocator
    counts. -/
theorem distinct_le_cleanCore_add
    (f g h : List QuorumPresentation) :
    distinctParties f
      ≤ (cleanCoreIds f g h).length
        + (equivocatorIds f g).length
        + (equivocatorIds f h).length := by
  have hpart1 := equivocator_add_clean f g
  have hpart2 := length_filter_partition
    (cleanPartyIds f g) (equivocatesBool f h)
  have hsub :
      ((cleanPartyIds f g).filter
        (equivocatesBool f h)).length
        ≤ (equivocatorIds f h).length := by
    apply nodup_subset_length_le
      (nodup_filter_of_nodup _
        (nodup_cleanPartyIds f g))
    intro x hx
    exact mem_equivocatorIds.mpr
      (equivocatesBool_iff.mp
        (List.mem_filter.mp hx).2)
  unfold cleanCoreIds
  omega

/-- Quorum survival against two rivals: a margin
    covering both equivocator counts leaves a
    clean-core quorum of size `k`. -/
theorem cleanCore_quorum_of_margin
    {k : Nat} {f g h : List QuorumPresentation}
    (hmargin : k + (equivocatorIds f g).length
        + (equivocatorIds f h).length
      ≤ distinctParties f) :
    k ≤ (cleanCoreIds f g h).length := by
  have hbound := distinct_le_cleanCore_add f g h
  omega

/-- The same survival read off a verdict: a
    party-quorum verdict at threshold
    `k + both equivocator counts` leaves a
    clean-core `k`-quorum after exclusion. -/
theorem cleanCore_quorum_of_verdict_margin
    {k : Nat} {f g h : List QuorumPresentation}
    (hf : partyQuorumVerdict
      (k + (equivocatorIds f g).length
        + (equivocatorIds f h).length) f) :
    k ≤ (cleanCoreIds f g h).length :=
  cleanCore_quorum_of_margin hf.2.2

/-- A core party lodged in both rivals pins
    agreement with both: all three verdicts
    share committed base and hash. -/
theorem common_cleanCore_agree_both
    {k : Nat} {f g h : List QuorumPresentation}
    {p q r : QuorumPresentation} {x : Nat}
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hh : partyQuorumVerdict k h)
    (hp : p ∈ f) (hq : q ∈ g) (hr : r ∈ h)
    (hxcore : x ∈ cleanCoreIds f g h)
    (hxg : x ∈ partyIds g)
    (hxh : x ∈ partyIds h) :
    (p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)
    ∧ (p.committedBase = r.committedBase
      ∧ p.committedHash = r.committedHash) :=
  ⟨common_clean_agree hf hg hp hq
      (cleanCore_subset_left hxcore) hxg,
   common_clean_agree hf hh hp hr
      (cleanCore_subset_right hxcore) hxh⟩

/-- Contrapositive: under a genuine conflict
    with `g`, no clean-core party of `f` lodged
    in `g` — the overlap is equivocators
    only. -/
theorem conflict_cleanCore_disjoint
    {k : Nat} {f g h : List QuorumPresentation}
    {p q : QuorumPresentation}
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hp : p ∈ f) (hq : q ∈ g)
    (hne : ¬ (p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)) :
    ∀ x ∈ cleanCoreIds f g h, x ∉ partyIds g :=
  fun x hx =>
    conflict_clean_disjoint hf hg hp hq hne x
      (cleanCore_subset_left hx)

/-- Honest clean-core parties: core ids outside
    a compromised list `bad`. -/
def honestCleanCoreIds (bad : List Nat)
    (f g h : List QuorumPresentation) : List Nat :=
  (cleanCoreIds f g h).filter
    (fun x => !(bad.contains x))

/-- Removing the compromised list costs at most
    its length: the core is bounded by honest
    core parties plus `bad`. -/
theorem cleanCore_le_honest_add_bad
    (bad : List Nat)
    (f g h : List QuorumPresentation) :
    (cleanCoreIds f g h).length
      ≤ (honestCleanCoreIds bad f g h).length
        + bad.length := by
  have hpart := length_filter_partition
    (cleanCoreIds f g h) (fun x => bad.contains x)
  have hbadle :
      ((cleanCoreIds f g h).filter
        (fun x => bad.contains x)).length
        ≤ bad.length := by
    apply nodup_subset_length_le
      (nodup_filter_of_nodup _
        (nodup_cleanCoreIds f g h))
    intro x hx
    have hcontains := (List.mem_filter.mp hx).2
    show x ∈ bad
    exact List.contains_iff_mem.mp hcontains
  unfold honestCleanCoreIds
  omega

/-- Byzantine quorum survival against two
    rivals: margin for both equivocator counts
    and the compromised list still leaves `k`
    honest clean-core parties. -/
theorem honest_cleanCore_quorum_of_margin
    {k : Nat} {bad : List Nat}
    {f g h : List QuorumPresentation}
    (hmargin : k + (equivocatorIds f g).length
        + (equivocatorIds f h).length
        + bad.length
      ≤ distinctParties f) :
    k ≤ (honestCleanCoreIds bad f g h).length := by
  have hbound := distinct_le_cleanCore_add f g h
  have hbad := cleanCore_le_honest_add_bad bad f g h
  omega

/-- Concretely: the party-1 presentation listed
    twice keeps a clean core of 1 against itself
    twice over, with empty accountability
    lists. -/
theorem party_clean_core_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ equivocatorIds [p, p] [p, p] = []
      ∧ 1 ≤ (cleanCoreIds [p, p] [p, p] [p, p]).length := by
  obtain ⟨p, hp, hverdict, hempty, -⟩ :=
    party_exclusion_concrete
  refine ⟨p, hp, hverdict, hempty, ?_⟩
  apply cleanCore_quorum_of_margin
  rw [hempty]
  simp only [List.length_nil, Nat.add_zero]
  exact hverdict.2.2
