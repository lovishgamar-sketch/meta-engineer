import PartyCleanCoreGate

/-! Phase 168: Party multi-core gate — exclusion
against a whole list of rival verdicts at once.

Phase 167 excluded equivocators against two rival
families `g` and `h`. A real auditor faces however
many conflicting verdicts arrive, not a fixed pair.
This phase generalises to an arbitrary list
`rivals` of rival families: `cleanCoreAllIds f
rivals` folds exclusion over the list, starting
from all of `f`'s party ids and filtering out the
equivocators against each rival in turn, with
exact membership (`mem_cleanCoreAllIds`): lodged
in `f` and equivocating against no listed rival.
With no rivals the core is every distinct party
(`cleanCoreAllIds_nil_length`); adding rivals only
shrinks it (`cleanCoreAll_length_antitone`), and
it sits inside each single-rival clean list and
each two-rival clean core
(`cleanCoreAll_subset_clean`, `cleanCoreAll_subset_core`).

The price is at most additive over the whole list,
never worse (`distinct_le_cleanCoreAll_add`):
`f`'s distinct party count is bounded by the
multi-core plus `equivocatorTotal`, the sum of the
per-rival equivocator counts, so a margin covering
that total keeps a multi-core quorum alive
(`cleanCoreAll_quorum_of_margin`, and read off a
verdict in `cleanCoreAll_quorum_of_verdict_margin`).
Ids equivocating against several rivals are counted
several times in the total, so the true price can
only be lower; the bound never understates the
core. A core party lodged in any listed rival pins
agreement with that rival
(`common_cleanCoreAll_agree`), and under a genuine
conflict with a listed rival no core party lodged
in it (`conflict_cleanCoreAll_disjoint`). The
Byzantine form adds a compromised list `bad` to
the margin (`honest_cleanCoreAll_quorum_of_margin`).
Concretely (`party_multi_core_concrete`) the
party-1 presentation listed twice keeps a
multi-core of 1 against itself three times over.

Honest scope: "multi-core" means only "not shown
equivocating against any of these listed records"
— off-record equivocation, or equivocation against
an unlisted family, still counts as clean here,
and ids can be shared or multiplied. Exclusion is
proved at the party-id count level; no real stake
is slashed and no party is proved dishonest. Real
lodgement, uncontrolled parties/clock, no
off-record commitment, independent intermediaries,
complete lodged lists, collision-resistant hashes,
a real frontier baseline, and all Phase 130-167
TCB remain benchmark TCB; `wideHash` is still a
toy polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made.
-/

/-- The clean core of `f` against every rival in
    `rivals`: party ids of `f` equivocating
    against none of them, by folding exclusion
    over the list. -/
def cleanCoreAllIds (f : List QuorumPresentation) :
    List (List QuorumPresentation) → List Nat
  | [] => partyIds f
  | g :: rest =>
      (cleanCoreAllIds f rest).filter
        (fun x => !equivocatesBool f g x)

/-- Total equivocator count over all rivals,
    counting an id once per rival it equivocated
    against: an upper bound on the exclusion
    price. -/
def equivocatorTotal (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) : Nat :=
  (rivals.map
    (fun g => (equivocatorIds f g).length)).sum

/-- Membership is exact: in the multi-core iff
    lodged in `f` and equivocating against no
    listed rival. -/
theorem mem_cleanCoreAllIds
    {f : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    {x : Nat} :
    x ∈ cleanCoreAllIds f rivals
      ↔ x ∈ partyIds f
        ∧ ∀ g ∈ rivals, ¬ partyEquivocates f g x := by
  induction rivals with
  | nil =>
      simp [cleanCoreAllIds]
  | cons g rest ih =>
      simp only [cleanCoreAllIds, List.mem_filter]
      rw [ih]
      constructor
      · rintro ⟨⟨hxf, hrest⟩, hbool⟩
        refine ⟨hxf, fun g' hg' => ?_⟩
        cases hg' with
        | head =>
            intro hev
            rw [equivocatesBool_iff.mpr hev] at hbool
            exact Bool.noConfusion hbool
        | tail _ hmem => exact hrest g' hmem
      · rintro ⟨hxf, hall⟩
        refine ⟨⟨hxf, fun g' hg' =>
          hall g' (List.mem_cons_of_mem g hg')⟩, ?_⟩
        cases hb : equivocatesBool f g x with
        | false => rfl
        | true =>
            exact absurd (equivocatesBool_iff.mp hb)
              (hall g List.mem_cons_self)

/-- The multi-core has no repeats, however often
    lodgements are replayed. -/
theorem nodup_cleanCoreAllIds
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    (cleanCoreAllIds f rivals).Nodup := by
  induction rivals with
  | nil => exact nodup_partyIds f
  | cons g rest ih =>
      exact nodup_filter_of_nodup _ ih

/-- With no rivals nothing is excluded: the core
    is every distinct party of `f`. -/
theorem cleanCoreAllIds_nil_length
    (f : List QuorumPresentation) :
    (cleanCoreAllIds f []).length
      = distinctParties f :=
  length_partyIds f

/-- The multi-core sits inside the clean list
    against any single listed rival. -/
theorem cleanCoreAll_subset_clean
    {f g : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    {x : Nat} (hg : g ∈ rivals)
    (hx : x ∈ cleanCoreAllIds f rivals) :
    x ∈ cleanPartyIds f g := by
  obtain ⟨hxf, hall⟩ := mem_cleanCoreAllIds.mp hx
  exact mem_cleanPartyIds.mpr ⟨hxf, hall g hg⟩

/-- The multi-core also sits inside the two-rival
    clean core of Phase 167 for any two listed
    rivals. -/
theorem cleanCoreAll_subset_core
    {f g h : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    {x : Nat} (hg : g ∈ rivals) (hh : h ∈ rivals)
    (hx : x ∈ cleanCoreAllIds f rivals) :
    x ∈ cleanCoreIds f g h := by
  obtain ⟨hxf, hall⟩ := mem_cleanCoreAllIds.mp hx
  exact mem_cleanCoreIds.mpr
    ⟨hxf, hall g hg, hall h hh⟩

/-- Adding rivals only shrinks the core: if every
    rival of `rivals` is also in `rivals'`, the
    core against `rivals'` is no larger. -/
theorem cleanCoreAll_length_antitone
    {f : List QuorumPresentation}
    {rivals rivals' : List (List QuorumPresentation)}
    (hsub : ∀ g ∈ rivals, g ∈ rivals') :
    (cleanCoreAllIds f rivals').length
      ≤ (cleanCoreAllIds f rivals).length := by
  apply nodup_subset_length_le
    (nodup_cleanCoreAllIds f rivals')
  intro x hx
  obtain ⟨hxf, hall⟩ := mem_cleanCoreAllIds.mp hx
  exact mem_cleanCoreAllIds.mpr
    ⟨hxf, fun g hg => hall g (hsub g hg)⟩

/-- The price of excluding against the whole list
    is at most additive: distinct parties are
    bounded by the multi-core plus the total
    equivocator count over all rivals. -/
theorem distinct_le_cleanCoreAll_add
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    distinctParties f
      ≤ (cleanCoreAllIds f rivals).length
        + equivocatorTotal f rivals := by
  induction rivals with
  | nil =>
      simp [cleanCoreAllIds, equivocatorTotal,
        length_partyIds]
  | cons g rest ih =>
      have hpart := length_filter_partition
        (cleanCoreAllIds f rest) (equivocatesBool f g)
      have hsub :
          ((cleanCoreAllIds f rest).filter
            (equivocatesBool f g)).length
            ≤ (equivocatorIds f g).length := by
        apply nodup_subset_length_le
          (nodup_filter_of_nodup _
            (nodup_cleanCoreAllIds f rest))
        intro x hx
        exact mem_equivocatorIds.mpr
          (equivocatesBool_iff.mp
            (List.mem_filter.mp hx).2)
      have htotal : equivocatorTotal f (g :: rest)
          = (equivocatorIds f g).length
            + equivocatorTotal f rest := rfl
      show distinctParties f
        ≤ ((cleanCoreAllIds f rest).filter
            (fun x => !equivocatesBool f g x)).length
          + equivocatorTotal f (g :: rest)
      omega

/-- Quorum survival against the whole list: a
    margin covering the total equivocator count
    leaves a multi-core quorum of size `k`. -/
theorem cleanCoreAll_quorum_of_margin
    {k : Nat} {f : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hmargin : k + equivocatorTotal f rivals
      ≤ distinctParties f) :
    k ≤ (cleanCoreAllIds f rivals).length := by
  have hbound := distinct_le_cleanCoreAll_add f rivals
  omega

/-- The same survival read off a verdict: a
    party-quorum verdict at threshold
    `k + total equivocator count` leaves a
    multi-core `k`-quorum after exclusion. -/
theorem cleanCoreAll_quorum_of_verdict_margin
    {k : Nat} {f : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hf : partyQuorumVerdict
      (k + equivocatorTotal f rivals) f) :
    k ≤ (cleanCoreAllIds f rivals).length :=
  cleanCoreAll_quorum_of_margin hf.2.2

/-- A multi-core party lodged in any listed rival
    pins agreement with that rival: the verdicts
    share committed base and hash. -/
theorem common_cleanCoreAll_agree
    {k : Nat} {f g : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    {p q : QuorumPresentation} {x : Nat}
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hp : p ∈ f) (hq : q ∈ g)
    (hgr : g ∈ rivals)
    (hxcore : x ∈ cleanCoreAllIds f rivals)
    (hxg : x ∈ partyIds g) :
    p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash :=
  common_clean_agree hf hg hp hq
    (cleanCoreAll_subset_clean hgr hxcore) hxg

/-- Contrapositive: under a genuine conflict with
    a listed rival, no multi-core party of `f`
    lodged in it — the overlap is equivocators
    only. -/
theorem conflict_cleanCoreAll_disjoint
    {k : Nat} {f g : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    {p q : QuorumPresentation}
    (hf : partyQuorumVerdict k f)
    (hg : partyQuorumVerdict k g)
    (hp : p ∈ f) (hq : q ∈ g)
    (hgr : g ∈ rivals)
    (hne : ¬ (p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)) :
    ∀ x ∈ cleanCoreAllIds f rivals,
      x ∉ partyIds g :=
  fun x hx =>
    conflict_clean_disjoint hf hg hp hq hne x
      (cleanCoreAll_subset_clean hgr hx)

/-- Honest multi-core parties: multi-core ids
    outside a compromised list `bad`. -/
def honestCleanCoreAllIds (bad : List Nat)
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    List Nat :=
  (cleanCoreAllIds f rivals).filter
    (fun x => !(bad.contains x))

/-- Removing the compromised list costs at most
    its length: the multi-core is bounded by
    honest multi-core parties plus `bad`. -/
theorem cleanCoreAll_le_honest_add_bad
    (bad : List Nat) (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    (cleanCoreAllIds f rivals).length
      ≤ (honestCleanCoreAllIds bad f rivals).length
        + bad.length := by
  have hpart := length_filter_partition
    (cleanCoreAllIds f rivals)
    (fun x => bad.contains x)
  have hbadle :
      ((cleanCoreAllIds f rivals).filter
        (fun x => bad.contains x)).length
        ≤ bad.length := by
    apply nodup_subset_length_le
      (nodup_filter_of_nodup _
        (nodup_cleanCoreAllIds f rivals))
    intro x hx
    have hcontains := (List.mem_filter.mp hx).2
    show x ∈ bad
    exact List.contains_iff_mem.mp hcontains
  unfold honestCleanCoreAllIds
  omega

/-- Byzantine quorum survival against the whole
    list: margin for the total equivocator count
    and the compromised list still leaves `k`
    honest multi-core parties. -/
theorem honest_cleanCoreAll_quorum_of_margin
    {k : Nat} {bad : List Nat}
    {f : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hmargin : k + equivocatorTotal f rivals
        + bad.length
      ≤ distinctParties f) :
    k ≤ (honestCleanCoreAllIds bad f rivals).length := by
  have hbound := distinct_le_cleanCoreAll_add f rivals
  have hbad :=
    cleanCoreAll_le_honest_add_bad bad f rivals
  omega

/-- Concretely: the party-1 presentation listed
    twice keeps a multi-core of 1 against itself
    three times over, with empty accountability
    lists. -/
theorem party_multi_core_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ equivocatorIds [p, p] [p, p] = []
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hempty, -⟩ :=
    party_clean_core_concrete
  refine ⟨p, hp, hverdict, hempty, ?_⟩
  apply cleanCoreAll_quorum_of_margin
  simp [equivocatorTotal, hempty]
  exact hverdict.2.2
