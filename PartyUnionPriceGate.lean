import PartyRivalSetGate

/-! Phase 170: Party union-price gate — the exact
exclusion price, deduplicated.

Phase 168 bounded the exclusion price by
`equivocatorTotal`, the sum of per-rival
equivocator counts, and Phase 169 proved that
bound is not tight under replay: listing a rival
twice inflates the total while the core does not
move. This phase replaces the loose bound with
the exact price. `unionEquivocatorIds f rivals`
is the deduplicated list of party ids of `f`
equivocating against at least one listed rival,
with exact membership
(`mem_unionEquivocatorIds`) and no repeats
(`nodup_unionEquivocatorIds`).

The headline is an exact partition, not a bound
(`distinct_eq_cleanCoreAll_add_union`): distinct
parties of `f` equal the multi-core plus the
union price, so every excluded id is counted
exactly once however many rivals it equivocated
against. The union price never exceeds the old
additive total (`union_le_equivocatorTotal`),
equals it for a single rival
(`union_singleton_length`), is zero with no
rivals (`unionEquivocatorIds_nil`), and — unlike
the total — is invariant under permutation and
duplicate listing of rivals
(`union_length_perm`, `union_length_cons_dup`),
matching the Phase 169 set-invariance of the
core itself. Quorum survival therefore needs
only a margin covering the union price
(`cleanCoreAll_quorum_of_union_margin`, verdict
form `cleanCoreAll_quorum_of_union_verdict_margin`),
a strictly weaker hypothesis than Phase 168's
total margin whenever an id equivocates against
several rivals or a rival is replayed; the
Byzantine form adds the compromised list
(`honest_cleanCoreAll_quorum_of_union_margin`).
Concretely (`party_union_price_concrete`) the
party-1 presentation listed twice has union
price 0 against itself twice over and keeps a
multi-core of at least 1.

Honest scope: the union price counts only ids
shown equivocating against a *listed* rival —
off-record or unlisted-family equivocation is
not priced here, ids can be shared or
multiplied, and no real stake is slashed. Real
lodgement, uncontrolled parties/clock, no
off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-169 TCB remain
benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made.
-/

/-- The deduplicated exclusion price list: party
    ids of `f` equivocating against at least one
    listed rival, each counted once. -/
def unionEquivocatorIds (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    List Nat :=
  (partyIds f).filter
    (fun x => rivals.any (fun g => equivocatesBool f g x))

/-- Membership is exact: listed iff lodged in `f`
    and equivocating against some listed rival. -/
theorem mem_unionEquivocatorIds
    {f : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    {x : Nat} :
    x ∈ unionEquivocatorIds f rivals
      ↔ x ∈ partyIds f
        ∧ ∃ g ∈ rivals, partyEquivocates f g x := by
  simp only [unionEquivocatorIds, List.mem_filter,
    List.any_eq_true]
  constructor
  · rintro ⟨hxf, g, hg, hbool⟩
    exact ⟨hxf, g, hg, equivocatesBool_iff.mp hbool⟩
  · rintro ⟨hxf, g, hg, hev⟩
    exact ⟨hxf, g, hg, equivocatesBool_iff.mpr hev⟩

/-- The union price list has no repeats, however
    many rivals an id equivocated against. -/
theorem nodup_unionEquivocatorIds
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    (unionEquivocatorIds f rivals).Nodup :=
  nodup_filter_of_nodup _ (nodup_partyIds f)

/-- With no rivals the union price is zero. -/
theorem unionEquivocatorIds_nil
    (f : List QuorumPresentation) :
    unionEquivocatorIds f [] = [] := by
  simp [unionEquivocatorIds]

/-- Headline exact partition: distinct parties
    split exactly into the multi-core plus the
    deduplicated union price. No id is counted
    twice, none is missed. -/
theorem distinct_eq_cleanCoreAll_add_union
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    distinctParties f
      = (cleanCoreAllIds f rivals).length
        + (unionEquivocatorIds f rivals).length := by
  have hpart := length_filter_partition (partyIds f)
    (fun x => rivals.any (fun g => equivocatesBool f g x))
  have hcore :
      ((partyIds f).filter
        (fun x => !(rivals.any
          (fun g => equivocatesBool f g x)))).length
        = (cleanCoreAllIds f rivals).length := by
    apply Nat.le_antisymm
    · apply nodup_subset_length_le
        (nodup_filter_of_nodup _ (nodup_partyIds f))
      intro x hx
      obtain ⟨hxf, hbool⟩ := List.mem_filter.mp hx
      rw [mem_cleanCoreAllIds]
      refine ⟨hxf, fun g hg hev => ?_⟩
      have hany : rivals.any
          (fun g => equivocatesBool f g x) = true :=
        List.any_eq_true.mpr
          ⟨g, hg, equivocatesBool_iff.mpr hev⟩
      rw [hany] at hbool
      exact Bool.noConfusion hbool
    · apply nodup_subset_length_le
        (nodup_cleanCoreAllIds f rivals)
      intro x hx
      obtain ⟨hxf, hall⟩ := mem_cleanCoreAllIds.mp hx
      rw [List.mem_filter]
      refine ⟨hxf, ?_⟩
      cases hany : rivals.any
          (fun g => equivocatesBool f g x) with
      | false => rfl
      | true =>
          obtain ⟨g, hg, hbool⟩ :=
            List.any_eq_true.mp hany
          exact absurd (equivocatesBool_iff.mp hbool)
            (hall g hg)
  unfold unionEquivocatorIds
  rw [← length_partyIds f]
  omega

/-- The union price never exceeds the Phase 168
    additive total: deduplication only helps. -/
theorem union_le_equivocatorTotal
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    (unionEquivocatorIds f rivals).length
      ≤ equivocatorTotal f rivals := by
  induction rivals with
  | nil => simp [unionEquivocatorIds_nil, equivocatorTotal]
  | cons g rest ih =>
      have hsub :
          (unionEquivocatorIds f (g :: rest)).length
            ≤ (equivocatorIds f g).length
              + (unionEquivocatorIds f rest).length := by
        have h := nodup_subset_length_le
          (nodup_unionEquivocatorIds f (g :: rest))
          (l := equivocatorIds f g
            ++ unionEquivocatorIds f rest)
          (fun x hx => by
            obtain ⟨hxf, g', hg', hev⟩ :=
              mem_unionEquivocatorIds.mp hx
            cases hg' with
            | head =>
                exact List.mem_append_left _
                  (mem_equivocatorIds.mpr hev)
            | tail _ hmem =>
                exact List.mem_append_right _
                  (mem_unionEquivocatorIds.mpr
                    ⟨hxf, g', hmem, hev⟩))
        rwa [List.length_append] at h
      have htotal : equivocatorTotal f (g :: rest)
          = (equivocatorIds f g).length
            + equivocatorTotal f rest := rfl
      omega

/-- For a single rival the union price is exactly
    that rival's equivocator count: the old total
    was already tight there. -/
theorem union_singleton_length
    (f g : List QuorumPresentation) :
    (unionEquivocatorIds f [g]).length
      = (equivocatorIds f g).length := by
  apply Nat.le_antisymm
  · apply nodup_subset_length_le
      (nodup_unionEquivocatorIds f [g])
    intro x hx
    obtain ⟨-, g', hg', hev⟩ :=
      mem_unionEquivocatorIds.mp hx
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact mem_equivocatorIds.mpr hev
  · apply nodup_subset_length_le
      (nodup_equivocatorIds f g)
    intro x hx
    exact mem_unionEquivocatorIds.mpr
      ⟨(equivocatorIds_common hx).1, g,
        List.mem_cons_self, mem_equivocatorIds.mp hx⟩

/-- The union price depends only on the rival
    set: mutually included rival lists give the
    same price. -/
theorem union_length_congr_of_subset
    {f : List QuorumPresentation}
    {rivals rivals' : List (List QuorumPresentation)}
    (hsub : ∀ g ∈ rivals, g ∈ rivals')
    (hsub' : ∀ g ∈ rivals', g ∈ rivals) :
    (unionEquivocatorIds f rivals).length
      = (unionEquivocatorIds f rivals').length := by
  apply Nat.le_antisymm
  · apply nodup_subset_length_le
      (nodup_unionEquivocatorIds f rivals)
    intro x hx
    obtain ⟨hxf, g, hg, hev⟩ :=
      mem_unionEquivocatorIds.mp hx
    exact mem_unionEquivocatorIds.mpr
      ⟨hxf, g, hsub g hg, hev⟩
  · apply nodup_subset_length_le
      (nodup_unionEquivocatorIds f rivals')
    intro x hx
    obtain ⟨hxf, g, hg, hev⟩ :=
      mem_unionEquivocatorIds.mp hx
    exact mem_unionEquivocatorIds.mpr
      ⟨hxf, g, hsub' g hg, hev⟩

/-- Arrival order does not change the price. -/
theorem union_length_perm
    {f : List QuorumPresentation}
    {rivals rivals' : List (List QuorumPresentation)}
    (hperm : List.Perm rivals rivals') :
    (unionEquivocatorIds f rivals).length
      = (unionEquivocatorIds f rivals').length :=
  union_length_congr_of_subset
    (fun _g hg => hperm.subset hg)
    (fun _g hg => hperm.symm.subset hg)

/-- Replay is free in the price too: listing a
    rival twice costs nothing extra, unlike the
    Phase 168 total. -/
theorem union_length_cons_dup
    (f g : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    (unionEquivocatorIds f (g :: g :: rivals)).length
      = (unionEquivocatorIds f (g :: rivals)).length :=
  union_length_congr_of_subset
    (fun g' hg' => by
      cases hg' with
      | head => exact List.mem_cons_self
      | tail _ hmem =>
          cases hmem with
          | head => exact List.mem_cons_self
          | tail _ hmem' =>
              exact List.mem_cons_of_mem g hmem')
    (fun g' hg' => by
      cases hg' with
      | head => exact List.mem_cons_self
      | tail _ hmem =>
          exact List.mem_cons_of_mem g
            (List.mem_cons_of_mem g hmem))

/-- Quorum survival with the exact price: a margin
    covering only the union price — not the
    inflated total — leaves a multi-core quorum. -/
theorem cleanCoreAll_quorum_of_union_margin
    {k : Nat} {f : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hmargin : k + (unionEquivocatorIds f rivals).length
      ≤ distinctParties f) :
    k ≤ (cleanCoreAllIds f rivals).length := by
  have hpart := distinct_eq_cleanCoreAll_add_union f rivals
  omega

/-- The same survival read off a verdict at
    threshold `k + union price`. -/
theorem cleanCoreAll_quorum_of_union_verdict_margin
    {k : Nat} {f : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hf : partyQuorumVerdict
      (k + (unionEquivocatorIds f rivals).length) f) :
    k ≤ (cleanCoreAllIds f rivals).length :=
  cleanCoreAll_quorum_of_union_margin hf.2.2

/-- Byzantine form: margin for the union price and
    the compromised list still leaves `k` honest
    multi-core parties. -/
theorem honest_cleanCoreAll_quorum_of_union_margin
    {k : Nat} {bad : List Nat}
    {f : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hmargin : k + (unionEquivocatorIds f rivals).length
        + bad.length
      ≤ distinctParties f) :
    k ≤ (honestCleanCoreAllIds bad f rivals).length := by
  have hpart := distinct_eq_cleanCoreAll_add_union f rivals
  have hbad :=
    cleanCoreAll_le_honest_add_bad bad f rivals
  omega

/-- Concretely: the party-1 presentation listed
    twice has union price 0 against itself twice
    over and keeps a multi-core of at least 1. -/
theorem party_union_price_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ (unionEquivocatorIds [p, p]
          [[p, p], [p, p]]).length = 0
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hempty, hcore⟩ :=
    party_multi_core_concrete
  refine ⟨p, hp, hverdict, ?_, ?_⟩
  · have hle := union_le_equivocatorTotal [p, p]
      [[p, p], [p, p]]
    have htotal : equivocatorTotal [p, p]
        [[p, p], [p, p]] = 0 := by
      unfold equivocatorTotal
      simp [hempty]
    omega
  · have hlen := cleanCoreAll_length_cons_dup
      [p, p] [p, p] [[p, p]]
    omega
