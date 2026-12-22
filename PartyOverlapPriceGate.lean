import PartyUnionPriceGate

/-! Phase 171: Party overlap-price gate — exact
inclusion–exclusion for two rivals.

Phase 170 priced exclusion against a rival list
exactly (deduplicated union) and showed it never
exceeds the additive total. This phase names the
gap for two rivals: `overlapEquivocatorIds f g h`
is the deduplicated list of party ids of `f`
equivocating against *both* `g` and `h`, with
exact membership (`mem_overlapEquivocatorIds`)
and no repeats (`nodup_overlapEquivocatorIds`).

Headline (`union_two_add_overlap`): union price
against `[g, h]` plus the overlap equals the sum
of the two single-rival counts — inclusion–
exclusion, exact, so the Phase 168 total
overcounts by precisely the overlap, no more.
Corollaries: the second rival's incremental cost
is its count minus the overlap
(`union_two_eq_add_sub_overlap`), subadditivity
with equality iff the overlap is empty
(`union_two_le_add`, `union_two_eq_add_iff`), a
replayed rival is the extreme case where overlap
equals the whole count (`overlap_self_length`,
`union_self_two_length`), the overlap sits inside
the union and inside each single count
(`overlap_le_union_two`, `overlap_le_left`,
`overlap_le_right`), swapping rivals changes
nothing (`mem_overlapEquivocatorIds_symm`,
`overlap_length_symm`), and quorum survival for
two rivals needs only the sum-minus-overlap
margin (`cleanCoreAll_quorum_of_two_margin`).
Concretely (`party_overlap_price_concrete`) the
party-1 presentation against itself twice has
overlap 0, union price 0, and keeps a multi-core
of at least 1.

Honest scope: overlap counts only ids shown
equivocating against both *listed* rivals —
off-record or unlisted-family equivocation is
not priced here, ids can be shared or
multiplied, and no real stake is slashed. Real
lodgement, uncontrolled parties/clock, no
off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-170 TCB remain
benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made.
-/

/-- Generic inclusion–exclusion for boolean
    filters over one list: `|p ∨ q| + |p ∧ q|`
    equals `|p| + |q|`, element by element. -/
theorem length_filter_or_add_and (a : List Nat)
    (p q : Nat → Bool) :
    (a.filter (fun x => p x || q x)).length
        + (a.filter (fun x => p x && q x)).length
      = (a.filter p).length + (a.filter q).length := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      by_cases hp : p x = true <;>
        by_cases hq : q x = true <;>
        simp [hp, hq] <;> omega

/-- The overlap price list: party ids of `f`
    equivocating against both rivals `g` and `h`,
    each counted once. -/
def overlapEquivocatorIds (f g h : List QuorumPresentation) :
    List Nat :=
  (partyIds f).filter
    (fun x => equivocatesBool f g x
      && equivocatesBool f h x)

/-- Membership is exact: listed iff lodged in `f`
    and equivocating against both rivals. -/
theorem mem_overlapEquivocatorIds
    {f g h : List QuorumPresentation} {x : Nat} :
    x ∈ overlapEquivocatorIds f g h
      ↔ x ∈ partyIds f
        ∧ partyEquivocates f g x
        ∧ partyEquivocates f h x := by
  simp only [overlapEquivocatorIds, List.mem_filter,
    Bool.and_eq_true]
  constructor
  · rintro ⟨hxf, hg, hh⟩
    exact ⟨hxf, equivocatesBool_iff.mp hg,
      equivocatesBool_iff.mp hh⟩
  · rintro ⟨hxf, hg, hh⟩
    exact ⟨hxf, equivocatesBool_iff.mpr hg,
      equivocatesBool_iff.mpr hh⟩

/-- The overlap list has no repeats. -/
theorem nodup_overlapEquivocatorIds
    (f g h : List QuorumPresentation) :
    (overlapEquivocatorIds f g h).Nodup :=
  nodup_filter_of_nodup _ (nodup_partyIds f)

/-- Swapping the two rivals changes no member. -/
theorem mem_overlapEquivocatorIds_symm
    {f g h : List QuorumPresentation} {x : Nat} :
    x ∈ overlapEquivocatorIds f g h
      ↔ x ∈ overlapEquivocatorIds f h g := by
  rw [mem_overlapEquivocatorIds,
    mem_overlapEquivocatorIds]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩,
    fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩

/-- Swapping the two rivals changes no length. -/
theorem overlap_length_symm
    (f g h : List QuorumPresentation) :
    (overlapEquivocatorIds f g h).length
      = (overlapEquivocatorIds f h g).length :=
  Nat.le_antisymm
    (nodup_subset_length_le
      (nodup_overlapEquivocatorIds f g h)
      (fun _ hx => mem_overlapEquivocatorIds_symm.mp hx))
    (nodup_subset_length_le
      (nodup_overlapEquivocatorIds f h g)
      (fun _ hx => mem_overlapEquivocatorIds_symm.mp hx))

/-- Headline inclusion–exclusion: the two-rival
    union price plus the overlap equals the sum
    of the single-rival counts. The additive
    total overcounts by exactly the overlap. -/
theorem union_two_add_overlap
    (f g h : List QuorumPresentation) :
    (unionEquivocatorIds f [g, h]).length
        + (overlapEquivocatorIds f g h).length
      = (equivocatorIds f g).length
        + (equivocatorIds f h).length := by
  have hunion :
      unionEquivocatorIds f [g, h]
        = (partyIds f).filter
          (fun x => equivocatesBool f g x
            || equivocatesBool f h x) := by
    unfold unionEquivocatorIds
    congr 1
    funext x
    simp
  rw [hunion]
  exact length_filter_or_add_and (partyIds f)
    (equivocatesBool f g) (equivocatesBool f h)

/-- Incremental cost of the second rival: its
    count minus the part already excluded. -/
theorem union_two_eq_add_sub_overlap
    (f g h : List QuorumPresentation) :
    (unionEquivocatorIds f [g, h]).length
      = (equivocatorIds f g).length
        + ((equivocatorIds f h).length
          - (overlapEquivocatorIds f g h).length) := by
  have hle : (overlapEquivocatorIds f g h).length
      ≤ (equivocatorIds f h).length :=
    nodup_subset_length_le
      (nodup_overlapEquivocatorIds f g h)
      (fun _ hx => mem_equivocatorIds.mpr
        (mem_overlapEquivocatorIds.mp hx).2.2)
  have hie := union_two_add_overlap f g h
  omega

/-- The overlap never exceeds either single
    count. -/
theorem overlap_le_left
    (f g h : List QuorumPresentation) :
    (overlapEquivocatorIds f g h).length
      ≤ (equivocatorIds f g).length :=
  nodup_subset_length_le
    (nodup_overlapEquivocatorIds f g h)
    (fun _ hx => mem_equivocatorIds.mpr
      (mem_overlapEquivocatorIds.mp hx).2.1)

theorem overlap_le_right
    (f g h : List QuorumPresentation) :
    (overlapEquivocatorIds f g h).length
      ≤ (equivocatorIds f h).length :=
  nodup_subset_length_le
    (nodup_overlapEquivocatorIds f g h)
    (fun _ hx => mem_equivocatorIds.mpr
      (mem_overlapEquivocatorIds.mp hx).2.2)

/-- The overlap sits inside the union price. -/
theorem overlap_le_union_two
    (f g h : List QuorumPresentation) :
    (overlapEquivocatorIds f g h).length
      ≤ (unionEquivocatorIds f [g, h]).length :=
  nodup_subset_length_le
    (nodup_overlapEquivocatorIds f g h)
    (fun _ hx => by
      obtain ⟨hxf, hg, -⟩ :=
        mem_overlapEquivocatorIds.mp hx
      exact mem_unionEquivocatorIds.mpr
        ⟨hxf, g, by simp, hg⟩)

/-- Subadditivity: two rivals together never cost
    more than the sum of their separate counts. -/
theorem union_two_le_add
    (f g h : List QuorumPresentation) :
    (unionEquivocatorIds f [g, h]).length
      ≤ (equivocatorIds f g).length
        + (equivocatorIds f h).length := by
  have hie := union_two_add_overlap f g h
  omega

/-- Equality in subadditivity holds iff no id
    equivocates against both rivals: the total is
    tight exactly when the overlap is empty. -/
theorem union_two_eq_add_iff
    (f g h : List QuorumPresentation) :
    (unionEquivocatorIds f [g, h]).length
        = (equivocatorIds f g).length
          + (equivocatorIds f h).length
      ↔ (overlapEquivocatorIds f g h).length = 0 := by
  have hie := union_two_add_overlap f g h
  omega

/-- Replay extreme: against the same rival twice
    the overlap is the whole single count. -/
theorem overlap_self_length
    (f g : List QuorumPresentation) :
    (overlapEquivocatorIds f g g).length
      = (equivocatorIds f g).length :=
  Nat.le_antisymm (overlap_le_left f g g)
    (nodup_subset_length_le (nodup_equivocatorIds f g)
      (fun _ hx => by
        have hev := mem_equivocatorIds.mp hx
        exact mem_overlapEquivocatorIds.mpr
          ⟨(partyEquivocates_common hev).1, hev, hev⟩))

/-- So a replayed rival adds nothing: the union
    price against `[g, g]` is the single count. -/
theorem union_self_two_length
    (f g : List QuorumPresentation) :
    (unionEquivocatorIds f [g, g]).length
      = (equivocatorIds f g).length := by
  have hie := union_two_add_overlap f g g
  rw [overlap_self_length] at hie
  omega

/-- Quorum survival for two rivals needs only the
    sum-minus-overlap margin, not the full sum. -/
theorem cleanCoreAll_quorum_of_two_margin
    {k : Nat} {f g h : List QuorumPresentation}
    (hmargin : k + (equivocatorIds f g).length
        + (equivocatorIds f h).length
        - (overlapEquivocatorIds f g h).length
      ≤ distinctParties f) :
    k ≤ (cleanCoreAllIds f [g, h]).length := by
  have hpart :=
    distinct_eq_cleanCoreAll_add_union f [g, h]
  have hie := union_two_add_overlap f g h
  have hle := overlap_le_right f g h
  omega

/-- Concretely: the party-1 presentation against
    itself twice has overlap 0 and union price 0,
    and keeps a multi-core of at least 1. -/
theorem party_overlap_price_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ (overlapEquivocatorIds [p, p] [p, p] [p, p]).length
          = 0
      ∧ (unionEquivocatorIds [p, p]
          [[p, p], [p, p]]).length = 0
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hunion, hcore⟩ :=
    party_union_price_concrete
  refine ⟨p, hp, hverdict, ?_, hunion, hcore⟩
  have hle := overlap_le_union_two [p, p] [p, p] [p, p]
  omega

#print axioms length_filter_or_add_and
#print axioms mem_overlapEquivocatorIds
#print axioms nodup_overlapEquivocatorIds
#print axioms mem_overlapEquivocatorIds_symm
#print axioms overlap_length_symm
#print axioms union_two_add_overlap
#print axioms union_two_eq_add_sub_overlap
#print axioms overlap_le_left
#print axioms overlap_le_right
#print axioms overlap_le_union_two
#print axioms union_two_le_add
#print axioms union_two_eq_add_iff
#print axioms overlap_self_length
#print axioms union_self_two_length
#print axioms cleanCoreAll_quorum_of_two_margin
#print axioms party_overlap_price_concrete
