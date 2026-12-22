import PartyOverlapPriceGate

/-! Phase 172: Party marginal-price gate — exact
incremental cost of adding one more rival.

Phase 171 priced the overlap of two rivals.
This phase generalises to any rival list:
`marginalEquivocatorIds f rivals h` is the
deduplicated list of party ids of `f`
equivocating against the new rival `h` but
against no already-listed rival, and
`alreadyExcludedIds f rivals h` those
equivocating against `h` and already excluded
by some listed rival.

Headlines: the new rival's single count splits
exactly into marginal plus already-excluded
(`equivocator_eq_marginal_add_already`), and
appending `h` grows the union price by exactly
the marginal (`union_append_singleton_length`)
— never by the full single count unless the
overlap with the existing union is empty.
Corollaries: marginal is zero iff every
equivocator against `h` is already excluded
(`marginal_length_eq_zero_iff`), in particular
replaying an already-listed rival is free
(`marginal_length_eq_zero_of_mem`,
`union_append_mem_length`), with no listed
rivals the marginal is the whole count
(`marginal_nil_length`), the marginal never
exceeds the single count
(`marginal_le_equivocator`) and the
already-excluded part sits inside the existing
union price (`already_le_union`), and quorum
survival after appending `h` needs only the
old union price plus the marginal margin
(`cleanCoreAll_quorum_of_marginal_margin`).
Concretely (`party_marginal_price_concrete`)
the party-1 presentation against itself, with
itself already listed, has marginal 0 and
keeps a multi-core of at least 1.

Honest scope: the marginal counts only ids
shown equivocating against the new rival and
no listed rival — off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed. Real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-171 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made.
-/

/-- Generic: `|a ∨ b| = |a| + |b ∧ ¬a|` for
    boolean filters over one list. -/
theorem length_filter_or_eq_add_and_not
    (a : List Nat) (p q : Nat → Bool) :
    (a.filter (fun x => p x || q x)).length
      = (a.filter p).length
        + (a.filter (fun x => q x && !p x)).length := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      by_cases hp : p x = true <;>
        by_cases hq : q x = true <;>
        simp [hp, hq] <;> omega

/-- Generic: `|b| = |b ∧ ¬a| + |b ∧ a|`. -/
theorem length_filter_eq_and_not_add_and
    (a : List Nat) (p q : Nat → Bool) :
    (a.filter q).length
      = (a.filter (fun x => q x && !p x)).length
        + (a.filter (fun x => q x && p x)).length := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      by_cases hp : p x = true <;>
        by_cases hq : q x = true <;>
        simp [hp, hq] <;> omega

/-- The marginal price list: ids of `f`
    equivocating against new rival `h` but
    against no already-listed rival. -/
def marginalEquivocatorIds
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation))
    (h : List QuorumPresentation) : List Nat :=
  (partyIds f).filter
    (fun x => equivocatesBool f h x
      && !(rivals.any
        (fun g => equivocatesBool f g x)))

/-- The already-excluded list: ids of `f`
    equivocating against `h` and already
    excluded by some listed rival. -/
def alreadyExcludedIds
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation))
    (h : List QuorumPresentation) : List Nat :=
  (partyIds f).filter
    (fun x => equivocatesBool f h x
      && rivals.any
        (fun g => equivocatesBool f g x))

/-- Marginal membership is exact. -/
theorem mem_marginalEquivocatorIds
    {f h : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    {x : Nat} :
    x ∈ marginalEquivocatorIds f rivals h
      ↔ x ∈ partyIds f
        ∧ partyEquivocates f h x
        ∧ ∀ g ∈ rivals, ¬ partyEquivocates f g x := by
  simp only [marginalEquivocatorIds, List.mem_filter,
    Bool.and_eq_true]
  constructor
  · rintro ⟨hxf, hh, hany⟩
    refine ⟨hxf, equivocatesBool_iff.mp hh,
      fun g hg hev => ?_⟩
    have htrue : rivals.any
        (fun g => equivocatesBool f g x) = true :=
      List.any_eq_true.mpr
        ⟨g, hg, equivocatesBool_iff.mpr hev⟩
    rw [htrue] at hany
    exact Bool.noConfusion hany
  · rintro ⟨hxf, hh, hnone⟩
    refine ⟨hxf, equivocatesBool_iff.mpr hh, ?_⟩
    cases hany : rivals.any
        (fun g => equivocatesBool f g x) with
    | false => rfl
    | true =>
        obtain ⟨g, hg, hbool⟩ :=
          List.any_eq_true.mp hany
        exact absurd (equivocatesBool_iff.mp hbool)
          (hnone g hg)

/-- Already-excluded membership is exact. -/
theorem mem_alreadyExcludedIds
    {f h : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    {x : Nat} :
    x ∈ alreadyExcludedIds f rivals h
      ↔ x ∈ partyIds f
        ∧ partyEquivocates f h x
        ∧ ∃ g ∈ rivals, partyEquivocates f g x := by
  simp only [alreadyExcludedIds, List.mem_filter,
    Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hxf, hh, g, hg, hbool⟩
    exact ⟨hxf, equivocatesBool_iff.mp hh,
      g, hg, equivocatesBool_iff.mp hbool⟩
  · rintro ⟨hxf, hh, g, hg, hev⟩
    exact ⟨hxf, equivocatesBool_iff.mpr hh,
      g, hg, equivocatesBool_iff.mpr hev⟩

theorem nodup_marginalEquivocatorIds
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation))
    (h : List QuorumPresentation) :
    (marginalEquivocatorIds f rivals h).Nodup :=
  nodup_filter_of_nodup _ (nodup_partyIds f)

theorem nodup_alreadyExcludedIds
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation))
    (h : List QuorumPresentation) :
    (alreadyExcludedIds f rivals h).Nodup :=
  nodup_filter_of_nodup _ (nodup_partyIds f)

/-- Headline split: the new rival's single count
    is exactly marginal plus already-excluded. -/
theorem equivocator_eq_marginal_add_already
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation))
    (h : List QuorumPresentation) :
    (equivocatorIds f h).length
      = (marginalEquivocatorIds f rivals h).length
        + (alreadyExcludedIds f rivals h).length :=
  length_filter_eq_and_not_add_and (partyIds f)
    (fun x => rivals.any
      (fun g => equivocatesBool f g x))
    (equivocatesBool f h)

/-- Headline increment: appending the new rival
    grows the union price by exactly the
    marginal, no more. -/
theorem union_append_singleton_length
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation))
    (h : List QuorumPresentation) :
    (unionEquivocatorIds f (rivals ++ [h])).length
      = (unionEquivocatorIds f rivals).length
        + (marginalEquivocatorIds f rivals h).length := by
  have hunion :
      unionEquivocatorIds f (rivals ++ [h])
        = (partyIds f).filter
          (fun x =>
            (rivals.any
              (fun g => equivocatesBool f g x))
            || equivocatesBool f h x) := by
    unfold unionEquivocatorIds
    congr 1
    funext x
    simp [List.any_append]
  rw [hunion]
  exact length_filter_or_eq_add_and_not
    (partyIds f)
    (fun x => rivals.any
      (fun g => equivocatesBool f g x))
    (equivocatesBool f h)

/-- The marginal never exceeds the single count. -/
theorem marginal_le_equivocator
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation))
    (h : List QuorumPresentation) :
    (marginalEquivocatorIds f rivals h).length
      ≤ (equivocatorIds f h).length := by
  have hsplit :=
    equivocator_eq_marginal_add_already f rivals h
  omega

/-- The already-excluded part sits inside the
    existing union price. -/
theorem already_le_union
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation))
    (h : List QuorumPresentation) :
    (alreadyExcludedIds f rivals h).length
      ≤ (unionEquivocatorIds f rivals).length :=
  nodup_subset_length_le
    (nodup_alreadyExcludedIds f rivals h)
    (fun _ hx => by
      obtain ⟨hxf, -, g, hg, hev⟩ :=
        mem_alreadyExcludedIds.mp hx
      exact mem_unionEquivocatorIds.mpr
        ⟨hxf, g, hg, hev⟩)

/-- Marginal is zero iff every equivocator
    against `h` is already excluded. -/
theorem marginal_length_eq_zero_iff
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation))
    (h : List QuorumPresentation) :
    (marginalEquivocatorIds f rivals h).length = 0
      ↔ ∀ x ∈ equivocatorIds f h,
          x ∈ unionEquivocatorIds f rivals := by
  constructor
  · intro hzero x hx
    by_cases hnot : x ∈ unionEquivocatorIds f rivals
    · exact hnot
    · exfalso
      have hmem : x ∈ marginalEquivocatorIds f rivals h :=
      mem_marginalEquivocatorIds.mpr
        ⟨(equivocatorIds_common hx).1,
          mem_equivocatorIds.mp hx,
          fun g hg hev => hnot
            (mem_unionEquivocatorIds.mpr
              ⟨(equivocatorIds_common hx).1,
                g, hg, hev⟩)⟩
      have hpos : 0 <
          (marginalEquivocatorIds f rivals h).length :=
        List.length_pos_of_mem hmem
      omega
  · intro hsub
    by_cases hzero :
        (marginalEquivocatorIds f rivals h).length = 0
    · exact hzero
    · exfalso
      obtain ⟨x, hmem⟩ :=
        List.exists_mem_of_length_pos
          (Nat.pos_of_ne_zero hzero)
      obtain ⟨-, hh, hnone⟩ :=
        mem_marginalEquivocatorIds.mp hmem
      obtain ⟨-, g, hg, hev⟩ :=
        mem_unionEquivocatorIds.mp
          (hsub x (mem_equivocatorIds.mpr hh))
      exact hnone g hg hev

/-- Replaying an already-listed rival is free:
    its marginal is zero. -/
theorem marginal_length_eq_zero_of_mem
    {f h : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hmem : h ∈ rivals) :
    (marginalEquivocatorIds f rivals h).length = 0 :=
  (marginal_length_eq_zero_iff f rivals h).mpr
    (fun _ hx => mem_unionEquivocatorIds.mpr
      ⟨(equivocatorIds_common hx).1, h, hmem,
        mem_equivocatorIds.mp hx⟩)

/-- So appending an already-listed rival does
    not change the union price. -/
theorem union_append_mem_length
    {f h : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hmem : h ∈ rivals) :
    (unionEquivocatorIds f (rivals ++ [h])).length
      = (unionEquivocatorIds f rivals).length := by
  rw [union_append_singleton_length,
    marginal_length_eq_zero_of_mem hmem]
  simp

/-- With no listed rivals the marginal is the
    whole single count. -/
theorem marginal_nil_length
    (f h : List QuorumPresentation) :
    (marginalEquivocatorIds f [] h).length
      = (equivocatorIds f h).length := by
  have hsplit :=
    equivocator_eq_marginal_add_already f [] h
  have hzero :
      (alreadyExcludedIds f [] h).length = 0 := by
    cases halr : alreadyExcludedIds f [] h with
    | nil => rfl
    | cons x xs =>
        exfalso
        have hmem : x ∈ alreadyExcludedIds f [] h := by
          rw [halr]; exact List.mem_cons_self
        obtain ⟨-, -, g, hg, -⟩ :=
          mem_alreadyExcludedIds.mp hmem
        exact List.not_mem_nil hg
  omega

/-- Quorum survival after appending `h` needs
    only the old union price plus the marginal
    margin, not the full single count. -/
theorem cleanCoreAll_quorum_of_marginal_margin
    {k : Nat} {f h : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hmargin : k
        + (unionEquivocatorIds f rivals).length
        + (marginalEquivocatorIds f rivals h).length
      ≤ distinctParties f) :
    k ≤ (cleanCoreAllIds f (rivals ++ [h])).length := by
  have hpart :=
    distinct_eq_cleanCoreAll_add_union f (rivals ++ [h])
  have hinc := union_append_singleton_length f rivals h
  omega

/-- Concretely: the party-1 presentation against
    itself, with itself already listed, has
    marginal 0 and keeps a multi-core of at
    least 1. -/
theorem party_marginal_price_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ (marginalEquivocatorIds [p, p] [[p, p]]
          [p, p]).length = 0
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, -, -, hcore⟩ :=
    party_overlap_price_concrete
  exact ⟨p, hp, hverdict,
    marginal_length_eq_zero_of_mem (by simp), hcore⟩

#print axioms length_filter_or_eq_add_and_not
#print axioms length_filter_eq_and_not_add_and
#print axioms mem_marginalEquivocatorIds
#print axioms mem_alreadyExcludedIds
#print axioms nodup_marginalEquivocatorIds
#print axioms nodup_alreadyExcludedIds
#print axioms equivocator_eq_marginal_add_already
#print axioms union_append_singleton_length
#print axioms marginal_le_equivocator
#print axioms already_le_union
#print axioms marginal_length_eq_zero_iff
#print axioms marginal_length_eq_zero_of_mem
#print axioms union_append_mem_length
#print axioms marginal_nil_length
#print axioms cleanCoreAll_quorum_of_marginal_margin
#print axioms party_marginal_price_concrete
