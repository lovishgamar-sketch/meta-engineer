import DistinctAnchorFloorGate

/-! Phase 260: Separated-anchor floor gate —
Phase 259 requires both anchors duplicate-free, so
each is a permutation of the declared universe. But
both anchors could carry the *same* timestamp: two
lodgements stamped at one instant are one event
recorded twice, not two separated anchorings, and
the concrete Phase 259 example indeed quotes with
both anchor times 0. Phase 260 additionally
requires strict separation, `anchorTime <
anchorTime₂`: the second anchoring must be stamped
strictly after the first, so the full chain
`anchorTime < anchorTime₂ < lodgeTime < resultTime`
holds for any covered quote
(`separatedAnchor_chain_of_covered`), with a gap of
at least one tick (`separatedAnchor_gap`). Equal or
reversed anchor times collapse to 0, swapping the
two anchor times of a separated pair collapses to
0, and the quote never exceeds Phase 259's — this
only tightens.

Honest limits, proved concretely
(`separated_anchor_floor_concrete`): the full
two-identity universe with separated anchors
(0 then 1, lodged 2, results 3) at minimum 2
quotes 2; stamping both anchors at 0 quotes 0
here while Phase 259 quoted 2; but two strong
identities with separated anchors still quote 7,
so this gate proves the supplied timestamps are
strictly ordered, not that they are authentic,
independent, or honestly recorded, or that the
universe is complete. Anchor independence,
authenticity and completeness, timestamp
authenticity, identity authenticity, minimum
choice, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- The separated-anchor quote: the Phase 259
    distinct-anchor floor when the second anchor
    is stamped strictly after the first,
    otherwise 0. -/
def separatedAnchorFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if anchorTime < anchorTime₂ then
    distinctAnchorFloor minSize anchorTime anchored
      anchorTime₂ anchored₂ declared lodgeTime
      resultTime roster l
  else 0

/-- Separated anchors quote exactly Phase 259. -/
theorem separatedAnchorFloor_of_separated
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hsep : anchorTime < anchorTime₂) :
    separatedAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = distinctAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  unfold separatedAnchorFloor
  rw [if_pos hsep]

/-- Equal or reversed anchor times collapse the
    quote to 0: one instant stamped twice is not
    two anchorings. -/
theorem separatedAnchorFloor_eq_zero_of_unseparated
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hsep : ¬ anchorTime < anchorTime₂) :
    separatedAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold separatedAnchorFloor
  rw [if_neg hsep]

/-- Swapping the anchor times of a separated pair
    collapses the quote: separation is directional,
    the later stamp must be the second anchor. -/
theorem separatedAnchorFloor_eq_zero_of_swapped
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hsep : anchorTime < anchorTime₂) :
    separatedAnchorFloor minSize anchorTime₂ anchored
        anchorTime anchored₂ declared lodgeTime
        resultTime roster l = 0 :=
  separatedAnchorFloor_eq_zero_of_unseparated
    (Nat.not_lt.mpr (Nat.le_of_lt hsep))

/-- Separation only tightens: never above
    Phase 259. -/
theorem separatedAnchorFloor_le_distinctAnchor
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    separatedAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ distinctAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  unfold separatedAnchorFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem separatedAnchorFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    separatedAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (separatedAnchorFloor_le_distinctAnchor
      _ _ _ _ _ _ _ _ _ _)
    (distinctAnchorFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _)

/-- The new content: under separation and the
    covered conditions, the four stamps form a
    strict chain — first anchor, second anchor,
    lodgement, results, each strictly after the
    previous. -/
theorem separatedAnchor_chain_of_covered
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    (hsep : anchorTime < anchorTime₂)
    (hseq₂ : anchorTime₂ < lodgeTime)
    (ht : lodgeTime < resultTime) :
    anchorTime < anchorTime₂
      ∧ anchorTime₂ < lodgeTime
      ∧ lodgeTime < resultTime
      ∧ anchorTime < resultTime :=
  ⟨hsep, hseq₂, ht,
   Nat.lt_trans hsep (Nat.lt_trans hseq₂ ht)⟩

/-- Separation is at least one whole tick: the
    second anchor cannot be stamped in the same
    instant as the first. -/
theorem separatedAnchor_gap
    {anchorTime anchorTime₂ : Nat}
    (hsep : anchorTime < anchorTime₂) :
    anchorTime + 1 ≤ anchorTime₂ :=
  hsep

/-- Separated, distinct anchors, exact roster and
    report, fully anchored, identity-distinct, at
    minimum size, both anchors before lodgement
    before results, anchored, complete, covered,
    duplicate-free: quotes exactly the order-free
    floor (liveness). -/
theorem separatedAnchorFloor_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hsep : anchorTime < anchorTime₂)
    (ha : anchored.Nodup) (ha₂ : anchored₂.Nodup)
    (hexactR : ∀ p ∈ roster, p ∈ declared)
    (hlnd : l.Nodup)
    (hexact : ∀ p ∈ l, p ∈ roster)
    (hfull : ∀ p ∈ declared, p ∈ anchored)
    (hfull₂ : ∀ p ∈ declared, p ∈ anchored₂)
    (hid : (declared.map Prod.fst).Nodup)
    (hsize : minSize ≤ declared.length)
    (hdnd : declared.Nodup)
    (hseq : anchorTime < lodgeTime)
    (hseq₂ : anchorTime₂ < lodgeTime)
    (ht : lodgeTime < resultTime)
    (hane : anchored ≠ [])
    (hasub : ∀ p ∈ anchored, p ∈ declared)
    (hane₂ : anchored₂ ≠ [])
    (hasub₂ : ∀ p ∈ anchored₂, p ∈ declared)
    (hune : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    separatedAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = orderFreeFloor l := by
  rw [separatedAnchorFloor_of_separated hsep]
  exact distinctAnchorFloor_of_covered ha ha₂
    hexactR hlnd hexact hfull hfull₂ hid hsize hdnd
    hseq hseq₂ ht hane hasub hane₂ hasub₂ hune hsub
    hne hnd hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem separatedAnchorFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    separatedAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold separatedAnchorFloor
  split
  · exact
      distinctAnchorFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Once separated, distinct, exact, covered and
    duplicate-free, appending further rostered
    records (keeping the report duplicate-free)
    never raises the quote. -/
theorem separatedAnchorFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l extra :
      List TaggedTrial}
    (hsep : anchorTime < anchorTime₂)
    (ha : anchored.Nodup) (ha₂ : anchored₂.Nodup)
    (hexactR : ∀ p ∈ roster, p ∈ declared)
    (hlnd : l.Nodup)
    (hlend : (l ++ extra).Nodup)
    (hexact : ∀ p ∈ l, p ∈ roster)
    (hextra : ∀ p ∈ extra, p ∈ roster)
    (hfull : ∀ p ∈ declared, p ∈ anchored)
    (hfull₂ : ∀ p ∈ declared, p ∈ anchored₂)
    (hid : (declared.map Prod.fst).Nodup)
    (hsize : minSize ≤ declared.length)
    (hdnd : declared.Nodup)
    (hseq : anchorTime < lodgeTime)
    (hseq₂ : anchorTime₂ < lodgeTime)
    (ht : lodgeTime < resultTime)
    (hane : anchored ≠ [])
    (hasub : ∀ p ∈ anchored, p ∈ declared)
    (hane₂ : anchored₂ ≠ [])
    (hasub₂ : ∀ p ∈ anchored₂, p ∈ declared)
    (hune : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    separatedAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster (l ++ extra)
      ≤ separatedAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  rw [separatedAnchorFloor_of_separated hsep,
      separatedAnchorFloor_of_separated hsep]
  exact distinctAnchorFloor_append_le_of_covered
    ha ha₂ hexactR hlnd hlend hexact hextra hfull
    hfull₂ hid hsize hdnd hseq hseq₂ ht hane hasub
    hane₂ hasub₂ hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem separatedAnchorFloor_perm_l
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    separatedAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = separatedAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster m := by
  unfold separatedAnchorFloor
  split
  · exact distinctAnchorFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem separatedAnchorFloor_perm_roster
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    separatedAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = separatedAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster' l := by
  unfold separatedAnchorFloor
  split
  · exact distinctAnchorFloor_perm_roster h
  · rfl

/-- Reordering the declaration cannot move it. -/
theorem separatedAnchorFloor_perm_declared
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    separatedAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = separatedAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared'
          lodgeTime resultTime roster l := by
  unfold separatedAnchorFloor
  split
  · exact distinctAnchorFloor_perm_declared h
  · rfl

private abbrev saStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev saStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev saWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full two-identity
    universe with separated anchors at minimum 2
    quotes 2; stamping both anchors at the same
    instant quotes 0 here while Phase 259 quoted
    2; two strong identities with separated
    anchors still quote 7, so timestamp
    authenticity remains outside this gate. -/
theorem separated_anchor_floor_concrete :
    separatedAnchorFloor 2 0
        [saStrongTrial, saWeakTrial] 1
        [saStrongTrial, saWeakTrial]
        [saStrongTrial, saWeakTrial] 2 3
        [saStrongTrial, saWeakTrial]
        [saStrongTrial, saWeakTrial] = 2
    ∧ separatedAnchorFloor 2 0
        [saStrongTrial, saWeakTrial] 0
        [saStrongTrial, saWeakTrial]
        [saStrongTrial, saWeakTrial] 1 2
        [saStrongTrial, saWeakTrial]
        [saStrongTrial, saWeakTrial] = 0
    ∧ distinctAnchorFloor 2 0
        [saStrongTrial, saWeakTrial] 0
        [saStrongTrial, saWeakTrial]
        [saStrongTrial, saWeakTrial] 1 2
        [saStrongTrial, saWeakTrial]
        [saStrongTrial, saWeakTrial] = 2
    ∧ separatedAnchorFloor 2 0
        [saStrongTrial, saStrongTrial₂] 1
        [saStrongTrial, saStrongTrial₂]
        [saStrongTrial, saStrongTrial₂] 2 3
        [saStrongTrial, saStrongTrial₂]
        [saStrongTrial, saStrongTrial₂] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms separatedAnchorFloor_of_separated
#print axioms
  separatedAnchorFloor_eq_zero_of_unseparated
#print axioms separatedAnchorFloor_eq_zero_of_swapped
#print axioms separatedAnchorFloor_le_distinctAnchor
#print axioms separatedAnchorFloor_le_orderFree
#print axioms separatedAnchor_chain_of_covered
#print axioms separatedAnchor_gap
#print axioms separatedAnchorFloor_of_covered
#print axioms
  separatedAnchorFloor_eq_zero_of_missing_report
#print axioms separatedAnchorFloor_append_le_of_covered
#print axioms separatedAnchorFloor_perm_l
#print axioms separatedAnchorFloor_perm_roster
#print axioms separatedAnchorFloor_perm_declared
#print axioms separated_anchor_floor_concrete
