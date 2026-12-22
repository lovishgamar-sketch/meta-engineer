import ExactRosterFloorGate

/-! Phase 259: Distinct-anchor floor gate —
Phase 258 makes declared, roster and report
permutations of each other, and Phase 255 requires
both anchors to cover the whole declaration while
earlier phases require each anchor inside it, so
the anchors agree with the declaration as sets.
But neither anchor was required duplicate-free:
an anchor could repeat a record, inflating its
length beyond the declared universe it supposedly
lodged, so anchor length was not evidence of
universe size. Phase 259 additionally requires
both anchors duplicate-free; with full coverage,
subset and declared duplicate-freeness, each
anchor is then a permutation of the declaration
(`distinctAnchor_perm_declared_of_covered`,
`distinctAnchor₂_perm_declared_of_covered`), all
five lists have equal length
(`distinctAnchor_lengths_eq_of_covered`), a
duplicated anchor record collapses to 0, and the
quote never exceeds Phase 258's — this only
tightens.

Honest limits, proved concretely
(`distinct_anchor_floor_concrete`): the full
two-identity universe with distinct anchors, exact
roster and report at minimum 2 quotes 2; repeating
a record in one anchor quotes 0 here while Phase
258 quoted 2; but two strong identities with
distinct anchors still quote 7, so this gate
proves the supplied anchors are duplicate-free
permutations of the declaration, not that the
anchors or identities are authentic, independent,
or honestly timestamped, or that the universe is
complete. Anchor independence, authenticity and
completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no such trial has run against one, and no
lower-cost, margin, or superiority claim is made. -/

/-- The distinct-anchor quote: the Phase 258
    exact-roster floor when both anchors are
    duplicate-free, otherwise 0. -/
def distinctAnchorFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if anchored.Nodup ∧ anchored₂.Nodup then
    exactRosterFloor minSize anchorTime anchored
      anchorTime₂ anchored₂ declared lodgeTime
      resultTime roster l
  else 0

/-- Distinct anchors quote exactly Phase 258. -/
theorem distinctAnchorFloor_of_nodup
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (ha : anchored.Nodup) (ha₂ : anchored₂.Nodup) :
    distinctAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = exactRosterFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  unfold distinctAnchorFloor
  rw [if_pos ⟨ha, ha₂⟩]

/-- A duplicated record in either anchor collapses
    the quote to 0. -/
theorem distinctAnchorFloor_eq_zero_of_dup
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hdup : ¬ anchored.Nodup ∨ ¬ anchored₂.Nodup) :
    distinctAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold distinctAnchorFloor
  rw [if_neg]
  rintro ⟨ha, ha₂⟩
  cases hdup with
  | inl h => exact h ha
  | inr h => exact h ha₂

/-- Distinctness only tightens: never above
    Phase 258. -/
theorem distinctAnchorFloor_le_exactRoster
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    distinctAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ exactRosterFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  unfold distinctAnchorFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free floor. -/
theorem distinctAnchorFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    distinctAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (distinctAnchorFloor_le_exactRoster _ _ _ _ _ _ _ _ _ _)
    (exactRosterFloor_le_orderFree _ _ _ _ _ _ _ _ _ _)

/-- The new content: a full, exact, duplicate-free
    first anchor is a permutation of the declared
    universe. -/
theorem distinctAnchor_perm_declared_of_covered
    {anchored declared : List TaggedTrial}
    (hfull : ∀ p ∈ declared, p ∈ anchored)
    (hsub : ∀ p ∈ anchored, p ∈ declared)
    (ha : anchored.Nodup) (hdnd : declared.Nodup) :
    List.Perm anchored declared :=
  (List.perm_ext_iff_of_nodup ha hdnd).mpr
    (fun p => ⟨fun hp => hsub p hp,
      fun hp => hfull p hp⟩)

/-- Same for the second anchor. -/
theorem distinctAnchor₂_perm_declared_of_covered
    {anchored₂ declared : List TaggedTrial}
    (hfull₂ : ∀ p ∈ declared, p ∈ anchored₂)
    (hsub₂ : ∀ p ∈ anchored₂, p ∈ declared)
    (ha₂ : anchored₂.Nodup) (hdnd : declared.Nodup) :
    List.Perm anchored₂ declared :=
  (List.perm_ext_iff_of_nodup ha₂ hdnd).mpr
    (fun p => ⟨fun hp => hsub₂ p hp,
      fun hp => hfull₂ p hp⟩)

/-- Hence all five lengths agree: anchors,
    declaration, roster and report carry the same
    count, no inflation at any stage. -/
theorem distinctAnchor_lengths_eq_of_covered
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hfull : ∀ p ∈ declared, p ∈ anchored)
    (hsub : ∀ p ∈ anchored, p ∈ declared)
    (ha : anchored.Nodup)
    (hfull₂ : ∀ p ∈ declared, p ∈ anchored₂)
    (hsub₂ : ∀ p ∈ anchored₂, p ∈ declared)
    (ha₂ : anchored₂.Nodup)
    (hdecl : ∀ p ∈ declared, p ∈ roster)
    (hexactR : ∀ p ∈ roster, p ∈ declared)
    (hexactL : ∀ p ∈ l, p ∈ roster)
    (hcov : ∀ p ∈ roster, p ∈ l)
    (hlnd : l.Nodup) (hnd : roster.Nodup)
    (hdnd : declared.Nodup) :
    anchored.length = declared.length
      ∧ anchored₂.length = declared.length
      ∧ roster.length = declared.length
      ∧ l.length = declared.length :=
  ⟨(distinctAnchor_perm_declared_of_covered
      hfull hsub ha hdnd).length_eq,
   (distinctAnchor₂_perm_declared_of_covered
      hfull₂ hsub₂ ha₂ hdnd).length_eq,
   (exactRoster_lengths_eq_of_covered hdecl hexactR
      hexactL hcov hlnd hnd hdnd).2,
   (exactRoster_lengths_eq_of_covered hdecl hexactR
      hexactL hcov hlnd hnd hdnd).1⟩

/-- Distinct anchors, exact roster and report,
    fully anchored, identity-distinct, at minimum
    size, both anchors before lodgement before
    results, anchored, complete, covered,
    duplicate-free: quotes exactly the order-free
    floor (liveness). -/
theorem distinctAnchorFloor_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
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
    distinctAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = orderFreeFloor l := by
  rw [distinctAnchorFloor_of_nodup ha ha₂]
  exact exactRosterFloor_of_covered hexactR hlnd
    hexact hfull hfull₂ hid hsize hdnd hseq hseq₂ ht
    hane hasub hane₂ hasub₂ hune hsub hne hnd hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem distinctAnchorFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    distinctAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold distinctAnchorFloor
  split
  · exact
      exactRosterFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Once distinct, exact, covered and
    duplicate-free, appending further rostered
    records (keeping the report duplicate-free)
    never raises the quote. -/
theorem distinctAnchorFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l extra :
      List TaggedTrial}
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
    distinctAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster (l ++ extra)
      ≤ distinctAnchorFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  rw [distinctAnchorFloor_of_nodup ha ha₂,
      distinctAnchorFloor_of_nodup ha ha₂]
  exact exactRosterFloor_append_le_of_covered
    hexactR hlnd hlend hexact hextra hfull hfull₂ hid
    hsize hdnd hseq hseq₂ ht hane hasub hane₂ hasub₂
    hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem distinctAnchorFloor_perm_l
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    distinctAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = distinctAnchorFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster m := by
  unfold distinctAnchorFloor
  split
  · exact exactRosterFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem distinctAnchorFloor_perm_roster
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    distinctAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = distinctAnchorFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster' l := by
  unfold distinctAnchorFloor
  split
  · exact exactRosterFloor_perm_roster h
  · rfl

/-- Reordering the declaration cannot move it. -/
theorem distinctAnchorFloor_perm_declared
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    distinctAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = distinctAnchorFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared' lodgeTime
          resultTime roster l := by
  unfold distinctAnchorFloor
  split
  · exact exactRosterFloor_perm_declared h
  · rfl

private abbrev daStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev daStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev daWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full two-identity
    universe with distinct anchors at minimum 2
    quotes 2; repeating a record in one anchor
    quotes 0 here while Phase 258 quoted 2; two
    strong identities with distinct anchors still
    quote 7, so authenticity remains outside this
    gate. -/
theorem distinct_anchor_floor_concrete :
    distinctAnchorFloor 2 0
        [daStrongTrial, daWeakTrial] 0
        [daStrongTrial, daWeakTrial]
        [daStrongTrial, daWeakTrial] 1 2
        [daStrongTrial, daWeakTrial]
        [daStrongTrial, daWeakTrial] = 2
    ∧ distinctAnchorFloor 2 0
        [daStrongTrial, daWeakTrial, daStrongTrial] 0
        [daStrongTrial, daWeakTrial]
        [daStrongTrial, daWeakTrial] 1 2
        [daStrongTrial, daWeakTrial]
        [daStrongTrial, daWeakTrial] = 0
    ∧ exactRosterFloor 2 0
        [daStrongTrial, daWeakTrial, daStrongTrial] 0
        [daStrongTrial, daWeakTrial]
        [daStrongTrial, daWeakTrial] 1 2
        [daStrongTrial, daWeakTrial]
        [daStrongTrial, daWeakTrial] = 2
    ∧ distinctAnchorFloor 2 0
        [daStrongTrial, daStrongTrial₂] 0
        [daStrongTrial, daStrongTrial₂]
        [daStrongTrial, daStrongTrial₂] 1 2
        [daStrongTrial, daStrongTrial₂]
        [daStrongTrial, daStrongTrial₂] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms distinctAnchorFloor_of_nodup
#print axioms distinctAnchorFloor_eq_zero_of_dup
#print axioms distinctAnchorFloor_le_exactRoster
#print axioms distinctAnchorFloor_le_orderFree
#print axioms distinctAnchor_perm_declared_of_covered
#print axioms distinctAnchor₂_perm_declared_of_covered
#print axioms distinctAnchor_lengths_eq_of_covered
#print axioms distinctAnchorFloor_of_covered
#print axioms
  distinctAnchorFloor_eq_zero_of_missing_report
#print axioms distinctAnchorFloor_append_le_of_covered
#print axioms distinctAnchorFloor_perm_l
#print axioms distinctAnchorFloor_perm_roster
#print axioms distinctAnchorFloor_perm_declared
#print axioms distinct_anchor_floor_concrete
