import SeparatedAnchorFloorGate

/-! Phase 261: Triple-anchor floor gate —
Phase 260 requires two duplicate-free anchors at
strictly separated times, each a permutation of
the declared universe. But two anchorings can be
one operator lodging the same manifest twice: a
single compromised or careless anchoring path
still controls the whole pre-result record.
Phase 261 adds a third anchor, stamped strictly
after the second and strictly before lodgement,
itself duplicate-free, non-empty, covering the
whole declaration and contained in it, so under
the covered conditions all three anchors are
permutations of the declaration
(`tripleAnchor₃_perm_declared_of_covered`) and
the five stamps form a strict chain
(`tripleAnchor_chain_of_covered`). A third anchor
that is mistimed, duplicated, incomplete,
overfull, or empty collapses the quote to 0,
and the quote never exceeds Phase 260's — this
only tightens.

Honest limits, proved concretely
(`triple_anchor_floor_concrete`): the full
two-identity universe with three separated
anchors (0, 1, 2; lodged 3, results 4) at
minimum 2 quotes 2; a duplicated third anchor
quotes 0 here while Phase 260 quoted 2, as does
stamping the third anchor at the second anchor's
instant; but two strong identities with three
anchors still quote 7, so this gate proves three
supplied lists agree with the declaration at
three strictly ordered supplied times, not that
the anchors are independent, authentic, or
honestly timestamped, or that the universe is
complete. Anchor independence, authenticity and
completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no such trial has run against one, and no
lower-cost, margin, or superiority claim is made. -/

/-- The triple-anchor quote: the Phase 260
    separated-anchor floor when a third anchor,
    stamped strictly after the second and strictly
    before lodgement, is duplicate-free, non-empty,
    covers the declaration and is contained in it;
    otherwise 0. -/
def tripleAnchorFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if anchorTime₂ < anchorTime₃
      ∧ anchorTime₃ < lodgeTime
      ∧ anchored₃.Nodup
      ∧ (∀ p ∈ declared, p ∈ anchored₃)
      ∧ (∀ p ∈ anchored₃, p ∈ declared)
      ∧ anchored₃ ≠ [] then
    separatedAnchorFloor minSize anchorTime anchored
      anchorTime₂ anchored₂ declared lodgeTime
      resultTime roster l
  else 0

/-- A valid third anchor quotes exactly Phase 260. -/
theorem tripleAnchorFloor_of_triple
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hsep₃ : anchorTime₂ < anchorTime₃)
    (hseq₃ : anchorTime₃ < lodgeTime)
    (ha₃ : anchored₃.Nodup)
    (hfull₃ : ∀ p ∈ declared, p ∈ anchored₃)
    (hasub₃ : ∀ p ∈ anchored₃, p ∈ declared)
    (hane₃ : anchored₃ ≠ []) :
    tripleAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = separatedAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  unfold tripleAnchorFloor
  rw [if_pos ⟨hsep₃, hseq₃, ha₃, hfull₃, hasub₃,
    hane₃⟩]

/-- A mistimed, duplicated, incomplete, overfull,
    or empty third anchor collapses the quote. -/
theorem tripleAnchorFloor_eq_zero_of_bad_third
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hbad : ¬ anchorTime₂ < anchorTime₃
      ∨ ¬ anchorTime₃ < lodgeTime
      ∨ ¬ anchored₃.Nodup
      ∨ ¬ (∀ p ∈ declared, p ∈ anchored₃)
      ∨ ¬ (∀ p ∈ anchored₃, p ∈ declared)
      ∨ ¬ anchored₃ ≠ []) :
    tripleAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l = 0 := by
  unfold tripleAnchorFloor
  rw [if_neg]
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  cases hbad with
  | inl h => exact h h1
  | inr h => cases h with
    | inl h => exact h h2
    | inr h => cases h with
      | inl h => exact h h3
      | inr h => cases h with
        | inl h => exact h h4
        | inr h => cases h with
          | inl h => exact h h5
          | inr h => exact h h6

/-- The third anchor only tightens: never above
    Phase 260. -/
theorem tripleAnchorFloor_le_separatedAnchor
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    tripleAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      ≤ separatedAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  unfold tripleAnchorFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem tripleAnchorFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    tripleAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (tripleAnchorFloor_le_separatedAnchor
      _ _ _ _ _ _ _ _ _ _ _ _)
    (separatedAnchorFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _)

/-- The new content: under the covered conditions
    the five stamps form a strict chain — first,
    second and third anchors, lodgement, results,
    each strictly after the previous. -/
theorem tripleAnchor_chain_of_covered
    {anchorTime anchorTime₂ anchorTime₃ lodgeTime
      resultTime : Nat}
    (hsep : anchorTime < anchorTime₂)
    (hsep₃ : anchorTime₂ < anchorTime₃)
    (hseq₃ : anchorTime₃ < lodgeTime)
    (ht : lodgeTime < resultTime) :
    anchorTime < anchorTime₂
      ∧ anchorTime₂ < anchorTime₃
      ∧ anchorTime₃ < lodgeTime
      ∧ lodgeTime < resultTime
      ∧ anchorTime < resultTime :=
  ⟨hsep, hsep₃, hseq₃, ht,
   Nat.lt_trans hsep
     (Nat.lt_trans hsep₃ (Nat.lt_trans hseq₃ ht))⟩

/-- Each separation is at least one whole tick. -/
theorem tripleAnchor_gap
    {anchorTime₂ anchorTime₃ lodgeTime : Nat}
    (hsep₃ : anchorTime₂ < anchorTime₃)
    (hseq₃ : anchorTime₃ < lodgeTime) :
    anchorTime₂ + 1 ≤ anchorTime₃
      ∧ anchorTime₃ + 1 ≤ lodgeTime :=
  ⟨hsep₃, hseq₃⟩

/-- Under the covered conditions the third anchor
    is a permutation of the declaration, like the
    first two. -/
theorem tripleAnchor₃_perm_declared_of_covered
    {anchored₃ declared : List TaggedTrial}
    (hfull₃ : ∀ p ∈ declared, p ∈ anchored₃)
    (hasub₃ : ∀ p ∈ anchored₃, p ∈ declared)
    (ha₃ : anchored₃.Nodup) (hdnd : declared.Nodup) :
    List.Perm anchored₃ declared :=
  (List.perm_ext_iff_of_nodup ha₃ hdnd).mpr
    (fun p => ⟨fun hp => hasub₃ p hp,
      fun hp => hfull₃ p hp⟩)

/-- So the third anchor's length is the declared
    universe size, not an inflated count. -/
theorem tripleAnchor₃_length_eq_of_covered
    {anchored₃ declared : List TaggedTrial}
    (hfull₃ : ∀ p ∈ declared, p ∈ anchored₃)
    (hasub₃ : ∀ p ∈ anchored₃, p ∈ declared)
    (ha₃ : anchored₃.Nodup) (hdnd : declared.Nodup) :
    anchored₃.length = declared.length :=
  (tripleAnchor₃_perm_declared_of_covered hfull₃
    hasub₃ ha₃ hdnd).length_eq

/-- Three separated anchors, exact roster and
    report, fully anchored, identity-distinct, at
    minimum size, anchors before lodgement before
    results, anchored, complete, covered,
    duplicate-free: quotes exactly the order-free
    floor (liveness). -/
theorem tripleAnchorFloor_of_covered
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hsep : anchorTime < anchorTime₂)
    (hsep₃ : anchorTime₂ < anchorTime₃)
    (hseq₃ : anchorTime₃ < lodgeTime)
    (ha : anchored.Nodup) (ha₂ : anchored₂.Nodup)
    (ha₃ : anchored₃.Nodup)
    (hfull₃ : ∀ p ∈ declared, p ∈ anchored₃)
    (hasub₃ : ∀ p ∈ anchored₃, p ∈ declared)
    (hane₃ : anchored₃ ≠ [])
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
    tripleAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [tripleAnchorFloor_of_triple hsep₃ hseq₃ ha₃
    hfull₃ hasub₃ hane₃]
  exact separatedAnchorFloor_of_covered hsep ha ha₂
    hexactR hlnd hexact hfull hfull₂ hid hsize hdnd
    hseq hseq₂ ht hane hasub hane₂ hasub₂ hune hsub
    hne hnd hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem tripleAnchorFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    tripleAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l = 0 := by
  unfold tripleAnchorFloor
  split
  · exact
      separatedAnchorFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Once triple-anchored, exact, covered and
    duplicate-free, appending further rostered
    records (keeping the report duplicate-free)
    never raises the quote. -/
theorem tripleAnchorFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l
      extra : List TaggedTrial}
    (hsep : anchorTime < anchorTime₂)
    (hsep₃ : anchorTime₂ < anchorTime₃)
    (hseq₃ : anchorTime₃ < lodgeTime)
    (ha : anchored.Nodup) (ha₂ : anchored₂.Nodup)
    (ha₃ : anchored₃.Nodup)
    (hfull₃ : ∀ p ∈ declared, p ∈ anchored₃)
    (hasub₃ : ∀ p ∈ anchored₃, p ∈ declared)
    (hane₃ : anchored₃ ≠ [])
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
    tripleAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster
        (l ++ extra)
      ≤ tripleAnchorFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster l := by
  rw [tripleAnchorFloor_of_triple hsep₃ hseq₃ ha₃
        hfull₃ hasub₃ hane₃,
      tripleAnchorFloor_of_triple hsep₃ hseq₃ ha₃
        hfull₃ hasub₃ hane₃]
  exact separatedAnchorFloor_append_le_of_covered
    hsep ha ha₂ hexactR hlnd hlend hexact hextra
    hfull hfull₂ hid hsize hdnd hseq hseq₂ ht hane
    hasub hane₂ hasub₂ hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem tripleAnchorFloor_perm_l
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    tripleAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = tripleAnchorFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster m := by
  unfold tripleAnchorFloor
  split
  · exact separatedAnchorFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem tripleAnchorFloor_perm_roster
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster
      roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    tripleAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = tripleAnchorFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster' l := by
  unfold tripleAnchorFloor
  split
  · exact separatedAnchorFloor_perm_roster h
  · rfl

/-- Reordering the third anchor cannot move it:
    only its membership, not its order, is checked. -/
theorem tripleAnchorFloor_perm_anchored₃
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ anchored₃' declared
      roster l : List TaggedTrial}
    (h : List.Perm anchored₃ anchored₃') :
    tripleAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = tripleAnchorFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃'
          declared lodgeTime resultTime roster l := by
  unfold tripleAnchorFloor
  by_cases hcond : anchorTime₂ < anchorTime₃
      ∧ anchorTime₃ < lodgeTime
      ∧ anchored₃.Nodup
      ∧ (∀ p ∈ declared, p ∈ anchored₃)
      ∧ (∀ p ∈ anchored₃, p ∈ declared)
      ∧ anchored₃ ≠ []
  · rw [if_pos hcond, if_pos]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcond
    exact ⟨h1, h2, h.nodup_iff.mp h3,
      fun p hp => h.mem_iff.mp (h4 p hp),
      fun p hp => h5 p (h.mem_iff.mpr hp),
      fun hnil => h6 (List.length_eq_zero_iff.mp (by
        have hlen := h.length_eq
        rw [hnil] at hlen
        exact hlen))⟩
  · rw [if_neg hcond, if_neg]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact hcond ⟨h1, h2, h.nodup_iff.mpr h3,
      fun p hp => h.mem_iff.mpr (h4 p hp),
      fun p hp => h5 p (h.mem_iff.mp hp),
      fun hnil => h6 (List.length_eq_zero_iff.mp (by
        have hlen := h.length_eq
        rw [hnil] at hlen
        exact hlen.symm))⟩

private abbrev taStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev taStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev taWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full two-identity
    universe with three separated anchors at
    minimum 2 quotes 2; a duplicated third anchor
    quotes 0 here while Phase 260 quoted 2, as
    does a third anchor stamped at the second
    anchor's instant; two strong identities with
    three anchors still quote 7, so anchor
    independence and timestamp authenticity remain
    outside this gate. -/
theorem triple_anchor_floor_concrete :
    tripleAnchorFloor 2 0
        [taStrongTrial, taWeakTrial] 1
        [taStrongTrial, taWeakTrial] 2
        [taStrongTrial, taWeakTrial]
        [taStrongTrial, taWeakTrial] 3 4
        [taStrongTrial, taWeakTrial]
        [taStrongTrial, taWeakTrial] = 2
    ∧ tripleAnchorFloor 2 0
        [taStrongTrial, taWeakTrial] 1
        [taStrongTrial, taWeakTrial] 2
        [taStrongTrial, taStrongTrial]
        [taStrongTrial, taWeakTrial] 3 4
        [taStrongTrial, taWeakTrial]
        [taStrongTrial, taWeakTrial] = 0
    ∧ separatedAnchorFloor 2 0
        [taStrongTrial, taWeakTrial] 1
        [taStrongTrial, taWeakTrial]
        [taStrongTrial, taWeakTrial] 2 3
        [taStrongTrial, taWeakTrial]
        [taStrongTrial, taWeakTrial] = 2
    ∧ tripleAnchorFloor 2 0
        [taStrongTrial, taWeakTrial] 1
        [taStrongTrial, taWeakTrial] 1
        [taStrongTrial, taWeakTrial]
        [taStrongTrial, taWeakTrial] 2 3
        [taStrongTrial, taWeakTrial]
        [taStrongTrial, taWeakTrial] = 0
    ∧ tripleAnchorFloor 2 0
        [taStrongTrial, taStrongTrial₂] 1
        [taStrongTrial, taStrongTrial₂] 2
        [taStrongTrial, taStrongTrial₂]
        [taStrongTrial, taStrongTrial₂] 3 4
        [taStrongTrial, taStrongTrial₂]
        [taStrongTrial, taStrongTrial₂] = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms tripleAnchorFloor_of_triple
#print axioms tripleAnchorFloor_eq_zero_of_bad_third
#print axioms tripleAnchorFloor_le_separatedAnchor
#print axioms tripleAnchorFloor_le_orderFree
#print axioms tripleAnchor_chain_of_covered
#print axioms tripleAnchor_gap
#print axioms tripleAnchor₃_perm_declared_of_covered
#print axioms tripleAnchor₃_length_eq_of_covered
#print axioms tripleAnchorFloor_of_covered
#print axioms
  tripleAnchorFloor_eq_zero_of_missing_report
#print axioms tripleAnchorFloor_append_le_of_covered
#print axioms tripleAnchorFloor_perm_l
#print axioms tripleAnchorFloor_perm_roster
#print axioms tripleAnchorFloor_perm_anchored₃
#print axioms triple_anchor_floor_concrete
