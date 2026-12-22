import TripleAnchorFloorGate

/-! Phase 262: Non-copy anchor floor gate —
Phase 261 requires three duplicate-free anchors
at strictly separated times, each a permutation
of the declared universe. But the third anchor
can be a verbatim copy of the first or second
list: the same operator re-lodging byte-identical
content at a later supplied time passes. Phase
262 additionally requires the third anchor list
to differ, as a list, from both earlier anchor
lists (`nonCopyAnchorFloor_of_noncopy`); a
verbatim copy of either collapses the quote to
0 (`nonCopyAnchorFloor_eq_zero_of_copy`), and
the quote never exceeds Phase 261's — this only
tightens. A positive quote therefore certifies
the third list was not a verbatim copy
(`nonCopy_of_pos`).

Honest limits, proved concretely
(`non_copy_anchor_floor_concrete`): the full
two-identity universe with anchors at 0, 1, 2
(lodged 3, results 4), the third anchor listing
the same records in reverse order, at minimum 2
quotes 2; the third anchor as a verbatim copy
quotes 0 here while Phase 261 quoted 2; but two
strong identities with a reordered third anchor
still quote 7, so this gate proves only that the
third supplied list is not byte-identical to an
earlier one — reordering a copy evades it
entirely. It does not prove the anchors are
independent, authentic, or honestly timestamped,
or that the universe is complete. Anchor
independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks,
honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- The non-copy quote: the Phase 261
    triple-anchor floor when the third anchor
    list differs from both earlier anchor lists;
    otherwise 0. -/
def nonCopyAnchorFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if anchored₃ ≠ anchored ∧ anchored₃ ≠ anchored₂
  then
    tripleAnchorFloor minSize anchorTime anchored
      anchorTime₂ anchored₂ anchorTime₃ anchored₃
      declared lodgeTime resultTime roster l
  else 0

/-- A non-copy third anchor quotes exactly
    Phase 261. -/
theorem nonCopyAnchorFloor_of_noncopy
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hne₁ : anchored₃ ≠ anchored)
    (hne₂ : anchored₃ ≠ anchored₂) :
    nonCopyAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = tripleAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ anchorTime₃
          anchored₃ declared lodgeTime resultTime
          roster l := by
  unfold nonCopyAnchorFloor
  rw [if_pos ⟨hne₁, hne₂⟩]

/-- A third anchor that verbatim copies either
    earlier anchor collapses the quote. -/
theorem nonCopyAnchorFloor_eq_zero_of_copy
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hcopy : anchored₃ = anchored
      ∨ anchored₃ = anchored₂) :
    nonCopyAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l = 0 := by
  unfold nonCopyAnchorFloor
  rw [if_neg]
  rintro ⟨h1, h2⟩
  cases hcopy with
  | inl h => exact h1 h
  | inr h => exact h2 h

/-- The non-copy check only tightens: never above
    Phase 261. -/
theorem nonCopyAnchorFloor_le_tripleAnchor
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    nonCopyAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      ≤ tripleAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ anchorTime₃
          anchored₃ declared lodgeTime resultTime
          roster l := by
  unfold nonCopyAnchorFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem nonCopyAnchorFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    nonCopyAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (nonCopyAnchorFloor_le_tripleAnchor
      _ _ _ _ _ _ _ _ _ _ _ _)
    (tripleAnchorFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _ _ _)

/-- The new content: a positive quote certifies
    the third anchor was not a verbatim copy of
    either earlier anchor. -/
theorem nonCopy_of_pos
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < nonCopyAnchorFloor minSize
      anchorTime anchored anchorTime₂ anchored₂
      anchorTime₃ anchored₃ declared lodgeTime
      resultTime roster l) :
    anchored₃ ≠ anchored ∧ anchored₃ ≠ anchored₂ := by
  constructor
  · intro h
    rw [nonCopyAnchorFloor_eq_zero_of_copy
      (Or.inl h)] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro h
    rw [nonCopyAnchorFloor_eq_zero_of_copy
      (Or.inr h)] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Non-copy triple anchors, exact roster and
    report, fully anchored, identity-distinct, at
    minimum size, anchors before lodgement before
    results, anchored, complete, covered,
    duplicate-free: quotes exactly the order-free
    floor (liveness). -/
theorem nonCopyAnchorFloor_of_covered
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hne₁ : anchored₃ ≠ anchored)
    (hne₂ : anchored₃ ≠ anchored₂)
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
    nonCopyAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [nonCopyAnchorFloor_of_noncopy hne₁ hne₂]
  exact tripleAnchorFloor_of_covered hsep hsep₃
    hseq₃ ha ha₂ ha₃ hfull₃ hasub₃ hane₃ hexactR
    hlnd hexact hfull hfull₂ hid hsize hdnd hseq
    hseq₂ ht hane hasub hane₂ hasub₂ hune hsub
    hne hnd hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem nonCopyAnchorFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    nonCopyAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l = 0 := by
  unfold nonCopyAnchorFloor
  split
  · exact
      tripleAnchorFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Once non-copy, triple-anchored, exact, covered
    and duplicate-free, appending further rostered
    records (keeping the report duplicate-free)
    never raises the quote. -/
theorem nonCopyAnchorFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l
      extra : List TaggedTrial}
    (hne₁ : anchored₃ ≠ anchored)
    (hne₂ : anchored₃ ≠ anchored₂)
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
    nonCopyAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster
        (l ++ extra)
      ≤ nonCopyAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ anchorTime₃
          anchored₃ declared lodgeTime resultTime
          roster l := by
  rw [nonCopyAnchorFloor_of_noncopy hne₁ hne₂,
      nonCopyAnchorFloor_of_noncopy hne₁ hne₂]
  exact tripleAnchorFloor_append_le_of_covered
    hsep hsep₃ hseq₃ ha ha₂ ha₃ hfull₃ hasub₃
    hane₃ hexactR hlnd hlend hexact hextra hfull
    hfull₂ hid hsize hdnd hseq hseq₂ ht hane hasub
    hane₂ hasub₂ hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem nonCopyAnchorFloor_perm_l
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    nonCopyAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = nonCopyAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ anchorTime₃
          anchored₃ declared lodgeTime resultTime
          roster m := by
  unfold nonCopyAnchorFloor
  split
  · exact tripleAnchorFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either.
    (Reordering the third anchor can: order is
    exactly what the non-copy check reads, as the
    concrete example shows.) -/
theorem nonCopyAnchorFloor_perm_roster
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster
      roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    nonCopyAnchorFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = nonCopyAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ anchorTime₃
          anchored₃ declared lodgeTime resultTime
          roster' l := by
  unfold nonCopyAnchorFloor
  split
  · exact tripleAnchorFloor_perm_roster h
  · rfl

private abbrev ncStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev ncStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev ncWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full two-identity
    universe, third anchor reordered, quotes 2;
    third anchor a verbatim copy quotes 0 here
    while Phase 261 quoted 2; two strong
    identities with a reordered third anchor still
    quote 7, so reordering a copy evades this gate
    and anchor independence remains outside it. -/
theorem non_copy_anchor_floor_concrete :
    nonCopyAnchorFloor 2 0
        [ncStrongTrial, ncWeakTrial] 1
        [ncStrongTrial, ncWeakTrial] 2
        [ncWeakTrial, ncStrongTrial]
        [ncStrongTrial, ncWeakTrial] 3 4
        [ncStrongTrial, ncWeakTrial]
        [ncStrongTrial, ncWeakTrial] = 2
    ∧ nonCopyAnchorFloor 2 0
        [ncStrongTrial, ncWeakTrial] 1
        [ncStrongTrial, ncWeakTrial] 2
        [ncStrongTrial, ncWeakTrial]
        [ncStrongTrial, ncWeakTrial] 3 4
        [ncStrongTrial, ncWeakTrial]
        [ncStrongTrial, ncWeakTrial] = 0
    ∧ tripleAnchorFloor 2 0
        [ncStrongTrial, ncWeakTrial] 1
        [ncStrongTrial, ncWeakTrial] 2
        [ncStrongTrial, ncWeakTrial]
        [ncStrongTrial, ncWeakTrial] 3 4
        [ncStrongTrial, ncWeakTrial]
        [ncStrongTrial, ncWeakTrial] = 2
    ∧ nonCopyAnchorFloor 2 0
        [ncStrongTrial, ncStrongTrial₂] 1
        [ncStrongTrial, ncStrongTrial₂] 2
        [ncStrongTrial₂, ncStrongTrial]
        [ncStrongTrial, ncStrongTrial₂] 3 4
        [ncStrongTrial, ncStrongTrial₂]
        [ncStrongTrial, ncStrongTrial₂] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms nonCopyAnchorFloor_of_noncopy
#print axioms nonCopyAnchorFloor_eq_zero_of_copy
#print axioms nonCopyAnchorFloor_le_tripleAnchor
#print axioms nonCopyAnchorFloor_le_orderFree
#print axioms nonCopy_of_pos
#print axioms nonCopyAnchorFloor_of_covered
#print axioms
  nonCopyAnchorFloor_eq_zero_of_missing_report
#print axioms nonCopyAnchorFloor_append_le_of_covered
#print axioms nonCopyAnchorFloor_perm_l
#print axioms nonCopyAnchorFloor_perm_roster
#print axioms non_copy_anchor_floor_concrete
