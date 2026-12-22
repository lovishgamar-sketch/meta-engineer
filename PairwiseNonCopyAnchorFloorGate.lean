import NonCopyAnchorFloorGate

/-! Phase 263: Pairwise non-copy anchor floor
gate — Phase 262 requires the third anchor list
to differ from both earlier anchor lists, but
the first two anchors can still be verbatim
copies of each other: one operator lodging the
same list twice, then a reordering, passes.
Phase 263 additionally requires the first two
anchor lists to differ from each other, so all
three anchor lists are pairwise distinct as
lists (`pairwiseNonCopyAnchorFloor_of_pairwise`);
any verbatim copy among the three pairs
collapses the quote to 0
(`pairwiseNonCopyAnchorFloor_eq_zero_of_copy`),
and the quote never exceeds Phase 262's — this
only tightens. A positive quote therefore
certifies all three lists pairwise distinct
(`pairwiseNonCopy_of_pos`).

Honest limits, proved concretely
(`pairwise_non_copy_anchor_floor_concrete`):
the full three-identity universe with anchors
at 0, 1, 2 (lodged 3, results 4), the three
anchors pairwise distinct reorderings, at
minimum 3 quotes 2; the first two anchors as
verbatim copies quotes 0 here while Phase 262
quoted 2; but three strong identities with
pairwise distinct reorderings still quote 7,
so this gate proves only that no two supplied
anchor lists are byte-identical — one operator
reordering the same records three ways evades
it entirely. It does not prove the anchors are
independent, authentic, or honestly
timestamped, or that the universe is complete.
Anchor independence, authenticity and
completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier
LLM, no such trial has run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- The pairwise non-copy quote: the Phase 262
    non-copy floor when all three anchor lists
    are pairwise distinct; otherwise 0. -/
def pairwiseNonCopyAnchorFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if anchored ≠ anchored₂
      ∧ anchored₃ ≠ anchored
      ∧ anchored₃ ≠ anchored₂
  then
    nonCopyAnchorFloor minSize anchorTime anchored
      anchorTime₂ anchored₂ anchorTime₃ anchored₃
      declared lodgeTime resultTime roster l
  else 0

/-- Pairwise distinct anchors quote exactly
    Phase 262. -/
theorem pairwiseNonCopyAnchorFloor_of_pairwise
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hne₁₂ : anchored ≠ anchored₂)
    (hne₁ : anchored₃ ≠ anchored)
    (hne₂ : anchored₃ ≠ anchored₂) :
    pairwiseNonCopyAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime
        roster l
      = nonCopyAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ anchorTime₃
          anchored₃ declared lodgeTime resultTime
          roster l := by
  unfold pairwiseNonCopyAnchorFloor
  rw [if_pos ⟨hne₁₂, hne₁, hne₂⟩]

/-- A verbatim copy in any of the three anchor
    pairs collapses the quote. -/
theorem pairwiseNonCopyAnchorFloor_eq_zero_of_copy
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hcopy : anchored = anchored₂
      ∨ anchored₃ = anchored
      ∨ anchored₃ = anchored₂) :
    pairwiseNonCopyAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime
        roster l = 0 := by
  unfold pairwiseNonCopyAnchorFloor
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  cases hcopy with
  | inl h => exact h1 h
  | inr h =>
    cases h with
    | inl h => exact h2 h
    | inr h => exact h3 h

/-- The pairwise check only tightens: never above
    Phase 262. -/
theorem pairwiseNonCopyAnchorFloor_le_nonCopyAnchor
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    pairwiseNonCopyAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime
        roster l
      ≤ nonCopyAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ anchorTime₃
          anchored₃ declared lodgeTime resultTime
          roster l := by
  unfold pairwiseNonCopyAnchorFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem pairwiseNonCopyAnchorFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    pairwiseNonCopyAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime
        roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (pairwiseNonCopyAnchorFloor_le_nonCopyAnchor
      _ _ _ _ _ _ _ _ _ _ _ _)
    (nonCopyAnchorFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _ _ _)

/-- The new content: a positive quote certifies
    all three anchor lists pairwise distinct —
    in particular the first two, which Phase 262
    left unchecked. -/
theorem pairwiseNonCopy_of_pos
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < pairwiseNonCopyAnchorFloor minSize
      anchorTime anchored anchorTime₂ anchored₂
      anchorTime₃ anchored₃ declared lodgeTime
      resultTime roster l) :
    anchored ≠ anchored₂
      ∧ anchored₃ ≠ anchored
      ∧ anchored₃ ≠ anchored₂ := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · rw [pairwiseNonCopyAnchorFloor_eq_zero_of_copy
      (Or.inl h)] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [pairwiseNonCopyAnchorFloor_eq_zero_of_copy
      (Or.inr (Or.inl h))] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [pairwiseNonCopyAnchorFloor_eq_zero_of_copy
      (Or.inr (Or.inr h))] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Pairwise non-copy triple anchors, exact roster
    and report, fully anchored, identity-distinct,
    at minimum size, anchors before lodgement
    before results, anchored, complete, covered,
    duplicate-free: quotes exactly the order-free
    floor (liveness). -/
theorem pairwiseNonCopyAnchorFloor_of_covered
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hne₁₂ : anchored ≠ anchored₂)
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
    pairwiseNonCopyAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime
        roster l
      = orderFreeFloor l := by
  rw [pairwiseNonCopyAnchorFloor_of_pairwise
    hne₁₂ hne₁ hne₂]
  exact nonCopyAnchorFloor_of_covered hne₁ hne₂
    hsep hsep₃ hseq₃ ha ha₂ ha₃ hfull₃ hasub₃
    hane₃ hexactR hlnd hexact hfull hfull₂ hid
    hsize hdnd hseq hseq₂ ht hane hasub hane₂
    hasub₂ hune hsub hne hnd hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem
    pairwiseNonCopyAnchorFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    pairwiseNonCopyAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime
        roster l = 0 := by
  unfold pairwiseNonCopyAnchorFloor
  split
  · exact
      nonCopyAnchorFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Once pairwise non-copy, triple-anchored, exact,
    covered and duplicate-free, appending further
    rostered records (keeping the report
    duplicate-free) never raises the quote. -/
theorem pairwiseNonCopyAnchorFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l
      extra : List TaggedTrial}
    (hne₁₂ : anchored ≠ anchored₂)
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
    pairwiseNonCopyAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime
        roster (l ++ extra)
      ≤ pairwiseNonCopyAnchorFloor minSize
          anchorTime anchored anchorTime₂ anchored₂
          anchorTime₃ anchored₃ declared lodgeTime
          resultTime roster l := by
  rw [pairwiseNonCopyAnchorFloor_of_pairwise
        hne₁₂ hne₁ hne₂,
      pairwiseNonCopyAnchorFloor_of_pairwise
        hne₁₂ hne₁ hne₂]
  exact nonCopyAnchorFloor_append_le_of_covered
    hne₁ hne₂ hsep hsep₃ hseq₃ ha ha₂ ha₃ hfull₃
    hasub₃ hane₃ hexactR hlnd hlend hexact hextra
    hfull hfull₂ hid hsize hdnd hseq hseq₂ ht hane
    hasub hane₂ hasub₂ hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem pairwiseNonCopyAnchorFloor_perm_l
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    pairwiseNonCopyAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime
        roster l
      = pairwiseNonCopyAnchorFloor minSize
          anchorTime anchored anchorTime₂ anchored₂
          anchorTime₃ anchored₃ declared lodgeTime
          resultTime roster m := by
  unfold pairwiseNonCopyAnchorFloor
  split
  · exact nonCopyAnchorFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either.
    (Reordering an anchor can: order is exactly
    what the pairwise check reads, as the concrete
    example shows.) -/
theorem pairwiseNonCopyAnchorFloor_perm_roster
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster
      roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    pairwiseNonCopyAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime
        roster l
      = pairwiseNonCopyAnchorFloor minSize
          anchorTime anchored anchorTime₂ anchored₂
          anchorTime₃ anchored₃ declared lodgeTime
          resultTime roster' l := by
  unfold pairwiseNonCopyAnchorFloor
  split
  · exact nonCopyAnchorFloor_perm_roster h
  · rfl

private abbrev pwStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev pwStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev pwStrongTrial₃ : TaggedTrial :=
  (4, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev pwWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full
    three-identity universe, three pairwise
    distinct anchor reorderings, quotes 2; first
    two anchors verbatim copies quotes 0 here
    while Phase 262 quoted 2; three strong
    identities with pairwise distinct reorderings
    still quote 7, so reordering one operator's
    records three ways evades this gate and anchor
    independence remains outside it. -/
theorem pairwise_non_copy_anchor_floor_concrete :
    pairwiseNonCopyAnchorFloor 3 0
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] 1
        [pwWeakTrial, pwStrongTrial, pwStrongTrial₂] 2
        [pwWeakTrial, pwStrongTrial₂, pwStrongTrial]
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] 3 4
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂]
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] = 2
    ∧ pairwiseNonCopyAnchorFloor 3 0
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] 1
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] 2
        [pwWeakTrial, pwStrongTrial, pwStrongTrial₂]
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] 3 4
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂]
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] = 0
    ∧ nonCopyAnchorFloor 3 0
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] 1
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] 2
        [pwWeakTrial, pwStrongTrial, pwStrongTrial₂]
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] 3 4
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂]
        [pwStrongTrial, pwWeakTrial, pwStrongTrial₂] = 2
    ∧ pairwiseNonCopyAnchorFloor 3 0
        [pwStrongTrial, pwStrongTrial₂, pwStrongTrial₃] 1
        [pwStrongTrial₂, pwStrongTrial, pwStrongTrial₃] 2
        [pwStrongTrial₂, pwStrongTrial₃, pwStrongTrial]
        [pwStrongTrial, pwStrongTrial₂, pwStrongTrial₃] 3 4
        [pwStrongTrial, pwStrongTrial₂, pwStrongTrial₃]
        [pwStrongTrial, pwStrongTrial₂, pwStrongTrial₃]
        = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms pairwiseNonCopyAnchorFloor_of_pairwise
#print axioms
  pairwiseNonCopyAnchorFloor_eq_zero_of_copy
#print axioms
  pairwiseNonCopyAnchorFloor_le_nonCopyAnchor
#print axioms pairwiseNonCopyAnchorFloor_le_orderFree
#print axioms pairwiseNonCopy_of_pos
#print axioms pairwiseNonCopyAnchorFloor_of_covered
#print axioms
  pairwiseNonCopyAnchorFloor_eq_zero_of_missing_report
#print axioms
  pairwiseNonCopyAnchorFloor_append_le_of_covered
#print axioms pairwiseNonCopyAnchorFloor_perm_l
#print axioms pairwiseNonCopyAnchorFloor_perm_roster
#print axioms pairwise_non_copy_anchor_floor_concrete
