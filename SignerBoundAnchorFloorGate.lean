import PairwiseNonCopyAnchorFloorGate

/-! Phase 264: Signer-bound anchor floor gate —
Phase 263 requires the three anchor lists to be
pairwise distinct as lists, but nothing binds an
anchor to who lodged it: one operator can lodge
all three reorderings under one identity and
pass. Phase 264 additionally requires the three
anchors to carry pairwise distinct claimed signer
ids (`signerBoundAnchorFloor_of_signers`); any
repeated signer collapses the quote to 0
(`signerBoundAnchorFloor_eq_zero_of_same_signer`),
and the quote never exceeds Phase 263's — this
only tightens. A positive quote therefore
certifies three pairwise distinct claimed signer
ids (`signers_of_pos`), which Phase 263 could not
say at all.

Honest limits, proved concretely
(`signer_bound_anchor_floor_concrete`): the full
three-identity universe with anchors at 0, 1, 2
(lodged 3, results 4), three pairwise distinct
reorderings under signers 10, 20, 30, at minimum
3 quotes 2; the same lists with the first two
anchors under one signer quote 0 here while Phase
263 quoted 2; but three strong identities under
three distinct signer ids still quote 7, so this
gate proves only that the supplied signer ids
differ — one operator minting three ids evades it
entirely, and it does not prove the ids belong to
independent, authentic signers, that a signer
really attested to its anchor (signature
verification and binding), or that the universe
is complete. Signer authenticity and independence,
signature binding, anchor independence,
authenticity and completeness, timestamp
authenticity, identity authenticity, minimum
choice, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- The signer-bound quote: the Phase 263 pairwise
    non-copy floor when the three anchors carry
    pairwise distinct claimed signer ids;
    otherwise 0. -/
def signerBoundAnchorFloor (signer signer₂ signer₃ : Nat)
    (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if signer ≠ signer₂
      ∧ signer₃ ≠ signer
      ∧ signer₃ ≠ signer₂
  then
    pairwiseNonCopyAnchorFloor minSize anchorTime
      anchored anchorTime₂ anchored₂ anchorTime₃
      anchored₃ declared lodgeTime resultTime
      roster l
  else 0

/-- Pairwise distinct signers quote exactly
    Phase 263. -/
theorem signerBoundAnchorFloor_of_signers
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hs₁₂ : signer ≠ signer₂)
    (hs₁ : signer₃ ≠ signer)
    (hs₂ : signer₃ ≠ signer₂) :
    signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = pairwiseNonCopyAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ anchorTime₃
          anchored₃ declared lodgeTime resultTime
          roster l := by
  unfold signerBoundAnchorFloor
  rw [if_pos ⟨hs₁₂, hs₁, hs₂⟩]

/-- A repeated signer in any of the three anchor
    pairs collapses the quote. -/
theorem signerBoundAnchorFloor_eq_zero_of_same_signer
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hsame : signer = signer₂
      ∨ signer₃ = signer
      ∨ signer₃ = signer₂) :
    signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l = 0 := by
  unfold signerBoundAnchorFloor
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  cases hsame with
  | inl h => exact h1 h
  | inr h =>
    cases h with
    | inl h => exact h2 h
    | inr h => exact h3 h

/-- The signer check only tightens: never above
    Phase 263. -/
theorem signerBoundAnchorFloor_le_pairwiseNonCopy
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      ≤ pairwiseNonCopyAnchorFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ anchorTime₃
          anchored₃ declared lodgeTime resultTime
          roster l := by
  unfold signerBoundAnchorFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem signerBoundAnchorFloor_le_orderFree
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (signerBoundAnchorFloor_le_pairwiseNonCopy
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (pairwiseNonCopyAnchorFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _ _ _)

/-- The new content: a positive quote certifies
    three pairwise distinct claimed signer ids. -/
theorem signers_of_pos
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < signerBoundAnchorFloor signer signer₂
      signer₃ minSize anchorTime anchored anchorTime₂
      anchored₂ anchorTime₃ anchored₃ declared
      lodgeTime resultTime roster l) :
    signer ≠ signer₂
      ∧ signer₃ ≠ signer
      ∧ signer₃ ≠ signer₂ := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · rw [signerBoundAnchorFloor_eq_zero_of_same_signer
      (Or.inl h)] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [signerBoundAnchorFloor_eq_zero_of_same_signer
      (Or.inr (Or.inl h))] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [signerBoundAnchorFloor_eq_zero_of_same_signer
      (Or.inr (Or.inr h))] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Signer-bound, pairwise non-copy triple anchors,
    exact roster and report, fully anchored,
    identity-distinct, at minimum size, anchors
    before lodgement before results, anchored,
    complete, covered, duplicate-free: quotes
    exactly the order-free floor (liveness). -/
theorem signerBoundAnchorFloor_of_covered
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hs₁₂ : signer ≠ signer₂)
    (hs₁ : signer₃ ≠ signer)
    (hs₂ : signer₃ ≠ signer₂)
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
    signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [signerBoundAnchorFloor_of_signers hs₁₂ hs₁ hs₂]
  exact pairwiseNonCopyAnchorFloor_of_covered
    hne₁₂ hne₁ hne₂ hsep hsep₃ hseq₃ ha ha₂ ha₃
    hfull₃ hasub₃ hane₃ hexactR hlnd hexact hfull
    hfull₂ hid hsize hdnd hseq hseq₂ ht hane hasub
    hane₂ hasub₂ hune hsub hne hnd hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem
    signerBoundAnchorFloor_eq_zero_of_missing_report
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l = 0 := by
  unfold signerBoundAnchorFloor
  split
  · exact
      pairwiseNonCopyAnchorFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Once signer-bound, pairwise non-copy,
    triple-anchored, exact, covered and
    duplicate-free, appending further rostered
    records (keeping the report duplicate-free)
    never raises the quote. -/
theorem signerBoundAnchorFloor_append_le_of_covered
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l
      extra : List TaggedTrial}
    (hs₁₂ : signer ≠ signer₂)
    (hs₁ : signer₃ ≠ signer)
    (hs₂ : signer₃ ≠ signer₂)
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
    signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster (l ++ extra)
      ≤ signerBoundAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l := by
  rw [signerBoundAnchorFloor_of_signers hs₁₂ hs₁ hs₂,
      signerBoundAnchorFloor_of_signers hs₁₂ hs₁ hs₂]
  exact pairwiseNonCopyAnchorFloor_append_le_of_covered
    hne₁₂ hne₁ hne₂ hsep hsep₃ hseq₃ ha ha₂ ha₃
    hfull₃ hasub₃ hane₃ hexactR hlnd hlend hexact
    hextra hfull hfull₂ hid hsize hdnd hseq hseq₂ ht
    hane hasub hane₂ hasub₂ hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem signerBoundAnchorFloor_perm_l
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerBoundAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster m := by
  unfold signerBoundAnchorFloor
  split
  · exact pairwiseNonCopyAnchorFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem signerBoundAnchorFloor_perm_roster
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster
      roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerBoundAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster' l := by
  unfold signerBoundAnchorFloor
  split
  · exact pairwiseNonCopyAnchorFloor_perm_roster h
  · rfl

private abbrev sbStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev sbStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev sbStrongTrial₃ : TaggedTrial :=
  (4, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev sbWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full
    three-identity universe, three pairwise
    distinct reorderings under signers 10, 20, 30,
    quotes 2; first two anchors under one signer
    quotes 0 here while Phase 263 quoted 2; three
    strong identities under three distinct signer
    ids still quote 7, so one operator minting
    three ids evades this gate and signer
    independence remains outside it. -/
theorem signer_bound_anchor_floor_concrete :
    signerBoundAnchorFloor 10 20 30 3 0
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂] 1
        [sbWeakTrial, sbStrongTrial, sbStrongTrial₂] 2
        [sbWeakTrial, sbStrongTrial₂, sbStrongTrial]
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂] 3 4
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂]
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂] = 2
    ∧ signerBoundAnchorFloor 10 10 30 3 0
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂] 1
        [sbWeakTrial, sbStrongTrial, sbStrongTrial₂] 2
        [sbWeakTrial, sbStrongTrial₂, sbStrongTrial]
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂] 3 4
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂]
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂] = 0
    ∧ pairwiseNonCopyAnchorFloor 3 0
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂] 1
        [sbWeakTrial, sbStrongTrial, sbStrongTrial₂] 2
        [sbWeakTrial, sbStrongTrial₂, sbStrongTrial]
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂] 3 4
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂]
        [sbStrongTrial, sbWeakTrial, sbStrongTrial₂] = 2
    ∧ signerBoundAnchorFloor 10 20 30 3 0
        [sbStrongTrial, sbStrongTrial₂, sbStrongTrial₃] 1
        [sbStrongTrial₂, sbStrongTrial, sbStrongTrial₃] 2
        [sbStrongTrial₂, sbStrongTrial₃, sbStrongTrial]
        [sbStrongTrial, sbStrongTrial₂, sbStrongTrial₃] 3 4
        [sbStrongTrial, sbStrongTrial₂, sbStrongTrial₃]
        [sbStrongTrial, sbStrongTrial₂, sbStrongTrial₃]
        = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms signerBoundAnchorFloor_of_signers
#print axioms
  signerBoundAnchorFloor_eq_zero_of_same_signer
#print axioms signerBoundAnchorFloor_le_pairwiseNonCopy
#print axioms signerBoundAnchorFloor_le_orderFree
#print axioms signers_of_pos
#print axioms signerBoundAnchorFloor_of_covered
#print axioms
  signerBoundAnchorFloor_eq_zero_of_missing_report
#print axioms signerBoundAnchorFloor_append_le_of_covered
#print axioms signerBoundAnchorFloor_perm_l
#print axioms signerBoundAnchorFloor_perm_roster
#print axioms signer_bound_anchor_floor_concrete
