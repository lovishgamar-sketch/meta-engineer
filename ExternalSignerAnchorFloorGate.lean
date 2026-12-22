import SignerBoundAnchorFloorGate

/-! Phase 265: External-signer anchor floor gate —
Phase 264 requires three pairwise distinct claimed
signer ids, but a signer id may still be one of the
declared trial identities themselves: the benchmarked
parties can anchor their own universe. Phase 265
additionally requires each claimed signer id to lie
outside the declared identity set
(`externalSignerAnchorFloor_of_external`); any signer
drawn from the declared identities collapses the
quote to 0
(`externalSignerAnchorFloor_eq_zero_of_internal`),
and the quote never exceeds Phase 264's — this only
tightens. A positive quote therefore certifies three
pairwise distinct claimed signer ids, none of them a
declared identity (`external_signers_of_pos`), which
Phase 264 could not say.

Honest limits, proved concretely
(`external_signer_anchor_floor_concrete`): the full
three-identity universe (identities 1, 2, 3) with
anchors at 0, 1, 2 (lodged 3, results 4), three
pairwise distinct reorderings under external signers
10, 20, 30, at minimum 3 quotes 2; replacing the
first signer by identity 1 quotes 0 here while Phase
264 quoted 2; but three strong identities under three
external signer ids still quote 7, so this gate
proves only that the supplied signer ids are distinct
from each other and from the declared identities —
one operator minting three external ids evades it
entirely, and it does not prove the ids belong to
independent, authentic signers, that a signer really
attested to its anchor, or that the universe is
complete. Signer authenticity and independence,
signature binding, anchor independence, authenticity
and completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth, sealed
tasks, honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority claim
is made. -/

/-- The external-signer quote: the Phase 264
    signer-bound floor when none of the three claimed
    signer ids is a declared identity; otherwise 0. -/
def externalSignerAnchorFloor (signer signer₂ signer₃ : Nat)
    (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if signer ∉ declared.map Prod.fst
      ∧ signer₂ ∉ declared.map Prod.fst
      ∧ signer₃ ∉ declared.map Prod.fst
  then
    signerBoundAnchorFloor signer signer₂ signer₃
      minSize anchorTime anchored anchorTime₂
      anchored₂ anchorTime₃ anchored₃ declared
      lodgeTime resultTime roster l
  else 0

/-- External signers quote exactly Phase 264. -/
theorem externalSignerAnchorFloor_of_external
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (he₁ : signer ∉ declared.map Prod.fst)
    (he₂ : signer₂ ∉ declared.map Prod.fst)
    (he₃ : signer₃ ∉ declared.map Prod.fst) :
    externalSignerAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerBoundAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l := by
  unfold externalSignerAnchorFloor
  rw [if_pos ⟨he₁, he₂, he₃⟩]

/-- A signer drawn from the declared identities, in
    any of the three anchor positions, collapses the
    quote: no self-anchoring by a benchmarked party. -/
theorem externalSignerAnchorFloor_eq_zero_of_internal
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hint : signer ∈ declared.map Prod.fst
      ∨ signer₂ ∈ declared.map Prod.fst
      ∨ signer₃ ∈ declared.map Prod.fst) :
    externalSignerAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l = 0 := by
  unfold externalSignerAnchorFloor
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  cases hint with
  | inl h => exact h1 h
  | inr h =>
    cases h with
    | inl h => exact h2 h
    | inr h => exact h3 h

/-- The externality check only tightens: never above
    Phase 264. -/
theorem externalSignerAnchorFloor_le_signerBound
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    externalSignerAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      ≤ signerBoundAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l := by
  unfold externalSignerAnchorFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free floor. -/
theorem externalSignerAnchorFloor_le_orderFree
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    externalSignerAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (externalSignerAnchorFloor_le_signerBound
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (signerBoundAnchorFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- The new content: a positive quote certifies three
    claimed signer ids outside the declared identity
    set. -/
theorem external_of_pos
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < externalSignerAnchorFloor signer signer₂
      signer₃ minSize anchorTime anchored anchorTime₂
      anchored₂ anchorTime₃ anchored₃ declared
      lodgeTime resultTime roster l) :
    signer ∉ declared.map Prod.fst
      ∧ signer₂ ∉ declared.map Prod.fst
      ∧ signer₃ ∉ declared.map Prod.fst := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · rw [externalSignerAnchorFloor_eq_zero_of_internal
      (Or.inl h)] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [externalSignerAnchorFloor_eq_zero_of_internal
      (Or.inr (Or.inl h))] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [externalSignerAnchorFloor_eq_zero_of_internal
      (Or.inr (Or.inr h))] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Combined certificate: a positive quote certifies
    signer ids pairwise distinct (Phase 264) and all
    external to the declared identities (Phase 265). -/
theorem external_signers_of_pos
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < externalSignerAnchorFloor signer signer₂
      signer₃ minSize anchorTime anchored anchorTime₂
      anchored₂ anchorTime₃ anchored₃ declared
      lodgeTime resultTime roster l) :
    (signer ≠ signer₂ ∧ signer₃ ≠ signer
        ∧ signer₃ ≠ signer₂)
      ∧ signer ∉ declared.map Prod.fst
      ∧ signer₂ ∉ declared.map Prod.fst
      ∧ signer₃ ∉ declared.map Prod.fst := by
  have hext := external_of_pos hpos
  rw [externalSignerAnchorFloor_of_external
    hext.1 hext.2.1 hext.2.2] at hpos
  exact ⟨signers_of_pos hpos, hext⟩

/-- Liveness is inherited: whenever Phase 264 quotes
    exactly the order-free floor (its covered case)
    and the signers are external, so does Phase 265. -/
theorem externalSignerAnchorFloor_of_covered
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (he₁ : signer ∉ declared.map Prod.fst)
    (he₂ : signer₂ ∉ declared.map Prod.fst)
    (he₃ : signer₃ ∉ declared.map Prod.fst)
    (hcov : signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = orderFreeFloor l) :
    externalSignerAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [externalSignerAnchorFloor_of_external he₁ he₂ he₃]
  exact hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem
    externalSignerAnchorFloor_eq_zero_of_missing_report
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    externalSignerAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l = 0 := by
  unfold externalSignerAnchorFloor
  split
  · exact
      signerBoundAnchorFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Appending further records never raises the quote
    beyond what Phase 264 allows: externality depends
    only on the declared set, not the report. -/
theorem externalSignerAnchorFloor_append_le
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l
      extra : List TaggedTrial}
    (he₁ : signer ∉ declared.map Prod.fst)
    (he₂ : signer₂ ∉ declared.map Prod.fst)
    (he₃ : signer₃ ∉ declared.map Prod.fst)
    (happ : signerBoundAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster (l ++ extra)
      ≤ signerBoundAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l) :
    externalSignerAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster (l ++ extra)
      ≤ externalSignerAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l := by
  rw [externalSignerAnchorFloor_of_external he₁ he₂ he₃,
      externalSignerAnchorFloor_of_external he₁ he₂ he₃]
  exact happ

/-- Reordering the report cannot move the quote. -/
theorem externalSignerAnchorFloor_perm_l
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    externalSignerAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = externalSignerAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster m := by
  unfold externalSignerAnchorFloor
  split
  · exact signerBoundAnchorFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem externalSignerAnchorFloor_perm_roster
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster
      roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    externalSignerAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = externalSignerAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster' l := by
  unfold externalSignerAnchorFloor
  split
  · exact signerBoundAnchorFloor_perm_roster h
  · rfl

private abbrev esStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev esStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev esStrongTrial₃ : TaggedTrial :=
  (4, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev esWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full three-identity
    universe under external signers 10, 20, 30 quotes
    2; first signer replaced by declared identity 1
    quotes 0 here while Phase 264 quoted 2; three
    strong identities under external signer ids still
    quote 7, so minting external ids evades this gate
    and signer independence remains outside it. -/
theorem external_signer_anchor_floor_concrete :
    externalSignerAnchorFloor 10 20 30 3 0
        [esStrongTrial, esWeakTrial, esStrongTrial₂] 1
        [esWeakTrial, esStrongTrial, esStrongTrial₂] 2
        [esWeakTrial, esStrongTrial₂, esStrongTrial]
        [esStrongTrial, esWeakTrial, esStrongTrial₂] 3 4
        [esStrongTrial, esWeakTrial, esStrongTrial₂]
        [esStrongTrial, esWeakTrial, esStrongTrial₂] = 2
    ∧ externalSignerAnchorFloor 1 20 30 3 0
        [esStrongTrial, esWeakTrial, esStrongTrial₂] 1
        [esWeakTrial, esStrongTrial, esStrongTrial₂] 2
        [esWeakTrial, esStrongTrial₂, esStrongTrial]
        [esStrongTrial, esWeakTrial, esStrongTrial₂] 3 4
        [esStrongTrial, esWeakTrial, esStrongTrial₂]
        [esStrongTrial, esWeakTrial, esStrongTrial₂] = 0
    ∧ signerBoundAnchorFloor 1 20 30 3 0
        [esStrongTrial, esWeakTrial, esStrongTrial₂] 1
        [esWeakTrial, esStrongTrial, esStrongTrial₂] 2
        [esWeakTrial, esStrongTrial₂, esStrongTrial]
        [esStrongTrial, esWeakTrial, esStrongTrial₂] 3 4
        [esStrongTrial, esWeakTrial, esStrongTrial₂]
        [esStrongTrial, esWeakTrial, esStrongTrial₂] = 2
    ∧ externalSignerAnchorFloor 10 20 30 3 0
        [esStrongTrial, esStrongTrial₂, esStrongTrial₃] 1
        [esStrongTrial₂, esStrongTrial, esStrongTrial₃] 2
        [esStrongTrial₂, esStrongTrial₃, esStrongTrial]
        [esStrongTrial, esStrongTrial₂, esStrongTrial₃] 3 4
        [esStrongTrial, esStrongTrial₂, esStrongTrial₃]
        [esStrongTrial, esStrongTrial₂, esStrongTrial₃]
        = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms externalSignerAnchorFloor_of_external
#print axioms
  externalSignerAnchorFloor_eq_zero_of_internal
#print axioms externalSignerAnchorFloor_le_signerBound
#print axioms externalSignerAnchorFloor_le_orderFree
#print axioms external_of_pos
#print axioms external_signers_of_pos
#print axioms externalSignerAnchorFloor_of_covered
#print axioms
  externalSignerAnchorFloor_eq_zero_of_missing_report
#print axioms externalSignerAnchorFloor_append_le
#print axioms externalSignerAnchorFloor_perm_l
#print axioms externalSignerAnchorFloor_perm_roster
#print axioms external_signer_anchor_floor_concrete
