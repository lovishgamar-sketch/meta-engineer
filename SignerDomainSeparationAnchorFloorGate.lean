import ExternalSignerAnchorFloorGate

/-! Phase 266: Signer domain-separation anchor floor
gate — Phase 265 requires three pairwise distinct
claimed signer ids, none a declared identity, but a
signer id may still collide with a numeric parameter
of the certificate itself (the minimum size, an
anchor time, the lodge time, or the result time), so
one bare number plays two roles in a serialized
certificate and a parser or auditor can confuse a
signer with a timestamp. Phase 266 additionally
requires each claimed signer id to lie outside that
parameter set
(`signerDomainSeparationAnchorFloor_of_separated`);
a signer colliding with any parameter collapses the
quote to 0
(`signerDomainSeparationAnchorFloor_eq_zero_of_collision`),
and the quote never exceeds Phase 265's — this only
tightens. A positive quote therefore certifies three
pairwise distinct claimed signer ids, none a declared
identity and none a certificate parameter
(`separated_signers_of_pos`), which Phase 265 could
not say.

Honest limits, proved concretely
(`signer_domain_separation_anchor_floor_concrete`):
the full three-identity universe (identities 1, 2, 3)
with anchors at 0, 1, 2 (lodged 3, results 4), three
pairwise distinct reorderings under external signers
10, 20, 30, at minimum 3 quotes 2; replacing the
first signer by 4 — external to the declared
identities but equal to the result time — quotes 0
here while Phase 265 quoted 2; but three strong
identities under three separated external signer ids
still quote 7, so this gate proves only that the
supplied signer ids differ from each other, from the
declared identities, and from the certificate
parameters — one operator minting three separated
external ids evades it entirely, and it does not
prove the ids belong to independent, authentic
signers, that a signer really attested to its anchor,
or that the universe is complete. Signer authenticity
and independence, signature binding, anchor
independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain benchmark
TCB. The v1 proposer is still synthetic, not a
frontier LLM, no such trial has run against one, and
no lower-cost, margin, or superiority claim is made. -/

/-- The domain-separated quote: the Phase 265
    external-signer floor when none of the three
    claimed signer ids equals the minimum size, an
    anchor time, the lodge time, or the result time;
    otherwise 0. -/
def signerDomainSeparationAnchorFloor
    (signer signer₂ signer₃ : Nat)
    (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if signer ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
      ∧ signer₂ ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
      ∧ signer₃ ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
  then
    externalSignerAnchorFloor signer signer₂ signer₃
      minSize anchorTime anchored anchorTime₂
      anchored₂ anchorTime₃ anchored₃ declared
      lodgeTime resultTime roster l
  else 0

/-- Domain-separated signers quote exactly Phase 265. -/
theorem signerDomainSeparationAnchorFloor_of_separated
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hs₁ : signer ∉ [minSize, anchorTime, anchorTime₂,
      anchorTime₃, lodgeTime, resultTime])
    (hs₂ : signer₂ ∉ [minSize, anchorTime, anchorTime₂,
      anchorTime₃, lodgeTime, resultTime])
    (hs₃ : signer₃ ∉ [minSize, anchorTime, anchorTime₂,
      anchorTime₃, lodgeTime, resultTime]) :
    signerDomainSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = externalSignerAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l := by
  unfold signerDomainSeparationAnchorFloor
  rw [if_pos ⟨hs₁, hs₂, hs₃⟩]

/-- A signer colliding with any certificate parameter,
    in any of the three anchor positions, collapses
    the quote: no number plays two roles. -/
theorem
    signerDomainSeparationAnchorFloor_eq_zero_of_collision
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hcol : signer ∈ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
      ∨ signer₂ ∈ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
      ∨ signer₃ ∈ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]) :
    signerDomainSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l = 0 := by
  unfold signerDomainSeparationAnchorFloor
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  cases hcol with
  | inl h => exact h1 h
  | inr h =>
    cases h with
    | inl h => exact h2 h
    | inr h => exact h3 h

/-- The separation check only tightens: never above
    Phase 265. -/
theorem signerDomainSeparationAnchorFloor_le_external
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    signerDomainSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      ≤ externalSignerAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l := by
  unfold signerDomainSeparationAnchorFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free floor. -/
theorem signerDomainSeparationAnchorFloor_le_orderFree
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    signerDomainSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (signerDomainSeparationAnchorFloor_le_external
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (externalSignerAnchorFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- The new content: a positive quote certifies three
    claimed signer ids outside the certificate
    parameter set. -/
theorem separated_of_pos
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < signerDomainSeparationAnchorFloor signer
      signer₂ signer₃ minSize anchorTime anchored
      anchorTime₂ anchored₂ anchorTime₃ anchored₃
      declared lodgeTime resultTime roster l) :
    signer ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
      ∧ signer₂ ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
      ∧ signer₃ ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · rw [signerDomainSeparationAnchorFloor_eq_zero_of_collision
      (Or.inl h)] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [signerDomainSeparationAnchorFloor_eq_zero_of_collision
      (Or.inr (Or.inl h))] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [signerDomainSeparationAnchorFloor_eq_zero_of_collision
      (Or.inr (Or.inr h))] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Combined certificate: a positive quote certifies
    signer ids pairwise distinct and external to the
    declared identities (Phase 265) and separated
    from every certificate parameter (Phase 266). -/
theorem separated_signers_of_pos
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < signerDomainSeparationAnchorFloor signer
      signer₂ signer₃ minSize anchorTime anchored
      anchorTime₂ anchored₂ anchorTime₃ anchored₃
      declared lodgeTime resultTime roster l) :
    ((signer ≠ signer₂ ∧ signer₃ ≠ signer
        ∧ signer₃ ≠ signer₂)
      ∧ signer ∉ declared.map Prod.fst
      ∧ signer₂ ∉ declared.map Prod.fst
      ∧ signer₃ ∉ declared.map Prod.fst)
      ∧ signer ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
      ∧ signer₂ ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
      ∧ signer₃ ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime] := by
  have hsep := separated_of_pos hpos
  rw [signerDomainSeparationAnchorFloor_of_separated
    hsep.1 hsep.2.1 hsep.2.2] at hpos
  exact ⟨external_signers_of_pos hpos, hsep⟩

/-- Liveness is inherited: whenever Phase 265 quotes
    exactly the order-free floor (its covered case)
    and the signers are domain-separated, so does
    Phase 266. -/
theorem signerDomainSeparationAnchorFloor_of_covered
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hs₁ : signer ∉ [minSize, anchorTime, anchorTime₂,
      anchorTime₃, lodgeTime, resultTime])
    (hs₂ : signer₂ ∉ [minSize, anchorTime, anchorTime₂,
      anchorTime₃, lodgeTime, resultTime])
    (hs₃ : signer₃ ∉ [minSize, anchorTime, anchorTime₂,
      anchorTime₃, lodgeTime, resultTime])
    (hcov : externalSignerAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = orderFreeFloor l) :
    signerDomainSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [signerDomainSeparationAnchorFloor_of_separated
    hs₁ hs₂ hs₃]
  exact hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem
    signerDomainSeparationAnchorFloor_eq_zero_of_missing_report
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    signerDomainSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l = 0 := by
  unfold signerDomainSeparationAnchorFloor
  split
  · exact
      externalSignerAnchorFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Appending further records never raises the quote
    beyond what Phase 265 allows: separation depends
    only on the parameters, not the report. -/
theorem signerDomainSeparationAnchorFloor_append_le
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l
      extra : List TaggedTrial}
    (hs₁ : signer ∉ [minSize, anchorTime, anchorTime₂,
      anchorTime₃, lodgeTime, resultTime])
    (hs₂ : signer₂ ∉ [minSize, anchorTime, anchorTime₂,
      anchorTime₃, lodgeTime, resultTime])
    (hs₃ : signer₃ ∉ [minSize, anchorTime, anchorTime₂,
      anchorTime₃, lodgeTime, resultTime])
    (happ : externalSignerAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster (l ++ extra)
      ≤ externalSignerAnchorFloor signer signer₂ signer₃
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l) :
    signerDomainSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster (l ++ extra)
      ≤ signerDomainSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster l := by
  rw [signerDomainSeparationAnchorFloor_of_separated
        hs₁ hs₂ hs₃,
      signerDomainSeparationAnchorFloor_of_separated
        hs₁ hs₂ hs₃]
  exact happ

/-- Reordering the report cannot move the quote. -/
theorem signerDomainSeparationAnchorFloor_perm_l
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    signerDomainSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerDomainSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster m := by
  unfold signerDomainSeparationAnchorFloor
  split
  · exact externalSignerAnchorFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem signerDomainSeparationAnchorFloor_perm_roster
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster
      roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    signerDomainSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerDomainSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster' l := by
  unfold signerDomainSeparationAnchorFloor
  split
  · exact externalSignerAnchorFloor_perm_roster h
  · rfl

private abbrev sdsStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev sdsStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev sdsStrongTrial₃ : TaggedTrial :=
  (4, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev sdsWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full three-identity
    universe under separated external signers 10, 20,
    30 quotes 2; first signer replaced by 4, equal to
    the result time, quotes 0 here while Phase 265
    quoted 2; three strong identities under separated
    external signer ids still quote 7, so minting
    separated external ids evades this gate and signer
    independence remains outside it. -/
theorem signer_domain_separation_anchor_floor_concrete :
    signerDomainSeparationAnchorFloor 10 20 30 3 0
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂] 1
        [sdsWeakTrial, sdsStrongTrial, sdsStrongTrial₂] 2
        [sdsWeakTrial, sdsStrongTrial₂, sdsStrongTrial]
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂]
        3 4
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂]
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂]
        = 2
    ∧ signerDomainSeparationAnchorFloor 4 20 30 3 0
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂] 1
        [sdsWeakTrial, sdsStrongTrial, sdsStrongTrial₂] 2
        [sdsWeakTrial, sdsStrongTrial₂, sdsStrongTrial]
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂]
        3 4
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂]
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂]
        = 0
    ∧ externalSignerAnchorFloor 4 20 30 3 0
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂] 1
        [sdsWeakTrial, sdsStrongTrial, sdsStrongTrial₂] 2
        [sdsWeakTrial, sdsStrongTrial₂, sdsStrongTrial]
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂]
        3 4
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂]
        [sdsStrongTrial, sdsWeakTrial, sdsStrongTrial₂]
        = 2
    ∧ signerDomainSeparationAnchorFloor 10 20 30 3 0
        [sdsStrongTrial, sdsStrongTrial₂, sdsStrongTrial₃]
        1
        [sdsStrongTrial₂, sdsStrongTrial, sdsStrongTrial₃]
        2
        [sdsStrongTrial₂, sdsStrongTrial₃, sdsStrongTrial]
        [sdsStrongTrial, sdsStrongTrial₂, sdsStrongTrial₃]
        3 4
        [sdsStrongTrial, sdsStrongTrial₂, sdsStrongTrial₃]
        [sdsStrongTrial, sdsStrongTrial₂, sdsStrongTrial₃]
        = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms
  signerDomainSeparationAnchorFloor_of_separated
#print axioms
  signerDomainSeparationAnchorFloor_eq_zero_of_collision
#print axioms signerDomainSeparationAnchorFloor_le_external
#print axioms
  signerDomainSeparationAnchorFloor_le_orderFree
#print axioms separated_of_pos
#print axioms separated_signers_of_pos
#print axioms signerDomainSeparationAnchorFloor_of_covered
#print axioms
  signerDomainSeparationAnchorFloor_eq_zero_of_missing_report
#print axioms signerDomainSeparationAnchorFloor_append_le
#print axioms signerDomainSeparationAnchorFloor_perm_l
#print axioms signerDomainSeparationAnchorFloor_perm_roster
#print axioms
  signer_domain_separation_anchor_floor_concrete
