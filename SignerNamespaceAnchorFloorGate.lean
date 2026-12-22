import SignerScoreSeparationAnchorFloorGate

/-! Phase 269: Signer namespace anchor floor gate —
Phases 265-268 stacked four separate separation
checks on the three claimed signer ids: external to
the declared identities (265), separated from the
certificate parameters (266), from every
accepted-task id (267), and from every score-field
value (268). Phase 269 collects every number that
already plays a role in the certificate into one
namespace list (`certNumbers`) and states the whole
stack as a single disjointness condition: no claimed
signer id lies in the certificate namespace. The new
content is the equivalence
(`signerNamespaceAnchorFloor_eq_score`): the
one-check gate quotes exactly Phase 268's four-check
stack on every input, so nothing is gained or lost
by stating it as one namespace — and a positive
quote certifies pairwise distinct signer ids disjoint
from the entire certificate namespace
(`namespace_signers_of_pos`), which no single earlier
phase stated in one place.

Honest limits, proved concretely
(`signer_namespace_anchor_floor_concrete`): the full
three-identity universe (identities 1, 2, 3) with
anchors at 0, 1, 2 (lodged 3, results 4), three
pairwise distinct reorderings under separated
external signers 40, 50, 60, at minimum 3 quotes 2;
a first signer of 1 (a declared identity), of 3 (the
minimum-size parameter), or of 100 (the budget score
field) each quote 0; but three strong identities
under three separated external signer ids still quote
7, so this gate proves only that the supplied signer
ids differ from each other and from every number
already playing a role in the certificate — one
operator minting three namespace-disjoint ids evades
it entirely, and it does not prove the ids belong to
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

/-- Every number already playing a role in the
    certificate: the parameters, the declared
    identities, every accepted-task id, and every
    score-field value. -/
def certNumbers
    (minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat)
    (anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial) : List Nat :=
  [minSize, anchorTime, anchorTime₂, anchorTime₃,
    lodgeTime, resultTime]
    ++ declared.map Prod.fst
    ++ certTaskIds anchored anchored₂ anchored₃
      declared roster l
    ++ certScoreValues anchored anchored₂ anchored₃
      declared roster l

/-- The namespace-separated quote: the Phase 268
    score-separated floor when none of the three
    claimed signer ids lies in the certificate
    namespace; otherwise 0. -/
def signerNamespaceAnchorFloor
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
  if signer ∉ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      ∧ signer₂ ∉ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      ∧ signer₃ ∉ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
  then
    signerScoreSeparationAnchorFloor signer signer₂
      signer₃ minSize anchorTime anchored anchorTime₂
      anchored₂ anchorTime₃ anchored₃ declared
      lodgeTime resultTime roster l
  else 0

/-- Namespace-separated signers quote exactly
    Phase 268. -/
theorem signerNamespaceAnchorFloor_of_separated
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hs₁ : signer ∉ certNumbers minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime
      anchored anchored₂ anchored₃ declared roster l)
    (hs₂ : signer₂ ∉ certNumbers minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime
      anchored anchored₂ anchored₃ declared roster l)
    (hs₃ : signer₃ ∉ certNumbers minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime
      anchored anchored₂ anchored₃ declared roster l) :
    signerNamespaceAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerScoreSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster l := by
  unfold signerNamespaceAnchorFloor
  rw [if_pos ⟨hs₁, hs₂, hs₃⟩]

/-- A signer lying anywhere in the certificate
    namespace, in any of the three anchor positions,
    collapses the quote. -/
theorem signerNamespaceAnchorFloor_eq_zero_of_collision
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hcol : signer ∈ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      ∨ signer₂ ∈ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      ∨ signer₃ ∈ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l) :
    signerNamespaceAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l = 0 := by
  unfold signerNamespaceAnchorFloor
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  cases hcol with
  | inl h => exact h1 h
  | inr h =>
    cases h with
    | inl h => exact h2 h
    | inr h => exact h3 h

/-- The capstone equivalence: the single namespace
    check quotes exactly Phase 268's stack of four
    separation checks, on every input. A namespace
    collision is always caught by one of the four
    stacked checks, because a positive Phase 268
    quote already certifies separation from every
    component of the namespace. -/
theorem signerNamespaceAnchorFloor_eq_score
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    signerNamespaceAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerScoreSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster l := by
  unfold signerNamespaceAnchorFloor
  split
  · rfl
  next hcond =>
    rcases Nat.eq_zero_or_pos
        (signerScoreSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster l)
      with h | h
    · exact h.symm
    · exfalso
      apply hcond
      have hc := score_separated_signers_of_pos h
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [certNumbers, List.mem_append, not_or]
      · exact ⟨⟨⟨hc.1.1.2.1, hc.1.1.1.2.1⟩, hc.1.2.1⟩,
          hc.2.1⟩
      · exact ⟨⟨⟨hc.1.1.2.2.1, hc.1.1.1.2.2.1⟩,
          hc.1.2.2.1⟩, hc.2.2.1⟩
      · exact ⟨⟨⟨hc.1.1.2.2.2, hc.1.1.1.2.2.2⟩,
          hc.1.2.2.2⟩, hc.2.2.2⟩

/-- The namespace check only tightens: never above
    Phase 268. -/
theorem signerNamespaceAnchorFloor_le_score
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    signerNamespaceAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      ≤ signerScoreSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster l := by
  rw [signerNamespaceAnchorFloor_eq_score]
  exact Nat.le_refl _

/-- And therefore never above the order-free floor. -/
theorem signerNamespaceAnchorFloor_le_orderFree
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    signerNamespaceAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (signerNamespaceAnchorFloor_le_score
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (signerScoreSeparationAnchorFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- The new content: a positive quote certifies three
    claimed signer ids outside the whole certificate
    namespace. -/
theorem namespace_separated_of_pos
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < signerNamespaceAnchorFloor signer
      signer₂ signer₃ minSize anchorTime anchored
      anchorTime₂ anchored₂ anchorTime₃ anchored₃
      declared lodgeTime resultTime roster l) :
    signer ∉ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      ∧ signer₂ ∉ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      ∧ signer₃ ∉ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · rw [signerNamespaceAnchorFloor_eq_zero_of_collision
      (Or.inl h)] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [signerNamespaceAnchorFloor_eq_zero_of_collision
      (Or.inr (Or.inl h))] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [signerNamespaceAnchorFloor_eq_zero_of_collision
      (Or.inr (Or.inr h))] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Combined certificate: a positive quote certifies
    signer ids pairwise distinct and disjoint from
    the entire certificate namespace — parameters,
    declared identities, accepted-task ids, and
    score-field values in one statement. -/
theorem namespace_signers_of_pos
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < signerNamespaceAnchorFloor signer
      signer₂ signer₃ minSize anchorTime anchored
      anchorTime₂ anchored₂ anchorTime₃ anchored₃
      declared lodgeTime resultTime roster l) :
    (signer ≠ signer₂ ∧ signer₃ ≠ signer
        ∧ signer₃ ≠ signer₂)
      ∧ signer ∉ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      ∧ signer₂ ∉ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      ∧ signer₃ ∉ certNumbers minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l := by
  have hsep := namespace_separated_of_pos hpos
  rw [signerNamespaceAnchorFloor_eq_score] at hpos
  exact ⟨(score_separated_signers_of_pos
    hpos).1.1.1.1, hsep⟩

/-- Liveness is inherited: whenever Phase 268 quotes
    exactly the order-free floor (its covered case)
    and the signers are namespace-separated, so does
    this gate. -/
theorem signerNamespaceAnchorFloor_of_covered
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hs₁ : signer ∉ certNumbers minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime
      anchored anchored₂ anchored₃ declared roster l)
    (hs₂ : signer₂ ∉ certNumbers minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime
      anchored anchored₂ anchored₃ declared roster l)
    (hs₃ : signer₃ ∉ certNumbers minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime
      anchored anchored₂ anchored₃ declared roster l)
    (hcov : signerScoreSeparationAnchorFloor signer
        signer₂ signer₃ minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = orderFreeFloor l) :
    signerNamespaceAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [signerNamespaceAnchorFloor_of_separated
    hs₁ hs₂ hs₃]
  exact hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem
    signerNamespaceAnchorFloor_eq_zero_of_missing_report
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    signerNamespaceAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l = 0 := by
  unfold signerNamespaceAnchorFloor
  split
  · exact
      signerScoreSeparationAnchorFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Appending further records never raises the quote
    beyond what Phase 268 allows: appended records
    can only add namespace numbers a signer might
    collide with. -/
theorem signerNamespaceAnchorFloor_append_le
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l
      extra : List TaggedTrial}
    (hs₁ : signer ∉ certNumbers minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime
      anchored anchored₂ anchored₃ declared roster l)
    (hs₂ : signer₂ ∉ certNumbers minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime
      anchored anchored₂ anchored₃ declared roster l)
    (hs₃ : signer₃ ∉ certNumbers minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime
      anchored anchored₂ anchored₃ declared roster l)
    (happ : signerScoreSeparationAnchorFloor signer
        signer₂ signer₃ minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster (l ++ extra)
      ≤ signerScoreSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster l) :
    signerNamespaceAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster (l ++ extra)
      ≤ signerNamespaceAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster l := by
  rw [signerNamespaceAnchorFloor_of_separated
    hs₁ hs₂ hs₃]
  exact Nat.le_trans
    (signerNamespaceAnchorFloor_le_score
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) happ

/-- Reordering the report cannot move the quote: the
    namespace it is separated from is unchanged. -/
theorem signerNamespaceAnchorFloor_perm_l
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    signerNamespaceAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerNamespaceAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster m := by
  have hiff : ∀ s : Nat,
      (s ∉ certNumbers minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l)
        ↔ (s ∉ certNumbers minSize anchorTime
          anchorTime₂ anchorTime₃ lodgeTime resultTime
          anchored anchored₂ anchored₃ declared roster
          m) := by
    intro s
    simp only [certNumbers, certTaskIds,
      certScoreValues, List.mem_append,
      List.mem_flatMap, h.mem_iff]
  unfold signerNamespaceAnchorFloor
  split
  next hcond =>
    rw [if_pos ⟨(hiff signer).mp hcond.1,
      (hiff signer₂).mp hcond.2.1,
      (hiff signer₃).mp hcond.2.2⟩]
    exact signerScoreSeparationAnchorFloor_perm_l h
  next hcond =>
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hcond ⟨(hiff signer).mpr h1,
      (hiff signer₂).mpr h2, (hiff signer₃).mpr h3⟩

/-- Reordering the roster cannot move it either. -/
theorem signerNamespaceAnchorFloor_perm_roster
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster
      roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    signerNamespaceAnchorFloor signer signer₂ signer₃
        minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerNamespaceAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster' l := by
  have hiff : ∀ s : Nat,
      (s ∉ certNumbers minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l)
        ↔ (s ∉ certNumbers minSize anchorTime
          anchorTime₂ anchorTime₃ lodgeTime resultTime
          anchored anchored₂ anchored₃ declared roster'
          l) := by
    intro s
    simp only [certNumbers, certTaskIds,
      certScoreValues, List.mem_append,
      List.mem_flatMap, h.mem_iff]
  unfold signerNamespaceAnchorFloor
  split
  next hcond =>
    rw [if_pos ⟨(hiff signer).mp hcond.1,
      (hiff signer₂).mp hcond.2.1,
      (hiff signer₃).mp hcond.2.2⟩]
    exact signerScoreSeparationAnchorFloor_perm_roster h
  next hcond =>
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hcond ⟨(hiff signer).mpr h1,
      (hiff signer₂).mpr h2, (hiff signer₃).mpr h3⟩

private abbrev snsStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev snsStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev snsStrongTrial₃ : TaggedTrial :=
  (4, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev snsWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full three-identity
    universe under namespace-disjoint external signers
    40, 50, 60 quotes 2; a first signer of 1 (declared
    identity), 3 (minimum-size parameter), or 100
    (budget score field) each quote 0; three strong
    identities under namespace-disjoint external signer
    ids still quote 7, so minting disjoint external ids
    evades this gate and signer independence remains
    outside it. -/
theorem signer_namespace_anchor_floor_concrete :
    signerNamespaceAnchorFloor 40 50 60 3 0
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂] 1
        [snsWeakTrial, snsStrongTrial, snsStrongTrial₂] 2
        [snsWeakTrial, snsStrongTrial₂, snsStrongTrial]
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        3 4
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        = 2
    ∧ signerNamespaceAnchorFloor 1 50 60 3 0
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂] 1
        [snsWeakTrial, snsStrongTrial, snsStrongTrial₂] 2
        [snsWeakTrial, snsStrongTrial₂, snsStrongTrial]
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        3 4
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        = 0
    ∧ signerNamespaceAnchorFloor 3 50 60 3 0
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂] 1
        [snsWeakTrial, snsStrongTrial, snsStrongTrial₂] 2
        [snsWeakTrial, snsStrongTrial₂, snsStrongTrial]
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        3 4
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        = 0
    ∧ signerNamespaceAnchorFloor 100 50 60 3 0
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂] 1
        [snsWeakTrial, snsStrongTrial, snsStrongTrial₂] 2
        [snsWeakTrial, snsStrongTrial₂, snsStrongTrial]
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        3 4
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        [snsStrongTrial, snsWeakTrial, snsStrongTrial₂]
        = 0
    ∧ signerNamespaceAnchorFloor 40 50 60 3 0
        [snsStrongTrial, snsStrongTrial₂, snsStrongTrial₃]
        1
        [snsStrongTrial₂, snsStrongTrial, snsStrongTrial₃]
        2
        [snsStrongTrial₂, snsStrongTrial₃, snsStrongTrial]
        [snsStrongTrial, snsStrongTrial₂, snsStrongTrial₃]
        3 4
        [snsStrongTrial, snsStrongTrial₂, snsStrongTrial₃]
        [snsStrongTrial, snsStrongTrial₂, snsStrongTrial₃]
        = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms signerNamespaceAnchorFloor_of_separated
#print axioms
  signerNamespaceAnchorFloor_eq_zero_of_collision
#print axioms signerNamespaceAnchorFloor_eq_score
#print axioms signerNamespaceAnchorFloor_le_score
#print axioms signerNamespaceAnchorFloor_le_orderFree
#print axioms namespace_separated_of_pos
#print axioms namespace_signers_of_pos
#print axioms signerNamespaceAnchorFloor_of_covered
#print axioms
  signerNamespaceAnchorFloor_eq_zero_of_missing_report
#print axioms signerNamespaceAnchorFloor_append_le
#print axioms signerNamespaceAnchorFloor_perm_l
#print axioms signerNamespaceAnchorFloor_perm_roster
#print axioms signer_namespace_anchor_floor_concrete
