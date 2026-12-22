import SignerTaskSeparationAnchorFloorGate

/-! Phase 268: Signer score-separation anchor floor
gate — Phase 267 requires three pairwise distinct
claimed signer ids, none a declared identity, none a
certificate parameter, and none an accepted-task id,
but a signer id may still equal a numeric field of a
trial score record (accepted, attempts, violations,
spent, budget, sealedStart, sealedFinal, in either
the system or the baseline score), so one bare number
still plays two roles in the certificate — signer and
score. Phase 268 additionally requires each claimed
signer id to lie outside every score-field value
appearing anywhere in the certificate
(`signerScoreSeparationAnchorFloor_of_separated`);
a signer colliding with any such value collapses the
quote to 0
(`signerScoreSeparationAnchorFloor_eq_zero_of_collision`),
and the quote never exceeds Phase 267's — this only
tightens. A positive quote therefore certifies three
pairwise distinct claimed signer ids, none a declared
identity, none a certificate parameter, none an
accepted-task id, and none a score-field value in
any anchor, the roster, or the report
(`score_separated_signers_of_pos`), which Phase 267
could not say.

Honest limits, proved concretely
(`signer_score_separation_anchor_floor_concrete`):
the full three-identity universe (identities 1, 2, 3)
with anchors at 0, 1, 2 (lodged 3, results 4), three
pairwise distinct reorderings under separated external
signers 40, 50, 60, at minimum 3 quotes 2; replacing
the first signer by 100 — external to the declared
identities, separated from every parameter and every
accepted-task id, but the budget field of every trial
record — quotes 0 here while Phase 267 still quoted
2; but three strong identities under three separated
external signer ids still quote 7, so this gate
proves only that the supplied signer ids differ from
each other, from the declared identities, from every
accepted-task id and every score-field value in the
certificate, and from the certificate parameters —
one operator minting three separated external ids
evades it entirely, and it does not prove the ids
belong to independent, authentic signers, that a
signer really attested to its anchor, or that the
universe is complete. Signer authenticity and
independence, signature binding, anchor independence,
authenticity and completeness, timestamp authenticity,
identity authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run
against one, and no lower-cost, margin, or superiority
claim is made. -/

/-- Every numeric field of one score record. -/
def scoreValues (s : BenchScore) : List Nat :=
  [s.accepted, s.attempts, s.violations, s.spent,
    s.budget, s.sealedStart, s.sealedFinal]

/-- Every score-field value appearing anywhere in the
    certificate: the three anchor lists, the declared
    universe, the roster, and the report. -/
def certScoreValues
    (anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial) : List Nat :=
  (anchored ++ anchored₂ ++ anchored₃ ++ declared
    ++ roster ++ l).flatMap
      (fun p => scoreValues p.2.system
        ++ scoreValues p.2.baseline)

/-- The score-separated quote: the Phase 267
    task-separated floor when none of the three
    claimed signer ids is a score-field value
    appearing anywhere in the certificate; otherwise
    0. -/
def signerScoreSeparationAnchorFloor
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
  if signer ∉ certScoreValues anchored anchored₂
        anchored₃ declared roster l
      ∧ signer₂ ∉ certScoreValues anchored anchored₂
        anchored₃ declared roster l
      ∧ signer₃ ∉ certScoreValues anchored anchored₂
        anchored₃ declared roster l
  then
    signerTaskSeparationAnchorFloor signer signer₂
      signer₃ minSize anchorTime anchored anchorTime₂
      anchored₂ anchorTime₃ anchored₃ declared
      lodgeTime resultTime roster l
  else 0

/-- Score-separated signers quote exactly Phase 267. -/
theorem signerScoreSeparationAnchorFloor_of_separated
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hs₁ : signer ∉ certScoreValues anchored anchored₂
      anchored₃ declared roster l)
    (hs₂ : signer₂ ∉ certScoreValues anchored anchored₂
      anchored₃ declared roster l)
    (hs₃ : signer₃ ∉ certScoreValues anchored anchored₂
      anchored₃ declared roster l) :
    signerScoreSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerTaskSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l := by
  unfold signerScoreSeparationAnchorFloor
  rw [if_pos ⟨hs₁, hs₂, hs₃⟩]

/-- A signer colliding with any score-field value in the
    certificate's trial records, in any of the three
    anchor positions, collapses the quote: no number
    plays two roles. -/
theorem
    signerScoreSeparationAnchorFloor_eq_zero_of_collision
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hcol : signer ∈ certScoreValues anchored anchored₂
        anchored₃ declared roster l
      ∨ signer₂ ∈ certScoreValues anchored anchored₂
        anchored₃ declared roster l
      ∨ signer₃ ∈ certScoreValues anchored anchored₂
        anchored₃ declared roster l) :
    signerScoreSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l = 0 := by
  unfold signerScoreSeparationAnchorFloor
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  cases hcol with
  | inl h => exact h1 h
  | inr h =>
    cases h with
    | inl h => exact h2 h
    | inr h => exact h3 h

/-- The separation check only tightens: never above
    Phase 267. -/
theorem signerScoreSeparationAnchorFloor_le_task
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    signerScoreSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      ≤ signerTaskSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l := by
  unfold signerScoreSeparationAnchorFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free floor. -/
theorem signerScoreSeparationAnchorFloor_le_orderFree
    (signer signer₂ signer₃ minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    signerScoreSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (signerScoreSeparationAnchorFloor_le_task
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (signerTaskSeparationAnchorFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- The new content: a positive quote certifies three
    claimed signer ids outside every score-field value
    in the certificate. -/
theorem score_separated_of_pos
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < signerScoreSeparationAnchorFloor signer
      signer₂ signer₃ minSize anchorTime anchored
      anchorTime₂ anchored₂ anchorTime₃ anchored₃
      declared lodgeTime resultTime roster l) :
    signer ∉ certScoreValues anchored anchored₂
        anchored₃ declared roster l
      ∧ signer₂ ∉ certScoreValues anchored anchored₂
        anchored₃ declared roster l
      ∧ signer₃ ∉ certScoreValues anchored anchored₂
        anchored₃ declared roster l := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · rw [signerScoreSeparationAnchorFloor_eq_zero_of_collision
      (Or.inl h)] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [signerScoreSeparationAnchorFloor_eq_zero_of_collision
      (Or.inr (Or.inl h))] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [signerScoreSeparationAnchorFloor_eq_zero_of_collision
      (Or.inr (Or.inr h))] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Combined certificate: a positive quote certifies
    signer ids pairwise distinct, external to the
    declared identities, and separated from every
    certificate parameter, every accepted-task id
    (Phase 267), and every score-field value
    appearing anywhere in the certificate
    (Phase 268). -/
theorem score_separated_signers_of_pos
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hpos : 0 < signerScoreSeparationAnchorFloor signer
      signer₂ signer₃ minSize anchorTime anchored
      anchorTime₂ anchored₂ anchorTime₃ anchored₃
      declared lodgeTime resultTime roster l) :
    ((((signer ≠ signer₂ ∧ signer₃ ≠ signer
        ∧ signer₃ ≠ signer₂)
      ∧ signer ∉ declared.map Prod.fst
      ∧ signer₂ ∉ declared.map Prod.fst
      ∧ signer₃ ∉ declared.map Prod.fst)
      ∧ signer ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
      ∧ signer₂ ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime]
      ∧ signer₃ ∉ [minSize, anchorTime, anchorTime₂,
        anchorTime₃, lodgeTime, resultTime])
      ∧ signer ∉ certTaskIds anchored anchored₂
        anchored₃ declared roster l
      ∧ signer₂ ∉ certTaskIds anchored anchored₂
        anchored₃ declared roster l
      ∧ signer₃ ∉ certTaskIds anchored anchored₂
        anchored₃ declared roster l)
      ∧ signer ∉ certScoreValues anchored anchored₂
        anchored₃ declared roster l
      ∧ signer₂ ∉ certScoreValues anchored anchored₂
        anchored₃ declared roster l
      ∧ signer₃ ∉ certScoreValues anchored anchored₂
        anchored₃ declared roster l := by
  have hsep := score_separated_of_pos hpos
  rw [signerScoreSeparationAnchorFloor_of_separated
    hsep.1 hsep.2.1 hsep.2.2] at hpos
  exact ⟨task_separated_signers_of_pos hpos, hsep⟩

/-- Liveness is inherited: whenever Phase 267 quotes
    exactly the order-free floor (its covered case)
    and the signers are score-separated, so does
    Phase 267. -/
theorem signerScoreSeparationAnchorFloor_of_covered
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hs₁ : signer ∉ certScoreValues anchored anchored₂
      anchored₃ declared roster l)
    (hs₂ : signer₂ ∉ certScoreValues anchored anchored₂
      anchored₃ declared roster l)
    (hs₃ : signer₃ ∉ certScoreValues anchored anchored₂
      anchored₃ declared roster l)
    (hcov : signerTaskSeparationAnchorFloor signer
        signer₂ signer₃ minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster l
      = orderFreeFloor l) :
    signerScoreSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [signerScoreSeparationAnchorFloor_of_separated
    hs₁ hs₂ hs₃]
  exact hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem
    signerScoreSeparationAnchorFloor_eq_zero_of_missing_report
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    signerScoreSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l = 0 := by
  unfold signerScoreSeparationAnchorFloor
  split
  · exact
      signerTaskSeparationAnchorFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Appending further records never raises the quote
    beyond what Phase 267 allows: appended records can
    only add score values a signer might collide with. -/
theorem signerScoreSeparationAnchorFloor_append_le
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l
      extra : List TaggedTrial}
    (hs₁ : signer ∉ certScoreValues anchored anchored₂
      anchored₃ declared roster l)
    (hs₂ : signer₂ ∉ certScoreValues anchored anchored₂
      anchored₃ declared roster l)
    (hs₃ : signer₃ ∉ certScoreValues anchored anchored₂
      anchored₃ declared roster l)
    (happ : signerTaskSeparationAnchorFloor signer
        signer₂ signer₃ minSize anchorTime anchored
        anchorTime₂ anchored₂ anchorTime₃ anchored₃
        declared lodgeTime resultTime roster (l ++ extra)
      ≤ signerTaskSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l) :
    signerScoreSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster (l ++ extra)
      ≤ signerScoreSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster l := by
  rw [signerScoreSeparationAnchorFloor_of_separated
    hs₁ hs₂ hs₃]
  exact Nat.le_trans
    (signerScoreSeparationAnchorFloor_le_task
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) happ

/-- Reordering the report cannot move the quote: the
    score-value set it is separated from is unchanged. -/
theorem signerScoreSeparationAnchorFloor_perm_l
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    signerScoreSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerScoreSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster m := by
  have hiff : ∀ s : Nat,
      (s ∉ certScoreValues anchored anchored₂ anchored₃
          declared roster l)
        ↔ (s ∉ certScoreValues anchored anchored₂
          anchored₃ declared roster m) := by
    intro s
    simp only [certScoreValues, List.mem_flatMap,
      List.mem_append, h.mem_iff]
  unfold signerScoreSeparationAnchorFloor
  split
  next hcond =>
    rw [if_pos ⟨(hiff signer).mp hcond.1,
      (hiff signer₂).mp hcond.2.1,
      (hiff signer₃).mp hcond.2.2⟩]
    exact signerTaskSeparationAnchorFloor_perm_l h
  next hcond =>
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hcond ⟨(hiff signer).mpr h1,
      (hiff signer₂).mpr h2, (hiff signer₃).mpr h3⟩

/-- Reordering the roster cannot move it either. -/
theorem signerScoreSeparationAnchorFloor_perm_roster
    {signer signer₂ signer₃ minSize anchorTime
      anchorTime₂ anchorTime₃ lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster
      roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    signerScoreSeparationAnchorFloor signer signer₂
        signer₃ minSize anchorTime anchored anchorTime₂
        anchored₂ anchorTime₃ anchored₃ declared
        lodgeTime resultTime roster l
      = signerScoreSeparationAnchorFloor signer signer₂
          signer₃ minSize anchorTime anchored
          anchorTime₂ anchored₂ anchorTime₃ anchored₃
          declared lodgeTime resultTime roster' l := by
  have hiff : ∀ s : Nat,
      (s ∉ certScoreValues anchored anchored₂ anchored₃
          declared roster l)
        ↔ (s ∉ certScoreValues anchored anchored₂
          anchored₃ declared roster' l) := by
    intro s
    simp only [certScoreValues, List.mem_flatMap,
      List.mem_append, h.mem_iff]
  unfold signerScoreSeparationAnchorFloor
  split
  next hcond =>
    rw [if_pos ⟨(hiff signer).mp hcond.1,
      (hiff signer₂).mp hcond.2.1,
      (hiff signer₃).mp hcond.2.2⟩]
    exact signerTaskSeparationAnchorFloor_perm_roster h
  next hcond =>
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hcond ⟨(hiff signer).mpr h1,
      (hiff signer₂).mpr h2, (hiff signer₃).mpr h3⟩

private abbrev srsStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev srsStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev srsStrongTrial₃ : TaggedTrial :=
  (4, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev srsWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full three-identity
    universe under separated external signers 40, 50,
    60 quotes 2; first signer replaced by 100, the
    budget field of every trial record, quotes 0
    here while Phase 267 still quoted 2; three strong
    identities under separated external signer ids
    still quote 7, so minting separated external ids
    evades this gate and signer independence remains
    outside it. -/
theorem signer_score_separation_anchor_floor_concrete :
    signerScoreSeparationAnchorFloor 40 50 60 3 0
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂] 1
        [srsWeakTrial, srsStrongTrial, srsStrongTrial₂] 2
        [srsWeakTrial, srsStrongTrial₂, srsStrongTrial]
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂]
        3 4
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂]
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂]
        = 2
    ∧ signerScoreSeparationAnchorFloor 100 50 60 3 0
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂] 1
        [srsWeakTrial, srsStrongTrial, srsStrongTrial₂] 2
        [srsWeakTrial, srsStrongTrial₂, srsStrongTrial]
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂]
        3 4
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂]
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂]
        = 0
    ∧ signerTaskSeparationAnchorFloor 100 50 60 3 0
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂] 1
        [srsWeakTrial, srsStrongTrial, srsStrongTrial₂] 2
        [srsWeakTrial, srsStrongTrial₂, srsStrongTrial]
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂]
        3 4
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂]
        [srsStrongTrial, srsWeakTrial, srsStrongTrial₂]
        = 2
    ∧ signerScoreSeparationAnchorFloor 40 50 60 3 0
        [srsStrongTrial, srsStrongTrial₂, srsStrongTrial₃]
        1
        [srsStrongTrial₂, srsStrongTrial, srsStrongTrial₃]
        2
        [srsStrongTrial₂, srsStrongTrial₃, srsStrongTrial]
        [srsStrongTrial, srsStrongTrial₂, srsStrongTrial₃]
        3 4
        [srsStrongTrial, srsStrongTrial₂, srsStrongTrial₃]
        [srsStrongTrial, srsStrongTrial₂, srsStrongTrial₃]
        = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms
  signerScoreSeparationAnchorFloor_of_separated
#print axioms
  signerScoreSeparationAnchorFloor_eq_zero_of_collision
#print axioms signerScoreSeparationAnchorFloor_le_task
#print axioms
  signerScoreSeparationAnchorFloor_le_orderFree
#print axioms score_separated_of_pos
#print axioms score_separated_signers_of_pos
#print axioms signerScoreSeparationAnchorFloor_of_covered
#print axioms
  signerScoreSeparationAnchorFloor_eq_zero_of_missing_report
#print axioms signerScoreSeparationAnchorFloor_append_le
#print axioms signerScoreSeparationAnchorFloor_perm_l
#print axioms signerScoreSeparationAnchorFloor_perm_roster
#print axioms
  signer_score_separation_anchor_floor_concrete
