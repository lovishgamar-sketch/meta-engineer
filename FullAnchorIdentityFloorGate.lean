import IdentityUniverseFloorGate

/-! Phase 255: Full-anchor identity floor gate —
Phase 254 counts distinct declared identities, but
each anchor is only required to be a *subset* of
the declaration (`anchored ⊆ declared`). So a
universe anchored as one strong trial can be
expanded after the fact with a second strong trial:
the anchor is still a subset, the identities are
distinct, minimum 2 is met, and the quote is 7 —
although only one trial was ever anchored before
lodgement. Phase 255 requires both anchors to
cover the *whole* declared universe
(`declared ⊆ anchored` and `declared ⊆ anchored₂`),
so every trial counted toward the minimum was
anchored, not appended later; a post-hoc expansion
collapses to 0, and the quote never exceeds Phase
254's — full anchoring only tightens.

Honest limits, proved concretely
(`full_anchor_identity_floor_concrete`): the full
two-identity universe with full anchors at minimum
2 quotes 2; two strong identities declared with
only one of them anchored quotes 0 here while
Phase 254 quoted 7; but two strong identities
*both* fully anchored still quote 7, so this gate
proves the declared universe was covered by the
supplied anchors, not that the anchors are
authentic, independent, honestly timestamped, or
that the universe is complete. Anchor independence,
authenticity and completeness, timestamp
authenticity, identity authenticity, minimum
choice, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- The full-anchor identity quote: the Phase 254
    identity-distinct floor when both anchors
    cover every declared record, otherwise 0. -/
def fullAnchorIdentityFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if (declared.all (fun p => anchored.contains p)
      && declared.all (fun p => anchored₂.contains p))
  then
    identityUniverseFloor minSize anchorTime anchored
      anchorTime₂ anchored₂ declared lodgeTime
      resultTime roster l
  else 0

/-- Full coverage of the declaration by both
    anchors, as a proposition. -/
theorem fullAnchorIdentityFloor_of_full
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hfull : ∀ p ∈ declared, p ∈ anchored)
    (hfull₂ : ∀ p ∈ declared, p ∈ anchored₂) :
    fullAnchorIdentityFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = identityUniverseFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  unfold fullAnchorIdentityFloor
  rw [if_pos]
  simp only [Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem]
  exact ⟨hfull, hfull₂⟩

/-- A declared record missing from either anchor —
    a post-hoc expansion of the anchored universe —
    collapses the quote to 0. -/
theorem fullAnchorIdentityFloor_eq_zero_of_unanchored
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ declared)
    (hmiss : p ∉ anchored ∨ p ∉ anchored₂) :
    fullAnchorIdentityFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold fullAnchorIdentityFloor
  rw [if_neg]
  simp only [Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, not_and]
  intro hfull
  cases hmiss with
  | inl h => exact absurd (hfull p hp) h
  | inr h =>
    intro hfull₂
    exact absurd (hfull₂ p hp) h

/-- Full anchoring only tightens: never above
    Phase 254. -/
theorem fullAnchorIdentityFloor_le_identity
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    fullAnchorIdentityFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ identityUniverseFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  unfold fullAnchorIdentityFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem fullAnchorIdentityFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    fullAnchorIdentityFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (fullAnchorIdentityFloor_le_identity _ _ _ _ _ _ _ _ _ _)
    (identityUniverseFloor_le_orderFree _ _ _ _ _ _ _ _ _ _)

/-- Fully anchored, identity-distinct, at minimum
    size, both anchors before lodgement before
    results, anchored, complete, covered,
    duplicate-free: quotes exactly the order-free
    floor (liveness). -/
theorem fullAnchorIdentityFloor_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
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
    fullAnchorIdentityFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = orderFreeFloor l := by
  rw [fullAnchorIdentityFloor_of_full hfull hfull₂]
  exact identityUniverseFloor_of_covered hid hsize hdnd
    hseq hseq₂ ht hane hasub hane₂ hasub₂ hune hsub
    hne hnd hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem fullAnchorIdentityFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    fullAnchorIdentityFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold fullAnchorIdentityFloor
  split
  · exact identityUniverseFloor_eq_zero_of_missing_report
      hp hmiss
  · rfl

/-- Once fully anchored and covered, appending to
    the report never raises the quote. -/
theorem fullAnchorIdentityFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l extra :
      List TaggedTrial}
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
    fullAnchorIdentityFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster (l ++ extra)
      ≤ fullAnchorIdentityFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  rw [fullAnchorIdentityFloor_of_full hfull hfull₂,
      fullAnchorIdentityFloor_of_full hfull hfull₂]
  exact identityUniverseFloor_append_le_of_covered hid
    hsize hdnd hseq hseq₂ ht hane hasub hane₂ hasub₂
    hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem fullAnchorIdentityFloor_perm_l
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    fullAnchorIdentityFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = fullAnchorIdentityFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster m := by
  unfold fullAnchorIdentityFloor
  split
  · exact identityUniverseFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem fullAnchorIdentityFloor_perm_roster
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    fullAnchorIdentityFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = fullAnchorIdentityFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster' l := by
  unfold fullAnchorIdentityFloor
  split
  · exact identityUniverseFloor_perm_roster h
  · rfl

/-- Reordering the declaration cannot move it:
    full-anchor coverage is permutation-invariant. -/
theorem fullAnchorIdentityFloor_perm_declared
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    fullAnchorIdentityFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = fullAnchorIdentityFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared'
          lodgeTime resultTime roster l := by
  unfold fullAnchorIdentityFloor
  have hcond :
      (declared.all (fun p => anchored.contains p)
        && declared.all (fun p => anchored₂.contains p))
      = (declared'.all (fun p => anchored.contains p)
        && declared'.all
            (fun p => anchored₂.contains p)) := by
    have hall : ∀ q : TaggedTrial → Bool,
        declared.all q = declared'.all q := by
      intro q
      induction h with
      | nil => rfl
      | cons a _ ih => simp [ih]
      | swap a b l =>
        simp only [List.all_cons]
        cases q a <;> cases q b <;> rfl
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    rw [hall, hall]
  rw [hcond]
  split
  · exact identityUniverseFloor_perm_declared h
  · rfl

private abbrev faStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

/-- A second strong trial, distinct identity: the
    post-hoc expansion candidate. -/
private abbrev faStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev faWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full two-identity
    universe with full anchors at minimum 2 quotes
    2; two strong identities with only one anchored
    quotes 0 here while Phase 254 quoted 7; two
    strong identities both fully anchored still
    quote 7, so anchor authenticity and universe
    completeness remain outside this gate. -/
theorem full_anchor_identity_floor_concrete :
    fullAnchorIdentityFloor 2 0
        [faStrongTrial, faWeakTrial] 0
        [faStrongTrial, faWeakTrial]
        [faStrongTrial, faWeakTrial] 1 2
        [faStrongTrial, faWeakTrial]
        [faStrongTrial, faWeakTrial] = 2
    ∧ fullAnchorIdentityFloor 2 0 [faStrongTrial] 0
        [faStrongTrial]
        [faStrongTrial, faStrongTrial₂] 1 2
        [faStrongTrial, faStrongTrial₂]
        [faStrongTrial, faStrongTrial₂] = 0
    ∧ identityUniverseFloor 2 0 [faStrongTrial] 0
        [faStrongTrial]
        [faStrongTrial, faStrongTrial₂] 1 2
        [faStrongTrial, faStrongTrial₂]
        [faStrongTrial, faStrongTrial₂] = 7
    ∧ fullAnchorIdentityFloor 2 0
        [faStrongTrial, faStrongTrial₂] 0
        [faStrongTrial, faStrongTrial₂]
        [faStrongTrial, faStrongTrial₂] 1 2
        [faStrongTrial, faStrongTrial₂]
        [faStrongTrial, faStrongTrial₂] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms fullAnchorIdentityFloor_of_full
#print axioms fullAnchorIdentityFloor_eq_zero_of_unanchored
#print axioms fullAnchorIdentityFloor_le_identity
#print axioms fullAnchorIdentityFloor_le_orderFree
#print axioms fullAnchorIdentityFloor_of_covered
#print axioms fullAnchorIdentityFloor_eq_zero_of_missing_report
#print axioms fullAnchorIdentityFloor_append_le_of_covered
#print axioms fullAnchorIdentityFloor_perm_l
#print axioms fullAnchorIdentityFloor_perm_roster
#print axioms fullAnchorIdentityFloor_perm_declared
#print axioms full_anchor_identity_floor_concrete
