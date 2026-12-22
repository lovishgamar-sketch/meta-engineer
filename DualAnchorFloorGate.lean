import SequencedAnchorFloorGate

/-! Phase 252: Dual-anchor floor gate —
Phase 251 sequences one anchor before roster
lodgement, but that single anchor can itself list
only the strong record and still quote 7.
Phase 252 requires a second, separately supplied
anchor, also sequenced strictly before lodgement,
non-empty, and fully contained in the declaration:
`dualAnchoredFloor` quotes the sequenced-anchor
floor only then; a second anchor that is late,
empty, or missing from the declaration collapses
the quote to 0, and the dual quote never exceeds
Phase 251's sequenced quote — a second anchor only
tightens.

Honest limits, proved concretely
(`dual_anchor_floor_concrete`): two full anchors
quote 2; a strong-only first anchor and
declaration against a full second anchor now
quote 0 (Phase 251 quoted 7); a second anchor at
lodgement quotes 0; but two strong-only anchors
still quote 7, so this gate proves the declaration
covers both supplied anchors, not that either
anchor was honestly, independently, or completely
chosen — colluding or jointly incomplete anchors
remain outside it. Anchor independence,
authenticity and completeness, timestamp
authenticity, coverage truth, sealed tasks,
honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- The dual-anchor quote: the sequenced-anchor
    floor when a second anchor precedes lodgement,
    is non-empty, and is fully declared,
    otherwise 0. -/
def dualAnchoredFloor (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if anchorTime₂ < lodgeTime then
    if (!anchored₂.isEmpty
        && anchored₂.all
          (fun p => declared.contains p)) then
      sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster l
    else 0
  else 0

/-- A timely, non-empty second anchor fully
    contained in the declaration quotes exactly
    the sequenced-anchor floor. -/
theorem dualAnchoredFloor_of_dual
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (ht : anchorTime₂ < lodgeTime)
    (hne : anchored₂ ≠ [])
    (hsub : ∀ p ∈ anchored₂, p ∈ declared) :
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = sequencedAnchoredFloor anchorTime anchored
          declared lodgeTime resultTime roster l := by
  unfold dualAnchoredFloor
  rw [if_pos ht, if_pos]
  rw [Bool.and_eq_true]
  constructor
  · cases anchored₂ with
    | nil => exact absurd rfl hne
    | cons a t => rfl
  · rw [List.all_eq_true]
    intro p hp
    exact List.contains_iff_mem.mpr (hsub p hp)

/-- A second anchor at or after lodgement
    collapses the quote to 0. -/
theorem dualAnchoredFloor_eq_zero_of_second_late
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (ht : lodgeTime ≤ anchorTime₂) :
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold dualAnchoredFloor
  rw [if_neg (by omega)]

/-- A second-anchor record missing from the
    declaration collapses the quote to 0. -/
theorem dualAnchoredFloor_eq_zero_of_missing_second
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ anchored₂)
    (hmiss : p ∉ declared) :
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold dualAnchoredFloor
  split
  · rw [if_neg]
    intro hc
    have hall := (Bool.and_eq_true _ _).mp hc |>.2
    have hmem := List.contains_iff_mem.mp
      (List.all_eq_true.mp hall p hp)
    exact hmiss hmem
  · rfl

/-- An empty second anchor quotes nothing. -/
theorem dualAnchoredFloor_empty_second
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored declared roster l :
      List TaggedTrial} :
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ [] declared lodgeTime
        resultTime roster l = 0 := by
  unfold dualAnchoredFloor
  split <;> rfl

/-- A second anchor only tightens: never above
    Phase 251. -/
theorem dualAnchoredFloor_le_sequenced
    (anchorTime : Nat) (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ sequencedAnchoredFloor anchorTime anchored
          declared lodgeTime resultTime roster l := by
  unfold dualAnchoredFloor
  split
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem dualAnchoredFloor_le_orderFree
    (anchorTime : Nat) (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (dualAnchoredFloor_le_sequenced _ _ _ _ _ _ _ _ _)
    (sequencedAnchoredFloor_le_orderFree _ _ _ _ _ _ _)

/-- Both anchors before lodgement before results,
    anchored, complete, covered, duplicate-free:
    quotes exactly the order-free floor
    (liveness). -/
theorem dualAnchoredFloor_of_covered
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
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
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = orderFreeFloor l := by
  rw [dualAnchoredFloor_of_dual hseq₂ hane₂ hasub₂,
      sequencedAnchoredFloor_of_covered hseq ht hane
        hasub hune hsub hne hnd hcov]

/-- A roster record missing from the report still
    collapses the quote. -/
theorem dualAnchoredFloor_eq_zero_of_missing_report
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold dualAnchoredFloor
  split
  · split
    · exact
        sequencedAnchoredFloor_eq_zero_of_missing_report
          hp hmiss
    · rfl
  · rfl

/-- Once dual-anchored and covered, appending to
    the report never raises the quote. -/
theorem dualAnchoredFloor_append_le_of_covered
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l extra :
      List TaggedTrial}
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
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster (l ++ extra)
      ≤ dualAnchoredFloor anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  rw [dualAnchoredFloor_of_dual hseq₂ hane₂ hasub₂,
      dualAnchoredFloor_of_dual hseq₂ hane₂ hasub₂]
  exact sequencedAnchoredFloor_append_le_of_covered
    hseq ht hane hasub hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem dualAnchoredFloor_perm_l
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = dualAnchoredFloor anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster m := by
  unfold dualAnchoredFloor
  split
  · split
    · exact sequencedAnchoredFloor_perm_l h
    · rfl
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem dualAnchoredFloor_perm_roster
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = dualAnchoredFloor anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster' l := by
  unfold dualAnchoredFloor
  split
  · split
    · exact sequencedAnchoredFloor_perm_roster h
    · rfl
  · rfl

/-- Reordering the declaration cannot move it. -/
theorem dualAnchoredFloor_perm_declared
    {anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    dualAnchoredFloor anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = dualAnchoredFloor anchorTime anchored
          anchorTime₂ anchored₂ declared' lodgeTime
          resultTime roster l := by
  have hcontains :
      anchored₂.all (fun p => declared.contains p)
        = anchored₂.all
          (fun p => declared'.contains p) := by
    congr 1
    funext p
    simp [h.mem_iff]
  unfold dualAnchoredFloor
  rw [hcontains]
  split
  · split
    · exact sequencedAnchoredFloor_perm_declared h
    · rfl
  · rfl

private abbrev dualStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev dualWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: two full anchors
    quote 2; a strong-only first anchor and
    declaration against a full second anchor quote
    0; a second anchor at lodgement quotes 0; two
    strong-only anchors still quote 7, so anchor
    independence and completeness remain outside
    this gate. -/
theorem dual_anchor_floor_concrete :
    dualAnchoredFloor 0
        [dualStrongTrial, dualWeakTrial] 0
        [dualStrongTrial, dualWeakTrial]
        [dualStrongTrial, dualWeakTrial] 1 2
        [dualStrongTrial, dualWeakTrial]
        [dualStrongTrial, dualWeakTrial] = 2
    ∧ dualAnchoredFloor 0 [dualStrongTrial] 0
        [dualStrongTrial, dualWeakTrial]
        [dualStrongTrial] 1 2 [dualStrongTrial]
        [dualStrongTrial] = 0
    ∧ dualAnchoredFloor 0
        [dualStrongTrial, dualWeakTrial] 1
        [dualStrongTrial, dualWeakTrial]
        [dualStrongTrial, dualWeakTrial] 1 2
        [dualStrongTrial, dualWeakTrial]
        [dualStrongTrial, dualWeakTrial] = 0
    ∧ dualAnchoredFloor 0 [dualStrongTrial] 0
        [dualStrongTrial] [dualStrongTrial] 1 2
        [dualStrongTrial] [dualStrongTrial] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms dualAnchoredFloor_of_dual
#print axioms dualAnchoredFloor_eq_zero_of_second_late
#print axioms dualAnchoredFloor_eq_zero_of_missing_second
#print axioms dualAnchoredFloor_empty_second
#print axioms dualAnchoredFloor_le_sequenced
#print axioms dualAnchoredFloor_le_orderFree
#print axioms dualAnchoredFloor_of_covered
#print axioms dualAnchoredFloor_eq_zero_of_missing_report
#print axioms dualAnchoredFloor_append_le_of_covered
#print axioms dualAnchoredFloor_perm_l
#print axioms dualAnchoredFloor_perm_roster
#print axioms dualAnchoredFloor_perm_declared
#print axioms dual_anchor_floor_concrete
