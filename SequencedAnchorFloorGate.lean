import TimedAnchorFloorGate

/-! Phase 251: Sequenced-anchor floor gate —
Phase 250 requires the anchor lodged before
results and the roster lodged before results,
but independently: an anchor created after the
roster was lodged (yet before results) still
quotes, so the anchor can be fitted to the
already-lodged roster. Phase 251 sequences them:
`sequencedAnchoredFloor` quotes the timed-anchor
floor only when the anchor strictly precedes
roster lodgement; an anchor at or after
lodgement collapses to 0, and the sequenced
quote never exceeds Phase 250's timed quote —
sequencing only tightens.

Honest limits, proved concretely
(`sequenced_anchor_floor_concrete`): anchor,
then lodgement, then results quotes 2; anchor
after lodgement (still before results) or exactly
at lodgement quotes 0; but a strong-only anchor
sequenced correctly still quotes 7, so this gate
proves ordering of the supplied timestamps, not
their authenticity or the anchor's completeness.
Anchor/timestamp authenticity and completeness,
coverage truth, sealed tasks, honest spend,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- The sequenced-anchor quote: the timed-anchor
    floor when the anchor strictly precedes roster
    lodgement, otherwise 0. -/
def sequencedAnchoredFloor (anchorTime : Nat)
    (anchored declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if anchorTime < lodgeTime then
    timedAnchoredFloor anchorTime anchored declared
      lodgeTime resultTime roster l
  else 0

/-- An anchor strictly before lodgement quotes
    exactly the timed-anchor floor. -/
theorem sequencedAnchoredFloor_of_sequenced
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l : List TaggedTrial}
    (ht : anchorTime < lodgeTime) :
    sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster l
      = timedAnchoredFloor anchorTime anchored
          declared lodgeTime resultTime roster l := by
  unfold sequencedAnchoredFloor
  rw [if_pos ht]

/-- An anchor at or after lodgement collapses
    the quote to 0. -/
theorem sequencedAnchoredFloor_eq_zero_of_unsequenced
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l : List TaggedTrial}
    (ht : lodgeTime ≤ anchorTime) :
    sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster l = 0 := by
  unfold sequencedAnchoredFloor
  rw [if_neg (by omega)]

/-- Exactly at lodgement is already too late. -/
theorem sequencedAnchoredFloor_at_lodgement
    {lodgeTime resultTime : Nat}
    {anchored declared roster l : List TaggedTrial} :
    sequencedAnchoredFloor lodgeTime anchored
        declared lodgeTime resultTime roster l = 0 :=
  sequencedAnchoredFloor_eq_zero_of_unsequenced
    (Nat.le_refl _)

/-- Sequencing only tightens: never above
    Phase 250. -/
theorem sequencedAnchoredFloor_le_timed
    (anchorTime : Nat)
    (anchored declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster l
      ≤ timedAnchoredFloor anchorTime anchored
          declared lodgeTime resultTime roster l := by
  unfold sequencedAnchoredFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem sequencedAnchoredFloor_le_orderFree
    (anchorTime : Nat)
    (anchored declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (sequencedAnchoredFloor_le_timed _ _ _ _ _ _ _)
    (timedAnchoredFloor_le_orderFree _ _ _ _ _ _ _)

/-- Anchor before lodgement before results,
    anchored, complete, covered, duplicate-free:
    quotes exactly the order-free floor
    (liveness). -/
theorem sequencedAnchoredFloor_of_covered
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l : List TaggedTrial}
    (hseq : anchorTime < lodgeTime)
    (ht : lodgeTime < resultTime)
    (hane : anchored ≠ [])
    (hasub : ∀ p ∈ anchored, p ∈ declared)
    (hune : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [sequencedAnchoredFloor_of_sequenced hseq,
      timedAnchoredFloor_of_covered
        (Nat.lt_trans hseq ht) ht hane hasub hune
        hsub hne hnd hcov]

/-- A roster record missing from the report still
    collapses the quote. -/
theorem sequencedAnchoredFloor_eq_zero_of_missing_report
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l : List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster l = 0 := by
  unfold sequencedAnchoredFloor
  split
  · exact timedAnchoredFloor_eq_zero_of_missing_report
      hp hmiss
  · rfl

/-- Once sequenced, anchored and covered,
    appending to the report never raises the
    quote. -/
theorem sequencedAnchoredFloor_append_le_of_covered
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l extra :
      List TaggedTrial}
    (hseq : anchorTime < lodgeTime)
    (ht : lodgeTime < resultTime)
    (hane : anchored ≠ [])
    (hasub : ∀ p ∈ anchored, p ∈ declared)
    (hune : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster
        (l ++ extra)
      ≤ sequencedAnchoredFloor anchorTime anchored
          declared lodgeTime resultTime roster l := by
  rw [sequencedAnchoredFloor_of_sequenced hseq,
      sequencedAnchoredFloor_of_sequenced hseq]
  exact timedAnchoredFloor_append_le_of_covered
    (Nat.lt_trans hseq ht) ht hane hasub hune hsub
    hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem sequencedAnchoredFloor_perm_l
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster l
      = sequencedAnchoredFloor anchorTime anchored
          declared lodgeTime resultTime roster m := by
  unfold sequencedAnchoredFloor
  split
  · exact timedAnchoredFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem sequencedAnchoredFloor_perm_roster
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster l
      = sequencedAnchoredFloor anchorTime anchored
          declared lodgeTime resultTime roster' l := by
  unfold sequencedAnchoredFloor
  split
  · exact timedAnchoredFloor_perm_roster h
  · rfl

/-- Reordering the declaration cannot move it. -/
theorem sequencedAnchoredFloor_perm_declared
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    sequencedAnchoredFloor anchorTime anchored
        declared lodgeTime resultTime roster l
      = sequencedAnchoredFloor anchorTime anchored
          declared' lodgeTime resultTime roster l := by
  unfold sequencedAnchoredFloor
  split
  · exact timedAnchoredFloor_perm_declared h
  · rfl

/-- Honest limits, concretely: correctly
    sequenced full anchor quotes 2; anchor after
    or exactly at lodgement quotes 0; strong-only
    anchor correctly sequenced still quotes 7, so
    anchor authenticity and completeness remain
    outside this gate. -/
theorem sequenced_anchor_floor_concrete :
    sequencedAnchoredFloor 0 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] 1 2 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] = 2
    ∧ sequencedAnchoredFloor 2 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] 1 3 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] = 0
    ∧ sequencedAnchoredFloor 1 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] 1 2 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] = 0
    ∧ sequencedAnchoredFloor 0 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)] 1 2 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms sequencedAnchoredFloor_of_sequenced
#print axioms sequencedAnchoredFloor_eq_zero_of_unsequenced
#print axioms sequencedAnchoredFloor_at_lodgement
#print axioms sequencedAnchoredFloor_le_timed
#print axioms sequencedAnchoredFloor_le_orderFree
#print axioms sequencedAnchoredFloor_of_covered
#print axioms sequencedAnchoredFloor_eq_zero_of_missing_report
#print axioms sequencedAnchoredFloor_append_le_of_covered
#print axioms sequencedAnchoredFloor_perm_l
#print axioms sequencedAnchoredFloor_perm_roster
#print axioms sequencedAnchoredFloor_perm_declared
#print axioms sequenced_anchor_floor_concrete
