import AnchoredUniverseFloorGate

/-! Phase 250: Timed-anchor floor gate —
Phase 249 anchors the declared universe, but an
anchor chosen after seeing outcomes can still be
the strong-only list quoting 7. Phase 250 adds
anchor timing: `timedAnchoredFloor` quotes the
anchored floor only when the anchor was lodged
strictly before results; an anchor lodged at or
after results collapses to 0, and the timed quote
never exceeds Phase 249's anchored quote — timing
only tightens.

Honest limits, proved concretely
(`timed_anchor_floor_concrete`): full anchor
lodged early quotes 2; the same full anchor
lodged late or exactly at results quotes 0; but a
strong-only anchor lodged early still quotes 7, so
this gate proves ordering of the supplied anchor
timestamp, not its authenticity or the anchor's
completeness. Anchor/timestamp authenticity and
completeness, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- The timed-anchor quote: the anchored floor
    when the anchor was lodged strictly before
    results, otherwise 0. -/
def timedAnchoredFloor (anchorTime : Nat)
    (anchored declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if anchorTime < resultTime then
    anchoredFloor anchored declared lodgeTime
      resultTime roster l
  else 0

/-- An anchor lodged strictly before results
    quotes exactly the anchored floor. -/
theorem timedAnchoredFloor_of_early
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l : List TaggedTrial}
    (ht : anchorTime < resultTime) :
    timedAnchoredFloor anchorTime anchored declared
        lodgeTime resultTime roster l
      = anchoredFloor anchored declared lodgeTime
          resultTime roster l := by
  unfold timedAnchoredFloor
  rw [if_pos ht]

/-- An anchor lodged at or after results
    collapses the quote to 0. -/
theorem timedAnchoredFloor_eq_zero_of_late
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l : List TaggedTrial}
    (ht : resultTime ≤ anchorTime) :
    timedAnchoredFloor anchorTime anchored declared
        lodgeTime resultTime roster l = 0 := by
  unfold timedAnchoredFloor
  rw [if_neg (by omega)]

/-- Exactly at results is already too late. -/
theorem timedAnchoredFloor_at_results
    {resultTime lodgeTime : Nat}
    {anchored declared roster l : List TaggedTrial} :
    timedAnchoredFloor resultTime anchored declared
        lodgeTime resultTime roster l = 0 :=
  timedAnchoredFloor_eq_zero_of_late (Nat.le_refl _)

/-- Anchor timing only tightens: never above
    Phase 249. -/
theorem timedAnchoredFloor_le_anchored
    (anchorTime : Nat)
    (anchored declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    timedAnchoredFloor anchorTime anchored declared
        lodgeTime resultTime roster l
      ≤ anchoredFloor anchored declared lodgeTime
          resultTime roster l := by
  unfold timedAnchoredFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem timedAnchoredFloor_le_orderFree
    (anchorTime : Nat)
    (anchored declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    timedAnchoredFloor anchorTime anchored declared
        lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (timedAnchoredFloor_le_anchored _ _ _ _ _ _ _)
    (anchoredFloor_le_orderFree _ _ _ _ _ _)

/-- Early anchor, early lodgement, anchored,
    complete, covered, duplicate-free: quotes
    exactly the order-free floor (liveness). -/
theorem timedAnchoredFloor_of_covered
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l : List TaggedTrial}
    (hat : anchorTime < resultTime)
    (ht : lodgeTime < resultTime)
    (hane : anchored ≠ [])
    (hasub : ∀ p ∈ anchored, p ∈ declared)
    (hune : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    timedAnchoredFloor anchorTime anchored declared
        lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [timedAnchoredFloor_of_early hat,
      anchoredFloor_of_covered ht hane hasub hune
        hsub hne hnd hcov]

/-- A roster record missing from the report still
    collapses the quote. -/
theorem timedAnchoredFloor_eq_zero_of_missing_report
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l : List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    timedAnchoredFloor anchorTime anchored declared
        lodgeTime resultTime roster l = 0 := by
  unfold timedAnchoredFloor
  split
  · exact anchoredFloor_eq_zero_of_missing_report
      hp hmiss
  · rfl

/-- Once timed, anchored and covered early,
    appending to the report never raises the
    quote. -/
theorem timedAnchoredFloor_append_le_of_covered
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l extra :
      List TaggedTrial}
    (hat : anchorTime < resultTime)
    (ht : lodgeTime < resultTime)
    (hane : anchored ≠ [])
    (hasub : ∀ p ∈ anchored, p ∈ declared)
    (hune : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    timedAnchoredFloor anchorTime anchored declared
        lodgeTime resultTime roster (l ++ extra)
      ≤ timedAnchoredFloor anchorTime anchored
          declared lodgeTime resultTime roster l := by
  rw [timedAnchoredFloor_of_early hat,
      timedAnchoredFloor_of_early hat]
  exact anchoredFloor_append_le_of_covered
    ht hane hasub hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem timedAnchoredFloor_perm_l
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    timedAnchoredFloor anchorTime anchored declared
        lodgeTime resultTime roster l
      = timedAnchoredFloor anchorTime anchored
          declared lodgeTime resultTime roster m := by
  unfold timedAnchoredFloor
  split
  · exact anchoredFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem timedAnchoredFloor_perm_roster
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    timedAnchoredFloor anchorTime anchored declared
        lodgeTime resultTime roster l
      = timedAnchoredFloor anchorTime anchored
          declared lodgeTime resultTime roster' l := by
  unfold timedAnchoredFloor
  split
  · exact anchoredFloor_perm_roster h
  · rfl

/-- Reordering the declaration cannot move it. -/
theorem timedAnchoredFloor_perm_declared
    {anchorTime lodgeTime resultTime : Nat}
    {anchored declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    timedAnchoredFloor anchorTime anchored declared
        lodgeTime resultTime roster l
      = timedAnchoredFloor anchorTime anchored
          declared' lodgeTime resultTime roster l := by
  unfold timedAnchoredFloor
  split
  · exact anchoredFloor_perm_declared h
  · rfl

/-- Honest limits, concretely: full anchor early
    quotes 2; full anchor late or exactly at
    results quotes 0; strong-only anchor early
    still quotes 7, so anchor authenticity and
    completeness remain outside this gate. -/
theorem timed_anchor_floor_concrete :
    timedAnchoredFloor 1 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] 1 2 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] = 2
    ∧ timedAnchoredFloor 3 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] 1 2 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] = 0
    ∧ timedAnchoredFloor 2 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] 1 2 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩), (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩, ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)] = 0
    ∧ timedAnchoredFloor 1 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)] 1 2 [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩, ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms timedAnchoredFloor_of_early
#print axioms timedAnchoredFloor_eq_zero_of_late
#print axioms timedAnchoredFloor_at_results
#print axioms timedAnchoredFloor_le_anchored
#print axioms timedAnchoredFloor_le_orderFree
#print axioms timedAnchoredFloor_of_covered
#print axioms timedAnchoredFloor_eq_zero_of_missing_report
#print axioms timedAnchoredFloor_append_le_of_covered
#print axioms timedAnchoredFloor_perm_l
#print axioms timedAnchoredFloor_perm_roster
#print axioms timedAnchoredFloor_perm_declared
#print axioms timed_anchor_floor_concrete
