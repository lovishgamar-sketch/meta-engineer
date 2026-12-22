import CompleteRosterFloorGate

/-! Phase 249: Anchored-universe floor gate —
Phase 248 requires roster ⊇ declared universe,
but a declared universe listing only the strong
record still quotes 7, because the declarer
chooses the universe. Phase 249 anchors it:
`anchoredFloor` quotes the complete floor only
when a separately supplied anchored universe is
non-empty and every anchored record is in the
declared universe; an anchored record missing
from the declaration collapses the quote to 0
(`anchoredFloor_eq_zero_of_missing_anchor`), as
does an empty anchor. The anchored quote never
exceeds Phase 248's complete quote
(`anchoredFloor_le_complete`) — anchoring only
tightens.

Honest limits, proved concretely
(`anchored_universe_floor_concrete`): full
anchor, declaration and roster lodged early
quotes 2; a strong-only declaration against the
full anchor now quotes 0 (Phase 248 quoted 7);
but an anchor itself listing only the strong
record still quotes 7, so this gate proves
declared ⊇ anchored, not that the anchor was
honestly or completely chosen. Anchor
authenticity/completeness, timestamp
authenticity, coverage truth, sealed tasks,
honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- The anchored-universe quote: the complete
    floor when the anchored universe is non-empty
    and every anchored record is declared,
    otherwise 0. -/
def anchoredFloor (anchored declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if (!anchored.isEmpty
      && anchored.all (fun p => declared.contains p))
  then completeFloor declared lodgeTime resultTime
        roster l
  else 0

/-- A non-empty anchor fully contained in the
    declaration quotes exactly the complete floor. -/
theorem anchoredFloor_of_anchored
    {anchored declared roster l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (hne : anchored ≠ [])
    (hsub : ∀ p ∈ anchored, p ∈ declared) :
    anchoredFloor anchored declared lodgeTime
        resultTime roster l
      = completeFloor declared lodgeTime resultTime
          roster l := by
  unfold anchoredFloor
  rw [if_pos]
  rw [Bool.and_eq_true]
  constructor
  · cases anchored with
    | nil => exact absurd rfl hne
    | cons a t => rfl
  · rw [List.all_eq_true]
    intro p hp
    exact List.contains_iff_mem.mpr (hsub p hp)

/-- An anchored record missing from the declaration
    collapses the quote to 0, however complete the
    roster against the declaration. -/
theorem anchoredFloor_eq_zero_of_missing_anchor
    {anchored declared roster l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    {p : TaggedTrial} (hp : p ∈ anchored)
    (hmiss : p ∉ declared) :
    anchoredFloor anchored declared lodgeTime
        resultTime roster l = 0 := by
  unfold anchoredFloor
  rw [if_neg]
  intro hc
  have hall := (Bool.and_eq_true _ _).mp hc |>.2
  have hmem := List.contains_iff_mem.mp
    (List.all_eq_true.mp hall p hp)
  exact hmiss hmem

/-- An empty anchor quotes nothing: anchoring
    cannot be vacuous. -/
theorem anchoredFloor_empty_anchor
    (declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    anchoredFloor [] declared lodgeTime resultTime
        roster l = 0 := by
  unfold anchoredFloor
  simp

/-- Anchoring only tightens: never above Phase 248. -/
theorem anchoredFloor_le_complete
    (anchored declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    anchoredFloor anchored declared lodgeTime
        resultTime roster l
      ≤ completeFloor declared lodgeTime resultTime
          roster l := by
  unfold anchoredFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free floor. -/
theorem anchoredFloor_le_orderFree
    (anchored declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    anchoredFloor anchored declared lodgeTime
        resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans (anchoredFloor_le_complete _ _ _ _ _ _)
    (completeFloor_le_orderFree _ _ _ _ _)

/-- Early, anchored, complete, covered, non-empty,
    duplicate-free: quotes exactly the order-free
    floor (liveness — the gate does not reject
    everything). -/
theorem anchoredFloor_of_covered
    {anchored declared roster l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (ht : lodgeTime < resultTime)
    (hane : anchored ≠ [])
    (hasub : ∀ p ∈ anchored, p ∈ declared)
    (hune : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    anchoredFloor anchored declared lodgeTime
        resultTime roster l
      = orderFreeFloor l := by
  rw [anchoredFloor_of_anchored hane hasub,
      completeFloor_of_covered ht hune hsub hne hnd hcov]

/-- A roster record missing from the report still
    collapses the quote. -/
theorem anchoredFloor_eq_zero_of_missing_report
    {anchored declared roster l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    anchoredFloor anchored declared lodgeTime
        resultTime roster l = 0 := by
  unfold anchoredFloor
  split
  · exact completeFloor_eq_zero_of_missing_report hp hmiss
  · rfl

/-- Once anchored and covered early, appending to
    the report never raises the quote. -/
theorem anchoredFloor_append_le_of_covered
    {anchored declared roster l extra : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (ht : lodgeTime < resultTime)
    (hane : anchored ≠ [])
    (hasub : ∀ p ∈ anchored, p ∈ declared)
    (hune : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    anchoredFloor anchored declared lodgeTime
        resultTime roster (l ++ extra)
      ≤ anchoredFloor anchored declared lodgeTime
          resultTime roster l := by
  rw [anchoredFloor_of_anchored hane hasub,
      anchoredFloor_of_anchored hane hasub]
  exact completeFloor_append_le_of_covered
    ht hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem anchoredFloor_perm_l
    {anchored declared roster l m : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (h : List.Perm l m) :
    anchoredFloor anchored declared lodgeTime
        resultTime roster l
      = anchoredFloor anchored declared lodgeTime
          resultTime roster m := by
  unfold anchoredFloor
  split
  · exact completeFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem anchoredFloor_perm_roster
    {anchored declared roster roster' l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (h : List.Perm roster roster') :
    anchoredFloor anchored declared lodgeTime
        resultTime roster l
      = anchoredFloor anchored declared lodgeTime
          resultTime roster' l := by
  unfold anchoredFloor
  split
  · exact completeFloor_perm_roster h
  · rfl

/-- Reordering the declaration cannot move it. -/
theorem anchoredFloor_perm_declared
    {anchored declared declared' roster l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (h : List.Perm declared declared') :
    anchoredFloor anchored declared lodgeTime
        resultTime roster l
      = anchoredFloor anchored declared' lodgeTime
          resultTime roster l := by
  unfold anchoredFloor
  have hcond :
      (!anchored.isEmpty
        && anchored.all (fun p => declared.contains p))
      = (!anchored.isEmpty
          && anchored.all
              (fun p => declared'.contains p)) := by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.contains_iff_mem]
    constructor
    · intro hall p hp
      exact h.mem_iff.mp (hall p hp)
    · intro hall p hp
      exact h.mem_iff.mpr (hall p hp)
  rw [hcond]
  split
  · exact completeFloor_perm_universe h
  · rfl

/-- Honest limits, concretely: full anchor,
    declaration and roster early quotes 2;
    strong-only declaration against the full
    anchor quotes 0 (Phase 248 quoted 7); but a
    strong-only anchor still quotes 7, and an
    empty anchor quotes 0, so anchor
    authenticity/completeness remains outside
    this gate. -/
theorem anchored_universe_floor_concrete :
    anchoredFloor [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)] 1 2
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
      = 2
    ∧ anchoredFloor [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)] 1 2
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0
    ∧ anchoredFloor [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)] 1 2
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7
    ∧ anchoredFloor [] [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)] 1 2
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms anchoredFloor_of_anchored
#print axioms anchoredFloor_eq_zero_of_missing_anchor
#print axioms anchoredFloor_empty_anchor
#print axioms anchoredFloor_le_complete
#print axioms anchoredFloor_le_orderFree
#print axioms anchoredFloor_of_covered
#print axioms anchoredFloor_eq_zero_of_missing_report
#print axioms anchoredFloor_append_le_of_covered
#print axioms anchoredFloor_perm_l
#print axioms anchoredFloor_perm_roster
#print axioms anchoredFloor_perm_declared
#print axioms anchored_universe_floor_concrete
