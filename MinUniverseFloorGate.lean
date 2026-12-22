import DualAnchorFloorGate

/-! Phase 253: Minimum-universe floor gate —
Phase 252's two anchors can both list only the
single strong record, and a one-record universe
still quotes 7: a tiny declared universe games
the floor. Phase 253 adds a supplied minimum
universe size: `minUniverseFloor` quotes the
dual-anchor floor only when the declaration has
at least `minSize` records and is duplicate-free
(so padding the declaration with copies of the
strong record cannot reach the minimum); a
smaller or duplicate-padded declaration collapses
to 0, and the quote never exceeds Phase 252's —
a minimum size only tightens.

Honest limits, proved concretely
(`min_universe_floor_concrete`): the full
two-record universe at minimum 2 quotes 2; the
strong-only universe at minimum 2 now quotes 0
(Phase 252 quoted 7); a duplicate-padded
declaration `[strong, strong]` at minimum 2
quotes 0; but the strong-only universe at
minimum 1 still quotes 7, so this gate enforces
the supplied minimum, not that the minimum was
honestly chosen or that the universe is complete.
Minimum choice, anchor independence, authenticity
and completeness, timestamp authenticity, coverage
truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and
the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier
LLM, no such trial has run against one, and no
lower-cost, margin, or superiority claim is made. -/

/-- The minimum-universe quote: the dual-anchor
    floor when the declaration reaches the minimum
    size without duplicates, otherwise 0. -/
def minUniverseFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if minSize ≤ declared.length ∧ declared.Nodup then
    dualAnchoredFloor anchorTime anchored
      anchorTime₂ anchored₂ declared lodgeTime
      resultTime roster l
  else 0

/-- A declaration at or above the minimum size,
    duplicate-free, quotes exactly the dual-anchor
    floor. -/
theorem minUniverseFloor_of_min
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hsize : minSize ≤ declared.length)
    (hnd : declared.Nodup) :
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = dualAnchoredFloor anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  unfold minUniverseFloor
  rw [if_pos ⟨hsize, hnd⟩]

/-- A declaration below the minimum size collapses
    the quote to 0. -/
theorem minUniverseFloor_eq_zero_of_small
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hsmall : declared.length < minSize) :
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold minUniverseFloor
  rw [if_neg]
  intro h
  omega

/-- A duplicate-padded declaration collapses the
    quote to 0, however long it is. -/
theorem minUniverseFloor_eq_zero_of_dup
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hdup : ¬ declared.Nodup) :
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold minUniverseFloor
  rw [if_neg]
  intro h
  exact hdup h.2

/-- A minimum size only tightens: never above
    Phase 252. -/
theorem minUniverseFloor_le_dual
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ dualAnchoredFloor anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  unfold minUniverseFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem minUniverseFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (minUniverseFloor_le_dual _ _ _ _ _ _ _ _ _ _)
    (dualAnchoredFloor_le_orderFree _ _ _ _ _ _ _ _ _)

/-- Both anchors before lodgement before results,
    anchored, complete, covered, duplicate-free,
    and the declaration at minimum size: quotes
    exactly the order-free floor (liveness). -/
theorem minUniverseFloor_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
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
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = orderFreeFloor l := by
  rw [minUniverseFloor_of_min hsize hdnd,
      dualAnchoredFloor_of_covered hseq hseq₂ ht hane
        hasub hane₂ hasub₂ hune hsub hne hnd hcov]

/-- A roster record missing from the report still
    collapses the quote. -/
theorem minUniverseFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold minUniverseFloor
  split
  · exact dualAnchoredFloor_eq_zero_of_missing_report
      hp hmiss
  · rfl

/-- Once at minimum size and covered, appending to
    the report never raises the quote. -/
theorem minUniverseFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l extra :
      List TaggedTrial}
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
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster (l ++ extra)
      ≤ minUniverseFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  rw [minUniverseFloor_of_min hsize hdnd,
      minUniverseFloor_of_min hsize hdnd]
  exact dualAnchoredFloor_append_le_of_covered
    hseq hseq₂ ht hane hasub hane₂ hasub₂ hune hsub
    hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem minUniverseFloor_perm_l
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = minUniverseFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster m := by
  unfold minUniverseFloor
  split
  · exact dualAnchoredFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem minUniverseFloor_perm_roster
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = minUniverseFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster' l := by
  unfold minUniverseFloor
  split
  · exact dualAnchoredFloor_perm_roster h
  · rfl

/-- Reordering the declaration cannot move it:
    length and duplicate-freeness are
    permutation-invariant. -/
theorem minUniverseFloor_perm_declared
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    minUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = minUniverseFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared' lodgeTime
          resultTime roster l := by
  unfold minUniverseFloor
  have hcond :
      (minSize ≤ declared.length ∧ declared.Nodup)
        ↔ (minSize ≤ declared'.length
            ∧ declared'.Nodup) := by
    rw [h.length_eq, h.nodup_iff]
  by_cases hc :
      minSize ≤ declared.length ∧ declared.Nodup
  · rw [if_pos hc, if_pos (hcond.mp hc)]
    exact dualAnchoredFloor_perm_declared h
  · rw [if_neg hc, if_neg (fun hc' => hc (hcond.mpr hc'))]

private abbrev minStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev minWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full universe at
    minimum 2 quotes 2; strong-only at minimum 2
    quotes 0; duplicate-padded declaration at
    minimum 2 quotes 0; strong-only at minimum 1
    still quotes 7, so the supplied minimum's
    honesty remains outside this gate. -/
theorem min_universe_floor_concrete :
    minUniverseFloor 2 0
        [minStrongTrial, minWeakTrial] 0
        [minStrongTrial, minWeakTrial]
        [minStrongTrial, minWeakTrial] 1 2
        [minStrongTrial, minWeakTrial]
        [minStrongTrial, minWeakTrial] = 2
    ∧ minUniverseFloor 2 0 [minStrongTrial] 0
        [minStrongTrial] [minStrongTrial] 1 2
        [minStrongTrial] [minStrongTrial] = 0
    ∧ minUniverseFloor 2 0 [minStrongTrial] 0
        [minStrongTrial]
        [minStrongTrial, minStrongTrial] 1 2
        [minStrongTrial] [minStrongTrial] = 0
    ∧ minUniverseFloor 1 0 [minStrongTrial] 0
        [minStrongTrial] [minStrongTrial] 1 2
        [minStrongTrial] [minStrongTrial] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms minUniverseFloor_of_min
#print axioms minUniverseFloor_eq_zero_of_small
#print axioms minUniverseFloor_eq_zero_of_dup
#print axioms minUniverseFloor_le_dual
#print axioms minUniverseFloor_le_orderFree
#print axioms minUniverseFloor_of_covered
#print axioms minUniverseFloor_eq_zero_of_missing_report
#print axioms minUniverseFloor_append_le_of_covered
#print axioms minUniverseFloor_perm_l
#print axioms minUniverseFloor_perm_roster
#print axioms minUniverseFloor_perm_declared
#print axioms min_universe_floor_concrete
