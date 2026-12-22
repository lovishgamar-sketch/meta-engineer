import MinUniverseFloorGate

/-! Phase 254: Identity-distinct universe floor gate —
Phase 253 counts declared records and rejects exact
duplicates, but two different records carrying the
*same trial identity* still count as two universe
members: a strong record plus a cost-tweaked variant
of itself reaches minimum 2 and quotes 7, although
only one trial identity was ever declared. Phase 254
requires the declared identities themselves to be
duplicate-free (`(declared.map Prod.fst).Nodup`), so
the minimum universe size counts distinct trials,
not record variants; an identity-padded declaration
collapses to 0, and the quote never exceeds Phase
253's — identity distinctness only tightens.

Honest limits, proved concretely
(`identity_universe_floor_concrete`): the full
two-identity universe at minimum 2 quotes 2; the
strong record plus a same-identity variant at
minimum 2 now quotes 0 (Phase 253 quoted 7); but a
single strong identity at minimum 1 still quotes 7,
and two genuinely distinct identities that are both
strong would too, so this gate proves declared
identities are distinct, not that the minimum was
honestly chosen, the universe is complete, or the
identities correspond to honestly distinct real
trials. Identity authenticity, minimum choice,
anchor independence/authenticity/completeness,
timestamp authenticity, coverage truth, sealed
tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no such trial
has run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- The identity-distinct universe quote: the
    Phase 253 minimum-universe floor when every
    declared record carries a distinct trial
    identity, otherwise 0. -/
def identityUniverseFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if (declared.map Prod.fst).Nodup then
    minUniverseFloor minSize anchorTime anchored
      anchorTime₂ anchored₂ declared lodgeTime
      resultTime roster l
  else 0

/-- A declaration with distinct identities quotes
    exactly the Phase 253 floor. -/
theorem identityUniverseFloor_of_distinct
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hid : (declared.map Prod.fst).Nodup) :
    identityUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = minUniverseFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  unfold identityUniverseFloor
  rw [if_pos hid]

/-- A declaration reusing one trial identity
    collapses the quote to 0, however many distinct
    record variants carry it. -/
theorem identityUniverseFloor_eq_zero_of_id_dup
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hdup : ¬ (declared.map Prod.fst).Nodup) :
    identityUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold identityUniverseFloor
  rw [if_neg hdup]

/-- Identity distinctness only tightens: never
    above Phase 253. -/
theorem identityUniverseFloor_le_min
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    identityUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ minUniverseFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  unfold identityUniverseFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem identityUniverseFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    identityUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (identityUniverseFloor_le_min _ _ _ _ _ _ _ _ _ _)
    (minUniverseFloor_le_orderFree _ _ _ _ _ _ _ _ _ _)

/-- Distinct declared identities at minimum size,
    both anchors before lodgement before results,
    anchored, complete, covered, duplicate-free:
    quotes exactly the order-free floor (liveness). -/
theorem identityUniverseFloor_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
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
    identityUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = orderFreeFloor l := by
  rw [identityUniverseFloor_of_distinct hid,
      minUniverseFloor_of_covered hsize hdnd hseq
        hseq₂ ht hane hasub hane₂ hasub₂ hune hsub
        hne hnd hcov]

/-- A roster record missing from the report still
    collapses the quote. -/
theorem identityUniverseFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    identityUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold identityUniverseFloor
  split
  · exact minUniverseFloor_eq_zero_of_missing_report
      hp hmiss
  · rfl

/-- Once identity-distinct, at minimum size and
    covered, appending to the report never raises
    the quote. -/
theorem identityUniverseFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l extra :
      List TaggedTrial}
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
    identityUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster (l ++ extra)
      ≤ identityUniverseFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  rw [identityUniverseFloor_of_distinct hid,
      identityUniverseFloor_of_distinct hid]
  exact minUniverseFloor_append_le_of_covered hsize
    hdnd hseq hseq₂ ht hane hasub hane₂ hasub₂ hune
    hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem identityUniverseFloor_perm_l
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    identityUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = identityUniverseFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster m := by
  unfold identityUniverseFloor
  split
  · exact minUniverseFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem identityUniverseFloor_perm_roster
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    identityUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = identityUniverseFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster' l := by
  unfold identityUniverseFloor
  split
  · exact minUniverseFloor_perm_roster h
  · rfl

/-- Reordering the declaration cannot move it:
    identity duplicate-freeness is
    permutation-invariant. -/
theorem identityUniverseFloor_perm_declared
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    identityUniverseFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = identityUniverseFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared'
          lodgeTime resultTime roster l := by
  unfold identityUniverseFloor
  have hcond :
      (declared.map Prod.fst).Nodup
        ↔ (declared'.map Prod.fst).Nodup :=
    (h.map Prod.fst).nodup_iff
  by_cases hc : (declared.map Prod.fst).Nodup
  · rw [if_pos hc, if_pos (hcond.mp hc)]
    exact minUniverseFloor_perm_declared h
  · rw [if_neg hc, if_neg (fun hc' => hc (hcond.mpr hc'))]

private abbrev idStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

/-- Same trial identity as `idStrongTrial`, only the
    recorded cost differs: a record variant, not a
    second trial. -/
private abbrev idStrongVariant : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 99, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev idWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full two-identity
    universe at minimum 2 quotes 2; strong record
    plus its same-identity variant at minimum 2
    quotes 0 here while Phase 253 quoted 7; a
    single strong identity at minimum 1 still
    quotes 7, so minimum choice and identity
    authenticity remain outside this gate. -/
theorem identity_universe_floor_concrete :
    identityUniverseFloor 2 0
        [idStrongTrial, idWeakTrial] 0
        [idStrongTrial, idWeakTrial]
        [idStrongTrial, idWeakTrial] 1 2
        [idStrongTrial, idWeakTrial]
        [idStrongTrial, idWeakTrial] = 2
    ∧ identityUniverseFloor 2 0
        [idStrongTrial, idStrongVariant] 0
        [idStrongTrial, idStrongVariant]
        [idStrongTrial, idStrongVariant] 1 2
        [idStrongTrial, idStrongVariant]
        [idStrongTrial, idStrongVariant] = 0
    ∧ minUniverseFloor 2 0
        [idStrongTrial, idStrongVariant] 0
        [idStrongTrial, idStrongVariant]
        [idStrongTrial, idStrongVariant] 1 2
        [idStrongTrial, idStrongVariant]
        [idStrongTrial, idStrongVariant] = 7
    ∧ identityUniverseFloor 1 0 [idStrongTrial] 0
        [idStrongTrial] [idStrongTrial] 1 2
        [idStrongTrial] [idStrongTrial] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms identityUniverseFloor_of_distinct
#print axioms identityUniverseFloor_eq_zero_of_id_dup
#print axioms identityUniverseFloor_le_min
#print axioms identityUniverseFloor_le_orderFree
#print axioms identityUniverseFloor_of_covered
#print axioms identityUniverseFloor_eq_zero_of_missing_report
#print axioms identityUniverseFloor_append_le_of_covered
#print axioms identityUniverseFloor_perm_l
#print axioms identityUniverseFloor_perm_roster
#print axioms identityUniverseFloor_perm_declared
#print axioms identity_universe_floor_concrete
