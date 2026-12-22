import FullAnchorIdentityFloorGate

/-! Phase 256: Exact-report floor gate —
Phase 255 anchors the whole declared universe and
Phase 242 requires every roster record to appear in
the report, but nothing stops the report from also
carrying records that were never on the roster.
Such padding cannot raise the minimum-score floor,
yet it breaks attribution: the quoted number no
longer describes exactly the lodged roster, and an
unrostered record can be smuggled into the presented
evidence. Phase 256 requires the report to be exact
in the other direction too (`l ⊆ roster`), so with
coverage the report and roster agree as sets; a
padded report collapses to 0, and the quote never
exceeds Phase 255's — exactness only tightens.

Honest limits, proved concretely
(`exact_report_floor_concrete`): the full
two-identity universe with an exact report at
minimum 2 quotes 2; the same universe with an extra
unrostered strong record padded into the report
quotes 0 here while Phase 255 quoted 2; but two
strong identities with an exact report still quote
7, so this gate proves the report matches the
supplied roster, not that the roster, anchors, or
identities are authentic, independent, honestly
timestamped, or that the universe is complete.
Anchor independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain benchmark
TCB. The v1 proposer is still synthetic, not a
frontier LLM, no such trial has run against one, and
no lower-cost, margin, or superiority claim is
made. -/

/-- The exact-report quote: the Phase 255
    full-anchor identity floor when every reported
    record is on the roster, otherwise 0. -/
def exactReportFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if l.all (fun p => roster.contains p) then
    fullAnchorIdentityFloor minSize anchorTime anchored
      anchorTime₂ anchored₂ declared lodgeTime
      resultTime roster l
  else 0

/-- An exact report quotes exactly Phase 255. -/
theorem exactReportFloor_of_exact
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hexact : ∀ p ∈ l, p ∈ roster) :
    exactReportFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = fullAnchorIdentityFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  unfold exactReportFloor
  rw [if_pos]
  simp only [List.all_eq_true, List.contains_iff_mem]
  exact hexact

/-- A reported record that was never rostered —
    report padding — collapses the quote to 0. -/
theorem exactReportFloor_eq_zero_of_unrostered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ l)
    (hmiss : p ∉ roster) :
    exactReportFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold exactReportFloor
  rw [if_neg]
  simp only [List.all_eq_true, List.contains_iff_mem]
  intro h
  exact hmiss (h p hp)

/-- Exactness only tightens: never above Phase 255. -/
theorem exactReportFloor_le_full
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    exactReportFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ fullAnchorIdentityFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  unfold exactReportFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free floor. -/
theorem exactReportFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    exactReportFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (exactReportFloor_le_full _ _ _ _ _ _ _ _ _ _)
    (fullAnchorIdentityFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _)

/-- Exact report, fully anchored, identity-distinct,
    at minimum size, both anchors before lodgement
    before results, anchored, complete, covered,
    duplicate-free: quotes exactly the order-free
    floor (liveness). Report and roster then agree
    as sets. -/
theorem exactReportFloor_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hexact : ∀ p ∈ l, p ∈ roster)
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
    exactReportFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = orderFreeFloor l := by
  rw [exactReportFloor_of_exact hexact]
  exact fullAnchorIdentityFloor_of_covered hfull
    hfull₂ hid hsize hdnd hseq hseq₂ ht hane hasub
    hane₂ hasub₂ hune hsub hne hnd hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem exactReportFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    exactReportFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold exactReportFloor
  split
  · exact
      fullAnchorIdentityFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Once exact and covered, appending rostered
    records to the report never raises the quote.
    Appending an unrostered record collapses it to
    0 instead (`exactReportFloor_eq_zero_of_unrostered`). -/
theorem exactReportFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l extra :
      List TaggedTrial}
    (hexact : ∀ p ∈ l, p ∈ roster)
    (hextra : ∀ p ∈ extra, p ∈ roster)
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
    exactReportFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster (l ++ extra)
      ≤ exactReportFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  have hexact' : ∀ p ∈ l ++ extra, p ∈ roster := by
    intro p hp
    cases List.mem_append.mp hp with
    | inl h => exact hexact p h
    | inr h => exact hextra p h
  rw [exactReportFloor_of_exact hexact',
      exactReportFloor_of_exact hexact]
  exact fullAnchorIdentityFloor_append_le_of_covered
    hfull hfull₂ hid hsize hdnd hseq hseq₂ ht hane
    hasub hane₂ hasub₂ hune hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem exactReportFloor_perm_l
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    exactReportFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = exactReportFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster m := by
  unfold exactReportFloor
  have hcond :
      l.all (fun p => roster.contains p)
        = m.all (fun p => roster.contains p) := by
    induction h with
    | nil => rfl
    | cons a _ ih => simp only [List.all_cons, ih]
    | swap a b t =>
      simp only [List.all_cons]
      cases roster.contains a <;>
        cases roster.contains b <;> rfl
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [hcond]
  split
  · exact fullAnchorIdentityFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either:
    exactness is membership-based. -/
theorem exactReportFloor_perm_roster
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    exactReportFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = exactReportFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster' l := by
  unfold exactReportFloor
  have hcond :
      l.all (fun p => roster.contains p)
        = l.all (fun p => roster'.contains p) := by
    congr 1
    funext p
    have hiff : p ∈ roster ↔ p ∈ roster' :=
      ⟨fun hp => h.subset hp,
        fun hp => h.symm.subset hp⟩
    by_cases hp : p ∈ roster
    · have hp' : p ∈ roster' := hiff.mp hp
      simp [hp, hp']
    · have hp' : p ∉ roster' :=
        fun h' => hp (hiff.mpr h')
      simp [hp, hp']
  rw [hcond]
  split
  · exact fullAnchorIdentityFloor_perm_roster h
  · rfl

/-- Reordering the declaration cannot move it. -/
theorem exactReportFloor_perm_declared
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    exactReportFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = exactReportFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared' lodgeTime
          resultTime roster l := by
  unfold exactReportFloor
  split
  · exact fullAnchorIdentityFloor_perm_declared h
  · rfl

private abbrev erStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev erStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev erWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full two-identity
    universe with an exact report at minimum 2
    quotes 2; padding the report with an unrostered
    strong record quotes 0 here while Phase 255
    quoted 2; two strong identities with an exact
    report still quote 7, so roster and anchor
    authenticity remain outside this gate. -/
theorem exact_report_floor_concrete :
    exactReportFloor 2 0
        [erStrongTrial, erWeakTrial] 0
        [erStrongTrial, erWeakTrial]
        [erStrongTrial, erWeakTrial] 1 2
        [erStrongTrial, erWeakTrial]
        [erStrongTrial, erWeakTrial] = 2
    ∧ exactReportFloor 2 0
        [erStrongTrial, erWeakTrial] 0
        [erStrongTrial, erWeakTrial]
        [erStrongTrial, erWeakTrial] 1 2
        [erStrongTrial, erWeakTrial]
        [erStrongTrial, erWeakTrial, erStrongTrial₂]
        = 0
    ∧ fullAnchorIdentityFloor 2 0
        [erStrongTrial, erWeakTrial] 0
        [erStrongTrial, erWeakTrial]
        [erStrongTrial, erWeakTrial] 1 2
        [erStrongTrial, erWeakTrial]
        [erStrongTrial, erWeakTrial, erStrongTrial₂]
        = 2
    ∧ exactReportFloor 2 0
        [erStrongTrial, erStrongTrial₂] 0
        [erStrongTrial, erStrongTrial₂]
        [erStrongTrial, erStrongTrial₂] 1 2
        [erStrongTrial, erStrongTrial₂]
        [erStrongTrial, erStrongTrial₂] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms exactReportFloor_of_exact
#print axioms exactReportFloor_eq_zero_of_unrostered
#print axioms exactReportFloor_le_full
#print axioms exactReportFloor_le_orderFree
#print axioms exactReportFloor_of_covered
#print axioms exactReportFloor_eq_zero_of_missing_report
#print axioms exactReportFloor_append_le_of_covered
#print axioms exactReportFloor_perm_l
#print axioms exactReportFloor_perm_roster
#print axioms exactReportFloor_perm_declared
#print axioms exact_report_floor_concrete
