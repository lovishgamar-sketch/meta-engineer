import PermutationReportFloorGate

/-! Phase 258: Exact-roster floor gate —
Phase 257 makes the report a permutation of the
roster, and earlier phases require the declared
universe to sit inside the roster
(`declared ⊆ roster`), but nothing stops the roster
from also carrying records that were never declared.
Such roster padding cannot raise the minimum-score
floor, yet it breaks attribution in the other
direction: the quote then describes a larger set
than the anchored, identity-distinct declared
universe, and an undeclared record can be smuggled
into the lodged roster. Phase 258 additionally
requires the roster to be exact against the
declaration (`roster ⊆ declared`); with completeness,
coverage, exact report and duplicate-freeness,
declared, roster and report are then all
permutations of each other — same records, same
length, order aside
(`exactRoster_perm_declared_of_covered`,
`exactRoster_report_perm_declared_of_covered`,
`exactRoster_lengths_eq_of_covered`). A rostered
but undeclared record collapses to 0, and the quote
never exceeds Phase 257's — this only tightens.

Honest limits, proved concretely
(`exact_roster_floor_concrete`): the full
two-identity universe with exact roster and report
at minimum 2 quotes 2; padding the roster (and
report) with an undeclared strong record quotes 0
here while Phase 257 quoted 2; but two strong
identities with exact roster and report still quote
7, so this gate proves declared, roster and report
agree as supplied, not that any of them, the
anchors, or the identities are authentic,
independent, or honestly timestamped, or that the
universe is complete. Anchor independence,
authenticity and completeness, timestamp
authenticity, identity authenticity, minimum
choice, coverage truth, sealed tasks, honest spend,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB.
The v1 proposer is still synthetic, not a frontier
LLM, no such trial has run against one, and no
lower-cost, margin, or superiority claim is made. -/

/-- The exact-roster quote: the Phase 257
    permutation-report floor when every rostered
    record is in the declared universe, otherwise
    0. -/
def exactRosterFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if roster.all (fun p => declared.contains p) then
    permutationReportFloor minSize anchorTime
      anchored anchorTime₂ anchored₂ declared
      lodgeTime resultTime roster l
  else 0

/-- An exact roster quotes exactly Phase 257. -/
theorem exactRosterFloor_of_exact
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hexact : ∀ p ∈ roster, p ∈ declared) :
    exactRosterFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = permutationReportFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  unfold exactRosterFloor
  rw [if_pos]
  simp only [List.all_eq_true, List.contains_iff_mem]
  exact hexact

/-- A rostered record that was never declared —
    roster padding — collapses the quote to 0. -/
theorem exactRosterFloor_eq_zero_of_undeclared
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ declared) :
    exactRosterFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold exactRosterFloor
  rw [if_neg]
  simp only [List.all_eq_true, List.contains_iff_mem]
  intro h
  exact hmiss (h p hp)

/-- Exactness only tightens: never above Phase 257. -/
theorem exactRosterFloor_le_permutation
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    exactRosterFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ permutationReportFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  unfold exactRosterFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free floor. -/
theorem exactRosterFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    exactRosterFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (exactRosterFloor_le_permutation _ _ _ _ _ _ _ _ _ _)
    (permutationReportFloor_le_orderFree
      _ _ _ _ _ _ _ _ _ _)

/-- The new content: a complete, exact,
    duplicate-free roster is a permutation of the
    declared universe. -/
theorem exactRoster_perm_declared_of_covered
    {declared roster : List TaggedTrial}
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hexact : ∀ p ∈ roster, p ∈ declared)
    (hnd : roster.Nodup) (hdnd : declared.Nodup) :
    List.Perm roster declared :=
  (List.perm_ext_iff_of_nodup hnd hdnd).mpr
    (fun p => ⟨fun hp => hexact p hp,
      fun hp => hsub p hp⟩)

/-- Hence, with an exact covered duplicate-free
    report, the report itself is a permutation of
    the declared universe: declared, roster and
    report are the same records, order aside. -/
theorem exactRoster_report_perm_declared_of_covered
    {declared roster l : List TaggedTrial}
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hexact : ∀ p ∈ roster, p ∈ declared)
    (hexactL : ∀ p ∈ l, p ∈ roster)
    (hcov : ∀ p ∈ roster, p ∈ l)
    (hlnd : l.Nodup) (hnd : roster.Nodup)
    (hdnd : declared.Nodup) :
    List.Perm l declared :=
  (permutationReport_perm_roster_of_covered
    hexactL hcov hlnd hnd).trans
    (exactRoster_perm_declared_of_covered
      hsub hexact hnd hdnd)

/-- Hence all three lengths agree: no count
    inflation at any stage. -/
theorem exactRoster_lengths_eq_of_covered
    {declared roster l : List TaggedTrial}
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hexact : ∀ p ∈ roster, p ∈ declared)
    (hexactL : ∀ p ∈ l, p ∈ roster)
    (hcov : ∀ p ∈ roster, p ∈ l)
    (hlnd : l.Nodup) (hnd : roster.Nodup)
    (hdnd : declared.Nodup) :
    l.length = declared.length
      ∧ roster.length = declared.length :=
  ⟨(exactRoster_report_perm_declared_of_covered
      hsub hexact hexactL hcov hlnd hnd hdnd).length_eq,
   (exactRoster_perm_declared_of_covered
      hsub hexact hnd hdnd).length_eq⟩

/-- Exact roster and report, fully anchored,
    identity-distinct, at minimum size, both anchors
    before lodgement before results, anchored,
    complete, covered, duplicate-free: quotes
    exactly the order-free floor (liveness). -/
theorem exactRosterFloor_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hexactR : ∀ p ∈ roster, p ∈ declared)
    (hlnd : l.Nodup)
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
    exactRosterFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = orderFreeFloor l := by
  rw [exactRosterFloor_of_exact hexactR]
  exact permutationReportFloor_of_covered hlnd
    hexact hfull hfull₂ hid hsize hdnd hseq hseq₂ ht
    hane hasub hane₂ hasub₂ hune hsub hne hnd hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem exactRosterFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    exactRosterFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l = 0 := by
  unfold exactRosterFloor
  split
  · exact
      permutationReportFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Once exact, covered and duplicate-free,
    appending further rostered records (keeping the
    report duplicate-free) never raises the quote. -/
theorem exactRosterFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l extra :
      List TaggedTrial}
    (hexactR : ∀ p ∈ roster, p ∈ declared)
    (hlnd : l.Nodup)
    (hlend : (l ++ extra).Nodup)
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
    exactRosterFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster (l ++ extra)
      ≤ exactRosterFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  rw [exactRosterFloor_of_exact hexactR,
      exactRosterFloor_of_exact hexactR]
  exact permutationReportFloor_append_le_of_covered
    hlnd hlend hexact hextra hfull hfull₂ hid hsize
    hdnd hseq hseq₂ ht hane hasub hane₂ hasub₂ hune
    hsub hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem exactRosterFloor_perm_l
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    exactRosterFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = exactRosterFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster m := by
  unfold exactRosterFloor
  split
  · exact permutationReportFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either:
    exactness is permutation-invariant. -/
theorem exactRosterFloor_perm_roster
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    exactRosterFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = exactRosterFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster' l := by
  by_cases hexact : ∀ p ∈ roster, p ∈ declared
  · have hexact' : ∀ p ∈ roster', p ∈ declared :=
      fun p hp => hexact p (h.mem_iff.mpr hp)
    rw [exactRosterFloor_of_exact hexact,
        exactRosterFloor_of_exact hexact']
    exact permutationReportFloor_perm_roster h
  · have hex : ∃ p, p ∈ roster ∧ p ∉ declared :=
      Classical.byContradiction (fun hcon =>
        hexact (fun p hp =>
          Classical.byContradiction
            (fun hm => hcon ⟨p, hp, hm⟩)))
    obtain ⟨p, hp, hmiss⟩ := hex
    rw [exactRosterFloor_eq_zero_of_undeclared hp hmiss,
        exactRosterFloor_eq_zero_of_undeclared
          (h.mem_iff.mp hp) hmiss]

/-- Reordering the declaration cannot move it. -/
theorem exactRosterFloor_perm_declared
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    exactRosterFloor minSize anchorTime anchored
        anchorTime₂ anchored₂ declared lodgeTime
        resultTime roster l
      = exactRosterFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared' lodgeTime
          resultTime roster l := by
  by_cases hexact : ∀ p ∈ roster, p ∈ declared
  · have hexact' : ∀ p ∈ roster, p ∈ declared' :=
      fun p hp => h.mem_iff.mp (hexact p hp)
    rw [exactRosterFloor_of_exact hexact,
        exactRosterFloor_of_exact hexact']
    exact permutationReportFloor_perm_declared h
  · have hex : ∃ p, p ∈ roster ∧ p ∉ declared :=
      Classical.byContradiction (fun hcon =>
        hexact (fun p hp =>
          Classical.byContradiction
            (fun hm => hcon ⟨p, hp, hm⟩)))
    obtain ⟨p, hp, hmiss⟩ := hex
    have hmiss' : p ∉ declared' :=
      fun hp' => hmiss (h.mem_iff.mpr hp')
    rw [exactRosterFloor_eq_zero_of_undeclared hp hmiss,
        exactRosterFloor_eq_zero_of_undeclared hp hmiss']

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
    universe with exact roster and report at minimum
    2 quotes 2; padding roster and report with an
    undeclared strong record quotes 0 here while
    Phase 257 quoted 2; two strong identities with
    exact roster and report still quote 7, so
    authenticity remains outside this gate. -/
theorem exact_roster_floor_concrete :
    exactRosterFloor 2 0
        [erStrongTrial, erWeakTrial] 0
        [erStrongTrial, erWeakTrial]
        [erStrongTrial, erWeakTrial] 1 2
        [erStrongTrial, erWeakTrial]
        [erStrongTrial, erWeakTrial] = 2
    ∧ exactRosterFloor 2 0
        [erStrongTrial, erWeakTrial] 0
        [erStrongTrial, erWeakTrial]
        [erStrongTrial, erWeakTrial] 1 2
        [erStrongTrial, erWeakTrial, erStrongTrial₂]
        [erStrongTrial, erWeakTrial, erStrongTrial₂]
        = 0
    ∧ permutationReportFloor 2 0
        [erStrongTrial, erWeakTrial] 0
        [erStrongTrial, erWeakTrial]
        [erStrongTrial, erWeakTrial] 1 2
        [erStrongTrial, erWeakTrial, erStrongTrial₂]
        [erStrongTrial, erWeakTrial, erStrongTrial₂]
        = 2
    ∧ exactRosterFloor 2 0
        [erStrongTrial, erStrongTrial₂] 0
        [erStrongTrial, erStrongTrial₂]
        [erStrongTrial, erStrongTrial₂] 1 2
        [erStrongTrial, erStrongTrial₂]
        [erStrongTrial, erStrongTrial₂] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms exactRosterFloor_of_exact
#print axioms exactRosterFloor_eq_zero_of_undeclared
#print axioms exactRosterFloor_le_permutation
#print axioms exactRosterFloor_le_orderFree
#print axioms exactRoster_perm_declared_of_covered
#print axioms
  exactRoster_report_perm_declared_of_covered
#print axioms exactRoster_lengths_eq_of_covered
#print axioms exactRosterFloor_of_covered
#print axioms
  exactRosterFloor_eq_zero_of_missing_report
#print axioms exactRosterFloor_append_le_of_covered
#print axioms exactRosterFloor_perm_l
#print axioms exactRosterFloor_perm_roster
#print axioms exactRosterFloor_perm_declared
#print axioms exact_roster_floor_concrete
