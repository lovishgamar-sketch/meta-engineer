import ExactReportFloorGate

/-! Phase 257: Permutation-report floor gate —
Phase 256 makes the report exact as a set
(`l ⊆ roster`, with coverage `roster ⊆ l`), but a
record could still be reported twice. Duplication
cannot raise the minimum-score floor, yet the
presented evidence is then not the lodged roster
itself: counts derived from the report (how many
records were presented) would overstate the roster.
Phase 257 additionally requires the report to be
duplicate-free (`l.Nodup`); with exactness, coverage
and the duplicate-free roster, the report is then a
permutation of the roster — same records, same
length, order aside
(`permutationReport_perm_roster_of_covered`,
`permutationReport_length_eq_of_covered`). A
duplicated report record collapses to 0, and the
quote never exceeds Phase 256's — this only
tightens.

Honest limits, proved concretely
(`permutation_report_floor_concrete`): the full
two-identity universe with an exact duplicate-free
report at minimum 2 quotes 2; repeating a rostered
record in the report quotes 0 here while Phase 256
quoted 2; but two strong identities with an exact
duplicate-free report still quote 7, so this gate
proves the report is a permutation of the supplied
roster, not that the roster, anchors, or identities
are authentic, independent, or honestly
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

/-- The permutation-report quote: the Phase 256
    exact-report floor when the report itself is
    duplicate-free, otherwise 0. -/
def permutationReportFloor (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if decide l.Nodup then
    exactReportFloor minSize anchorTime anchored
      anchorTime₂ anchored₂ declared lodgeTime
      resultTime roster l
  else 0

/-- A duplicate-free report quotes exactly
    Phase 256. -/
theorem permutationReportFloor_of_nodup
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hlnd : l.Nodup) :
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster l
      = exactReportFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  unfold permutationReportFloor
  rw [if_pos (decide_eq_true hlnd)]

/-- A duplicated report record collapses the quote
    to 0, even if every reported record is
    rostered. -/
theorem permutationReportFloor_eq_zero_of_dup
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    (hdup : ¬ l.Nodup) :
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster l = 0 := by
  unfold permutationReportFloor
  rw [if_neg]
  intro h
  exact hdup (of_decide_eq_true h)

/-- Duplicate-freeness only tightens: never above
    Phase 256. -/
theorem permutationReportFloor_le_exact
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster l
      ≤ exactReportFloor minSize anchorTime anchored
          anchorTime₂ anchored₂ declared lodgeTime
          resultTime roster l := by
  unfold permutationReportFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free floor. -/
theorem permutationReportFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans
    (permutationReportFloor_le_exact _ _ _ _ _ _ _ _ _ _)
    (exactReportFloor_le_orderFree _ _ _ _ _ _ _ _ _ _)

/-- The new content: an exact, covered,
    duplicate-free report over a duplicate-free
    roster is a permutation of that roster — the
    presented evidence is the lodged roster itself,
    order aside. -/
theorem permutationReport_perm_roster_of_covered
    {roster l : List TaggedTrial}
    (hexact : ∀ p ∈ l, p ∈ roster)
    (hcov : ∀ p ∈ roster, p ∈ l)
    (hlnd : l.Nodup) (hnd : roster.Nodup) :
    List.Perm l roster :=
  (List.perm_ext_iff_of_nodup hlnd hnd).mpr
    (fun p => ⟨fun hp => hexact p hp,
      fun hp => hcov p hp⟩)

/-- Hence report and roster have exactly the same
    length: no presented-count inflation. -/
theorem permutationReport_length_eq_of_covered
    {roster l : List TaggedTrial}
    (hexact : ∀ p ∈ l, p ∈ roster)
    (hcov : ∀ p ∈ roster, p ∈ l)
    (hlnd : l.Nodup) (hnd : roster.Nodup) :
    l.length = roster.length :=
  (permutationReport_perm_roster_of_covered
    hexact hcov hlnd hnd).length_eq

/-- Duplicate-free exact report, fully anchored,
    identity-distinct, at minimum size, both anchors
    before lodgement before results, anchored,
    complete, covered, duplicate-free roster: quotes
    exactly the order-free floor (liveness). -/
theorem permutationReportFloor_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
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
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [permutationReportFloor_of_nodup hlnd]
  exact exactReportFloor_of_covered hexact hfull
    hfull₂ hid hsize hdnd hseq hseq₂ ht hane hasub
    hane₂ hasub₂ hune hsub hne hnd hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem permutationReportFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster l = 0 := by
  unfold permutationReportFloor
  split
  · exact
      exactReportFloor_eq_zero_of_missing_report
        hp hmiss
  · rfl

/-- Appending a record already in the report
    collapses the quote: the appended report is no
    longer duplicate-free. -/
theorem permutationReportFloor_eq_zero_of_append_overlap
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l extra :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ l)
    (hpe : p ∈ extra) :
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster (l ++ extra)
      = 0 := by
  apply permutationReportFloor_eq_zero_of_dup
  intro hnd
  have hdisj := (List.nodup_append.mp hnd).2.2
  exact @hdisj p hp p hpe rfl

/-- Once exact, covered and duplicate-free,
    appending further rostered records (keeping the
    report duplicate-free) never raises the quote. -/
theorem permutationReportFloor_append_le_of_covered
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l extra :
      List TaggedTrial}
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
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster (l ++ extra)
      ≤ permutationReportFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster l := by
  rw [permutationReportFloor_of_nodup hlend,
      permutationReportFloor_of_nodup hlnd]
  exact exactReportFloor_append_le_of_covered
    hexact hextra hfull hfull₂ hid hsize hdnd hseq
    hseq₂ ht hane hasub hane₂ hasub₂ hune hsub hne
    hnd hcov

/-- Reordering the report cannot move the quote:
    duplicate-freeness is permutation-invariant. -/
theorem permutationReportFloor_perm_l
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster l m :
      List TaggedTrial}
    (h : List.Perm l m) :
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster l
      = permutationReportFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster m := by
  by_cases hlnd : l.Nodup
  · have hmnd : m.Nodup := h.nodup_iff.mp hlnd
    rw [permutationReportFloor_of_nodup hlnd,
        permutationReportFloor_of_nodup hmnd]
    exact exactReportFloor_perm_l h
  · have hmnd : ¬ m.Nodup :=
      fun hm => hlnd (h.nodup_iff.mpr hm)
    rw [permutationReportFloor_eq_zero_of_dup hlnd,
        permutationReportFloor_eq_zero_of_dup hmnd]

/-- Reordering the roster cannot move it either. -/
theorem permutationReportFloor_perm_roster
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared roster roster' l :
      List TaggedTrial}
    (h : List.Perm roster roster') :
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster l
      = permutationReportFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared
          lodgeTime resultTime roster' l := by
  unfold permutationReportFloor
  split
  · exact exactReportFloor_perm_roster h
  · rfl

/-- Reordering the declaration cannot move it. -/
theorem permutationReportFloor_perm_declared
    {minSize anchorTime anchorTime₂ lodgeTime
      resultTime : Nat}
    {anchored anchored₂ declared declared' roster l :
      List TaggedTrial}
    (h : List.Perm declared declared') :
    permutationReportFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ declared
        lodgeTime resultTime roster l
      = permutationReportFloor minSize anchorTime
          anchored anchorTime₂ anchored₂ declared'
          lodgeTime resultTime roster l := by
  unfold permutationReportFloor
  split
  · exact exactReportFloor_perm_declared h
  · rfl

private abbrev prStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev prStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev prWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

/-- Honest limits, concretely: full two-identity
    universe with an exact duplicate-free report at
    minimum 2 quotes 2; repeating a rostered record
    in the report quotes 0 here while Phase 256
    quoted 2; two strong identities with an exact
    duplicate-free report still quote 7, so roster
    and anchor authenticity remain outside this
    gate. -/
theorem permutation_report_floor_concrete :
    permutationReportFloor 2 0
        [prStrongTrial, prWeakTrial] 0
        [prStrongTrial, prWeakTrial]
        [prStrongTrial, prWeakTrial] 1 2
        [prStrongTrial, prWeakTrial]
        [prStrongTrial, prWeakTrial] = 2
    ∧ permutationReportFloor 2 0
        [prStrongTrial, prWeakTrial] 0
        [prStrongTrial, prWeakTrial]
        [prStrongTrial, prWeakTrial] 1 2
        [prStrongTrial, prWeakTrial]
        [prStrongTrial, prWeakTrial, prStrongTrial]
        = 0
    ∧ exactReportFloor 2 0
        [prStrongTrial, prWeakTrial] 0
        [prStrongTrial, prWeakTrial]
        [prStrongTrial, prWeakTrial] 1 2
        [prStrongTrial, prWeakTrial]
        [prStrongTrial, prWeakTrial, prStrongTrial]
        = 2
    ∧ permutationReportFloor 2 0
        [prStrongTrial, prStrongTrial₂] 0
        [prStrongTrial, prStrongTrial₂]
        [prStrongTrial, prStrongTrial₂] 1 2
        [prStrongTrial, prStrongTrial₂]
        [prStrongTrial, prStrongTrial₂] = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms permutationReportFloor_of_nodup
#print axioms permutationReportFloor_eq_zero_of_dup
#print axioms permutationReportFloor_le_exact
#print axioms permutationReportFloor_le_orderFree
#print axioms permutationReport_perm_roster_of_covered
#print axioms permutationReport_length_eq_of_covered
#print axioms permutationReportFloor_of_covered
#print axioms
  permutationReportFloor_eq_zero_of_missing_report
#print axioms
  permutationReportFloor_eq_zero_of_append_overlap
#print axioms permutationReportFloor_append_le_of_covered
#print axioms permutationReportFloor_perm_l
#print axioms permutationReportFloor_perm_roster
#print axioms permutationReportFloor_perm_declared
#print axioms permutation_report_floor_concrete
