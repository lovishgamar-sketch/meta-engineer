import UnifiedGossipGate

/-! Phase 82: Recovery gate — roster rotation after
quarantine stalls checkpoint acceptance.

Phases 79-81 deliberately leave one liveness bound open:
once named culprits leave fewer active witnesses than the
threshold, no quarantined certificate exists, so no proved
extension can land. Lowering the threshold by fiat would
let whoever controls the deployment weaken the quorum rule,
and re-admitting culprits would erase accountability.
Phase 82 is the narrow recovery rule for that state.

A recovery proposal carries a replacement roster, a
replacement threshold, and approvers. It lands only when
all of the following hold (`recoveryOk_iff`):

* the approvers are exactly the currently active witnesses
  — every active witness approved, nobody else did, and
  the active set is nonempty. Unanimity is the point:
  recovery may be needed precisely when the active set is
  below the old threshold, so requiring an old quorum
  would make recovery impossible in the state it exists
  for; requiring *every* remaining active witness means
  any one of them can veto the replacement. A named
  culprit can never approve (`culprit_cannot_approve_recovery`),
  and a missing active approval makes the proposal inert
  (`stepRecovery_missing_active_inert`).
* the replacement roster is duplicate-free and contains
  no named culprit (`recovery_new_roster_no_culprit`), so
  rotation cannot launder a culprit back into the witness
  set.
* the replacement threshold is a strict majority of the
  replacement roster and no larger than it
  (`recovery_majority_threshold`,
  `recovery_threshold_le_roster`), so recovery cannot
  weaken the quorum rule to a minority threshold.

What is proved:

* An accepted recovery changes only roster and threshold:
  the accepted head, culprit list and alarm counter are
  preserved verbatim (`stepRecovery_of_ok`), and in fact
  every proposal, accepted or not, preserves those three
  fields (`stepRecovery_preserves`). Recovery cannot roll
  back the checkpoint, un-name a culprit, or silence
  alarms. An invalid proposal is a total no-op
  (`stepRecovery_of_not_ok`).
* Recovery really restores the missing object: after an
  accepted recovery a quarantined certificate exists for
  the new roster and threshold against the preserved
  culprit list (`recovery_restores_quarantined_cert`), and
  a genuine proved extension can land again under the new
  deployment (`recovery_then_honest_extension`).
* Streams of recovery proposals compose and still cannot
  touch head, culprits or alarms (`runRecovery_append`,
  `runRecovery_preserves`).

Honest scope: approver and roster ids are modelled ids.
That an approval really came from that witness, that new
roster ids are distinct real witnesses rather than Sybils
of one operator, and that approvals are bound to this
exact proposal remain signature/deployment TCB items, as
does collision resistance of a real digest. Unanimity
protects recovery only while at least one active witness
is honest and withholds approval from a bad replacement;
if every active witness is compromised, this rule cannot
tell. If the active set is empty, recovery is deliberately
impossible here — resurrecting a deployment with no active
witness left needs an external governance decision, and
this phase does not pretend otherwise. Certificate
existence after recovery is not liveness: the new witnesses
still have to actually sign.
-/

/-- A recovery proposal: replacement roster, replacement
    threshold, and the witnesses approving the rotation. -/
structure RecoveryProposal where
  newRoster : List Nat
  newThreshold : Nat
  approvers : List Nat
deriving DecidableEq, Repr

/-- The recovery rule as a boolean check: approvers are
    exactly the nonempty active set, the new roster is
    duplicate-free and culprit-free, and the new threshold
    is a feasible strict majority of the new roster. -/
def recoveryOk (st : UnifiedWitnessState)
    (p : RecoveryProposal) : Bool :=
  decide p.approvers.Nodup
    && p.approvers.all (fun w =>
        (activeSigners st.roster st.culprits).contains w)
    && (activeSigners st.roster st.culprits).all (fun w =>
        p.approvers.contains w)
    && decide (0 < (activeSigners st.roster
        st.culprits).length)
    && decide p.newRoster.Nodup
    && p.newRoster.all (fun w =>
        !(st.culprits.contains w))
    && decide (p.newRoster.length < 2 * p.newThreshold)
    && decide (p.newThreshold ≤ p.newRoster.length)

/-- Apply a recovery proposal: an accepted proposal swaps
    roster and threshold only; anything else is inert. -/
def stepRecovery (st : UnifiedWitnessState)
    (p : RecoveryProposal) : UnifiedWitnessState :=
  if recoveryOk st p = true then
    ⟨p.newRoster, p.newThreshold, st.head, st.culprits,
      st.alarms⟩
  else
    st

/-- Run a stream of recovery proposals. -/
def runRecovery (st : UnifiedWitnessState)
    (ps : List RecoveryProposal) : UnifiedWitnessState :=
  ps.foldl stepRecovery st

/-- The recovery rule unfolds exactly: unanimous approval
    by the nonempty active set, a duplicate-free
    culprit-free replacement roster, and a feasible strict
    majority threshold. -/
theorem recoveryOk_iff {st : UnifiedWitnessState}
    {p : RecoveryProposal} :
    recoveryOk st p = true
      ↔ p.approvers.Nodup
        ∧ (∀ w ∈ p.approvers,
            w ∈ activeSigners st.roster st.culprits)
        ∧ (∀ w ∈ activeSigners st.roster st.culprits,
            w ∈ p.approvers)
        ∧ 0 < (activeSigners st.roster st.culprits).length
        ∧ p.newRoster.Nodup
        ∧ (∀ w ∈ p.newRoster, w ∉ st.culprits)
        ∧ p.newRoster.length < 2 * p.newThreshold
        ∧ p.newThreshold ≤ p.newRoster.length := by
  simp only [recoveryOk, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_eq_mem]
  constructor
  · intro h
    refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2,
      h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, ?_, h.1.2,
      h.2⟩
    intro w hw hwc
    have hc := h.1.1.2 w hw
    simp [hwc] at hc
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩,
      h.2.2.2.2.1⟩, ?_⟩, h.2.2.2.2.2.2.1⟩,
      h.2.2.2.2.2.2.2⟩
    intro w hw
    simp [h.2.2.2.2.2.1 w hw]

/-- An accepted recovery swaps roster and threshold and
    preserves head, culprits and alarms verbatim. -/
theorem stepRecovery_of_ok {st : UnifiedWitnessState}
    {p : RecoveryProposal}
    (h : recoveryOk st p = true) :
    stepRecovery st p
      = ⟨p.newRoster, p.newThreshold, st.head, st.culprits,
          st.alarms⟩ := by
  simp [stepRecovery, h]

/-- An invalid recovery proposal is a total no-op. -/
theorem stepRecovery_of_not_ok {st : UnifiedWitnessState}
    {p : RecoveryProposal}
    (h : ¬ recoveryOk st p = true) :
    stepRecovery st p = st := by
  simp [stepRecovery, h]

/-- Every recovery proposal, accepted or not, preserves
    the accepted head, the culprit list and the alarm
    counter: rotation cannot rewrite history. -/
theorem stepRecovery_preserves (st : UnifiedWitnessState)
    (p : RecoveryProposal) :
    (stepRecovery st p).head = st.head
      ∧ (stepRecovery st p).culprits = st.culprits
      ∧ (stepRecovery st p).alarms = st.alarms := by
  by_cases h : recoveryOk st p = true
  · rw [stepRecovery_of_ok h]
    exact ⟨rfl, rfl, rfl⟩
  · rw [stepRecovery_of_not_ok h]
    exact ⟨rfl, rfl, rfl⟩

/-- Every approver of an accepted recovery is currently
    active: on the old roster and not named. -/
theorem recovery_approvers_active {st : UnifiedWitnessState}
    {p : RecoveryProposal}
    (h : recoveryOk st p = true) :
    ∀ w ∈ p.approvers,
      w ∈ activeSigners st.roster st.culprits :=
  (recoveryOk_iff.mp h).2.1

/-- Every currently active witness approved an accepted
    recovery: unanimity, not a quorum of the remainder. -/
theorem recovery_active_approves {st : UnifiedWitnessState}
    {p : RecoveryProposal}
    (h : recoveryOk st p = true) :
    ∀ w ∈ activeSigners st.roster st.culprits,
      w ∈ p.approvers :=
  (recoveryOk_iff.mp h).2.2.1

/-- A named culprit can never approve a recovery, so
    culprits cannot vote themselves back in. -/
theorem culprit_cannot_approve_recovery
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    {w : Nat}
    (hwc : w ∈ st.culprits) (hwa : w ∈ p.approvers) :
    ¬ recoveryOk st p = true := by
  intro h
  exact (mem_activeSigners.mp
    (recovery_approvers_active h w hwa)).2 hwc

/-- A proposal carrying a culprit approval is inert. -/
theorem stepRecovery_culprit_approver_inert
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    {w : Nat}
    (hwc : w ∈ st.culprits) (hwa : w ∈ p.approvers) :
    stepRecovery st p = st :=
  stepRecovery_of_not_ok
    (culprit_cannot_approve_recovery hwc hwa)

/-- One missing active approval vetoes the recovery: the
    proposal is inert. -/
theorem stepRecovery_missing_active_inert
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    {w : Nat}
    (hw : w ∈ activeSigners st.roster st.culprits)
    (hwa : w ∉ p.approvers) :
    stepRecovery st p = st :=
  stepRecovery_of_not_ok (fun h =>
    hwa (recovery_active_approves h w hw))

/-- With no active witness left, recovery is impossible:
    there is nobody whose unanimous approval could
    authorise a replacement. -/
theorem recovery_impossible_of_no_active
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    (h : activeSigners st.roster st.culprits = []) :
    ¬ recoveryOk st p = true := by
  intro hok
  have hne := (recoveryOk_iff.mp hok).2.2.2.1
  rw [h] at hne
  simp at hne

/-- The replacement roster of an accepted recovery
    contains no named culprit. -/
theorem recovery_new_roster_no_culprit
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    (h : recoveryOk st p = true) :
    ∀ w ∈ p.newRoster, w ∉ st.culprits :=
  (recoveryOk_iff.mp h).2.2.2.2.2.1

/-- A proposal that re-admits a culprit to the roster is
    inert. -/
theorem stepRecovery_culprit_roster_inert
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    {w : Nat}
    (hwc : w ∈ st.culprits) (hwr : w ∈ p.newRoster) :
    stepRecovery st p = st :=
  stepRecovery_of_not_ok (fun h =>
    recovery_new_roster_no_culprit h w hwr hwc)

/-- The replacement threshold is a strict majority of the
    replacement roster: recovery cannot weaken the quorum
    rule to a minority. -/
theorem recovery_majority_threshold
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    (h : recoveryOk st p = true) :
    p.newRoster.length < 2 * p.newThreshold :=
  (recoveryOk_iff.mp h).2.2.2.2.2.2.1

/-- A minority-threshold proposal is inert. -/
theorem stepRecovery_minority_threshold_inert
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    (h : 2 * p.newThreshold ≤ p.newRoster.length) :
    stepRecovery st p = st :=
  stepRecovery_of_not_ok (fun hok =>
    Nat.not_lt.mpr h (recovery_majority_threshold hok))

/-- The replacement threshold fits inside the replacement
    roster. -/
theorem recovery_threshold_le_roster
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    (h : recoveryOk st p = true) :
    p.newThreshold ≤ p.newRoster.length :=
  (recoveryOk_iff.mp h).2.2.2.2.2.2.2

/-- Recovery restores the object quarantine had made
    impossible: a quarantined certificate exists for the
    new roster and threshold against the preserved culprit
    list. -/
theorem recovery_restores_quarantined_cert
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    (h : recoveryOk st p = true) :
    ∃ signers, quarantinedCertOk p.newRoster p.newThreshold
      st.culprits signers = true := by
  obtain ⟨-, -, -, -, hroster, hclean, -, hle⟩ :=
    recoveryOk_iff.mp h
  refine ⟨p.newRoster.take p.newThreshold, ?_⟩
  apply quarantinedCertOk_iff.mpr
  constructor
  · simp only [certOk, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.length_take]
      omega
    · exact (List.take_sublist _ _).nodup hroster
    · intro w hw
      exact List.contains_iff_mem.mpr
        (List.mem_of_mem_take hw)
  · intro w hw
    exact hclean w (List.mem_of_mem_take hw)

/-- End to end: after an accepted recovery, a genuine
    proved extension can land again — there is a
    quarantined certificate under the new deployment that
    the Phase 80 gate accepts, with head advancing and
    culprits and alarms preserved. -/
theorem recovery_then_honest_extension
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    {claimed : TreeHead} {extra : List Nat}
    (h : recoveryOk st p = true)
    (hsize : st.head.size < claimed.size)
    (hlen : extra.length = claimed.size - st.head.size)
    (hverify : verifyConsistency st.head.root claimed.root
      extra = true) :
    ∃ signers,
      stepUnified (stepRecovery st p)
          (.observe claimed extra signers)
        = ⟨p.newRoster, p.newThreshold, claimed,
            st.culprits, st.alarms⟩ := by
  obtain ⟨signers, hcert⟩ :=
    recovery_restores_quarantined_cert h
  refine ⟨signers, ?_⟩
  rw [stepRecovery_of_ok h]
  exact stepUnified_observe_extends hsize hlen hverify hcert

/-- Recovery streams compose. -/
theorem runRecovery_append (st : UnifiedWitnessState)
    (ps qs : List RecoveryProposal) :
    runRecovery st (ps ++ qs)
      = runRecovery (runRecovery st ps) qs := by
  simp [runRecovery, List.foldl_append]

/-- No stream of recovery proposals can move the accepted
    head, un-name a culprit, or change the alarm counter. -/
theorem runRecovery_preserves (st : UnifiedWitnessState)
    (ps : List RecoveryProposal) :
    (runRecovery st ps).head = st.head
      ∧ (runRecovery st ps).culprits = st.culprits
      ∧ (runRecovery st ps).alarms = st.alarms := by
  induction ps generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p ps ih =>
      have hstep := stepRecovery_preserves st p
      have hrest := ih (st := stepRecovery st p)
      simp only [runRecovery, List.foldl_cons] at hrest ⊢
      exact ⟨by rw [hrest.1, hstep.1],
        by rw [hrest.2.1, hstep.2.1],
        by rw [hrest.2.2, hstep.2.2]⟩

/-- Concrete instance: roster `[1, 2, 3, 4]`, threshold 3,
    culprits `[1, 2]` — the active set `[3, 4]` is below
    threshold, so no quarantined certificate can form and
    checkpoint acceptance is stalled. Unanimous active
    approval `[4, 3]` rotates to roster `[3, 4, 5, 6]` at
    majority threshold 3, preserving head, culprits and
    alarms. A missing approval, a culprit approver, a
    culprit back on the roster, and a minority threshold
    are each inert — all checked by `decide`. -/
example :
    stepRecovery
        ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        ⟨[3, 4, 5, 6], 3, [4, 3]⟩
      = ⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 2⟩
    ∧ stepRecovery
        ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        ⟨[3, 4, 5, 6], 3, [3]⟩
      = ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
    ∧ stepRecovery
        ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        ⟨[3, 4, 5, 6], 3, [1, 3, 4]⟩
      = ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
    ∧ stepRecovery
        ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        ⟨[1, 3, 4, 5], 3, [3, 4]⟩
      = ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
    ∧ stepRecovery
        ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        ⟨[3, 4, 5, 6], 2, [3, 4]⟩
      = ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩ := by
  decide
