import RecoveryGate

/-! Phase 83: Unified recovery gate — one event stream for
checkpoint acceptance, evidence, quarantine, and roster
recovery.

Phase 80 put acceptance, evidence and quarantine in one
state machine so a deployment could not run the cosign
gate with a stale culprit list. Phase 82 then added roster
recovery as a separate step over the same state — which
reopens exactly that wiring gap in the other direction: a
deployment could apply recovery to a copy of the state, or
keep accepting checkpoints under the pre-recovery roster
while recovery ran elsewhere, and nothing in the type of
either step would notice.

Phase 83 removes the seam. One event type has three
constructors — `witness` (any Phase 80 event: observe a
checkpoint or submit evidence) and `recover` (a Phase 82
recovery proposal) — and one step function dispatches to
exactly the earlier steps, proved by
`stepFullWitness_witness` and `stepFullWitness_recover`. This is not a
lookalike reimplementation: a stream with no recovery is
bit-for-bit the Phase 80 run (`runFullWitness_witness_map`), and
a stream of only recoveries is bit-for-bit the Phase 82
run (`runFullWitness_recover_map`).

What the mixed stream guarantees, for any interleaving:

* The accepted head never rolls back
  (`runFullWitness_size_mono`), culprits are never un-named
  (`runFullWitness_culprits_mono`), and alarms grow by at most
  one per event (`runFullWitness_alarms_le`) — recovery in the
  middle of the stream changes none of that.
* Roster and threshold change *only* through an accepted
  recovery: witness events never touch them
  (`stepFullWitness_witness_roster_threshold`), a rejected
  recovery is inert (`stepFullWitness_recover_of_not_ok`), and an
  accepted one installs exactly the proposed roster and
  threshold (`stepFullWitness_recover_of_ok`). There is no fourth
  path that swaps the witness set.
* A strict-majority threshold stays strict-majority
  forever: if the starting deployment has
  `roster.length < 2 * threshold ≤ 2 * roster.length`,
  every reachable state does too
  (`runFullWitness_majority_preserved`), because witness events
  preserve both fields and recovery only installs a
  feasible strict majority (Phase 82). No interleaving of
  evidence and recovery can weaken the quorum rule to a
  minority.
* The stalled deployment of Phase 82 recovers *inside*
  the stream: an accepted recovery event followed by a
  genuine proved extension lands in one run, head
  advancing, culprits and alarms preserved
  (`runFullWitness_recovery_then_extension`). Conversely a
  culprit approving recovery, or a culprit cosigning the
  extension after recovery, stays inert in-stream
  (`stepFullWitness_culprit_recover_inert`,
  `runFullWitness_recovery_culprit_observe_inert`).

Honest scope: this is the dispatch and interleaving rule
for events that reach this gate. Signature binding of
signers and approvers, gossip delivery, Sybil resistance
of new roster ids, and collision resistance of a real
digest remain TCB/deployment items, exactly as in Phases
80 and 82. Unanimity still protects recovery only while
at least one active witness withholds approval from a bad
replacement, and an empty active set still cannot recover
here. Certificate existence after recovery is not
liveness — the new witnesses still have to sign.
-/

/-- One input to the full gate: a Phase 80 witness event
    (observe / submit evidence) or a Phase 82 recovery
    proposal. -/
inductive FullWitnessEvent where
  | witness (ev : UnifiedWitnessEvent)
  | recover (p : RecoveryProposal)
deriving DecidableEq, Repr

/-- The full rule, one event: dispatch to exactly the
    Phase 80 step or exactly the Phase 82 step. -/
def stepFullWitness (st : UnifiedWitnessState) :
    FullWitnessEvent -> UnifiedWitnessState
  | .witness ev => stepUnified st ev
  | .recover p => stepRecovery st p

/-- Run a mixed stream of witness and recovery events. -/
def runFullWitness (st : UnifiedWitnessState)
    (evs : List FullWitnessEvent) : UnifiedWitnessState :=
  evs.foldl stepFullWitness st

/-- A witness event is exactly the Phase 80 step. -/
theorem stepFullWitness_witness (st : UnifiedWitnessState)
    (ev : UnifiedWitnessEvent) :
    stepFullWitness st (.witness ev) = stepUnified st ev :=
  rfl

/-- A recovery event is exactly the Phase 82 step. -/
theorem stepFullWitness_recover (st : UnifiedWitnessState)
    (p : RecoveryProposal) :
    stepFullWitness st (.recover p) = stepRecovery st p :=
  rfl

/-- A stream with no recovery is bit-for-bit the Phase 80
    run: adding the recovery constructor changed nothing
    for existing deployments. -/
theorem runFullWitness_witness_map (st : UnifiedWitnessState)
    (evs : List UnifiedWitnessEvent) :
    runFullWitness st (evs.map FullWitnessEvent.witness)
      = runUnified st evs := by
  induction evs generalizing st with
  | nil => rfl
  | cons ev rest ih =>
      simp only [List.map_cons, runFullWitness, runUnified,
        List.foldl_cons, stepFullWitness_witness]
      simpa only [runFullWitness, runUnified] using ih (st := stepUnified st ev)

/-- A stream of only recoveries is bit-for-bit the
    Phase 82 run. -/
theorem runFullWitness_recover_map (st : UnifiedWitnessState)
    (ps : List RecoveryProposal) :
    runFullWitness st (ps.map FullWitnessEvent.recover)
      = runRecovery st ps := by
  induction ps generalizing st with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.map_cons, runFullWitness, runRecovery,
        List.foldl_cons, stepFullWitness_recover]
      simpa only [runFullWitness, runRecovery] using ih (st := stepRecovery st p)

/-- Mixed streams compose. -/
theorem runFullWitness_append (st : UnifiedWitnessState)
    (evs₁ evs₂ : List FullWitnessEvent) :
    runFullWitness st (evs₁ ++ evs₂)
      = runFullWitness (runFullWitness st evs₁) evs₂ := by
  simp [runFullWitness, List.foldl_append]

/-- One full step never rolls the accepted head back. -/
theorem stepFullWitness_size_mono (st : UnifiedWitnessState)
    (ev : FullWitnessEvent) :
    st.head.size ≤ (stepFullWitness st ev).head.size := by
  cases ev with
  | witness ev => exact stepUnified_size_mono st ev
  | recover p =>
      simp [stepFullWitness_recover, (stepRecovery_preserves st p).1]

/-- Over any mixed stream the accepted size never
    decreases, wherever recoveries fall in it. -/
theorem runFullWitness_size_mono (st : UnifiedWitnessState)
    (evs : List FullWitnessEvent) :
    st.head.size ≤ (runFullWitness st evs).head.size := by
  induction evs generalizing st with
  | nil => simp [runFullWitness]
  | cons ev rest ih =>
      have h1 := stepFullWitness_size_mono st ev
      have h2 := ih (st := stepFullWitness st ev)
      simp only [runFullWitness, List.foldl_cons] at h2 ⊢
      omega

/-- One full step never un-names a culprit. -/
theorem stepFullWitness_culprits_mono (st : UnifiedWitnessState)
    (ev : FullWitnessEvent) :
    ∀ w ∈ st.culprits, w ∈ (stepFullWitness st ev).culprits := by
  cases ev with
  | witness ev => exact stepUnified_culprits_mono st ev
  | recover p =>
      rw [stepFullWitness_recover, (stepRecovery_preserves st p).2.1]
      exact fun _ hw => hw

/-- Over any mixed stream culprits are never removed:
    recovery cannot launder accountability away. -/
theorem runFullWitness_culprits_mono (st : UnifiedWitnessState)
    (evs : List FullWitnessEvent) :
    ∀ w ∈ st.culprits, w ∈ (runFullWitness st evs).culprits := by
  induction evs generalizing st with
  | nil => simp [runFullWitness]
  | cons ev rest ih =>
      have h1 := stepFullWitness_culprits_mono st ev
      have h2 := ih (st := stepFullWitness st ev)
      simp only [runFullWitness, List.foldl_cons] at h2 ⊢
      exact fun w hw => h2 w (h1 w hw)

/-- One full step raises alarms by at most one, and never
    lowers them. -/
theorem stepFullWitness_alarms_bounds (st : UnifiedWitnessState)
    (ev : FullWitnessEvent) :
    st.alarms ≤ (stepFullWitness st ev).alarms
      ∧ (stepFullWitness st ev).alarms ≤ st.alarms + 1 := by
  cases ev with
  | witness ev => exact stepUnified_alarms_bounds st ev
  | recover p =>
      rw [stepFullWitness_recover, (stepRecovery_preserves st p).2.2]
      omega

/-- Over any mixed stream alarms grow by at most one per
    event: recovery cannot silence or inflate them. -/
theorem runFullWitness_alarms_le (st : UnifiedWitnessState)
    (evs : List FullWitnessEvent) :
    (runFullWitness st evs).alarms ≤ st.alarms + evs.length := by
  induction evs generalizing st with
  | nil => simp [runFullWitness]
  | cons ev rest ih =>
      have h1 := (stepFullWitness_alarms_bounds st ev).2
      have h2 := ih (st := stepFullWitness st ev)
      simp only [runFullWitness, List.foldl_cons, List.length_cons]
        at h2 ⊢
      omega

/-- Witness events never touch roster or threshold: the
    only way either field changes is an accepted
    recovery. -/
theorem stepFullWitness_witness_roster_threshold
    (st : UnifiedWitnessState) (ev : UnifiedWitnessEvent) :
    (stepFullWitness st (.witness ev)).roster = st.roster
      ∧ (stepFullWitness st (.witness ev)).threshold
        = st.threshold :=
  stepUnified_roster_threshold st ev

/-- An accepted recovery event installs exactly the
    proposed roster and threshold, preserving head,
    culprits and alarms. -/
theorem stepFullWitness_recover_of_ok {st : UnifiedWitnessState}
    {p : RecoveryProposal}
    (h : recoveryOk st p = true) :
    stepFullWitness st (.recover p)
      = ⟨p.newRoster, p.newThreshold, st.head, st.culprits,
          st.alarms⟩ :=
  stepRecovery_of_ok h

/-- A rejected recovery event is a total no-op in-stream. -/
theorem stepFullWitness_recover_of_not_ok
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    (h : ¬ recoveryOk st p = true) :
    stepFullWitness st (.recover p) = st :=
  stepRecovery_of_not_ok h

/-- A recovery event approved by a named culprit is inert
    in-stream, whatever else it proposes. -/
theorem stepFullWitness_culprit_recover_inert
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    {w : Nat}
    (hwc : w ∈ st.culprits) (hwa : w ∈ p.approvers) :
    stepFullWitness st (.recover p) = st :=
  stepRecovery_culprit_approver_inert hwc hwa

/-- One full step preserves a feasible strict-majority
    threshold: witness events keep both fields, recovery
    only installs a feasible strict majority. -/
theorem stepFullWitness_majority_preserved
    {st : UnifiedWitnessState} (ev : FullWitnessEvent)
    (hmaj : st.roster.length < 2 * st.threshold)
    (hle : st.threshold ≤ st.roster.length) :
    (stepFullWitness st ev).roster.length
        < 2 * (stepFullWitness st ev).threshold
      ∧ (stepFullWitness st ev).threshold
        ≤ (stepFullWitness st ev).roster.length := by
  cases ev with
  | witness ev =>
      obtain ⟨hr, ht⟩ :=
        stepFullWitness_witness_roster_threshold st ev
      rw [hr, ht]
      exact ⟨hmaj, hle⟩
  | recover p =>
      by_cases h : recoveryOk st p = true
      · rw [stepFullWitness_recover_of_ok h]
        exact ⟨recovery_majority_threshold h,
          recovery_threshold_le_roster h⟩
      · rw [stepFullWitness_recover_of_not_ok h]
        exact ⟨hmaj, hle⟩

/-- No interleaving of evidence, observations and
    recoveries can weaken a strict-majority quorum rule
    to a minority threshold. -/
theorem runFullWitness_majority_preserved
    {st : UnifiedWitnessState}
    (evs : List FullWitnessEvent)
    (hmaj : st.roster.length < 2 * st.threshold)
    (hle : st.threshold ≤ st.roster.length) :
    (runFullWitness st evs).roster.length
        < 2 * (runFullWitness st evs).threshold
      ∧ (runFullWitness st evs).threshold
        ≤ (runFullWitness st evs).roster.length := by
  induction evs generalizing st with
  | nil => exact ⟨hmaj, hle⟩
  | cons ev rest ih =>
      obtain ⟨hmaj', hle'⟩ :=
        stepFullWitness_majority_preserved ev hmaj hle
      have h := ih (st := stepFullWitness st ev) hmaj' hle'
      simpa only [runFullWitness, List.foldl_cons] using h

/-- End to end inside one stream: an accepted recovery
    event followed by a genuine proved extension lands —
    there is a certificate under the new deployment that
    the very next witness event accepts, with culprits
    and alarms preserved across both events. -/
theorem runFullWitness_recovery_then_extension
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    {claimed : TreeHead} {extra : List Nat}
    (h : recoveryOk st p = true)
    (hsize : st.head.size < claimed.size)
    (hlen : extra.length = claimed.size - st.head.size)
    (hverify : verifyConsistency st.head.root claimed.root
      extra = true) :
    ∃ signers,
      runFullWitness st [.recover p,
          .witness (.observe claimed extra signers)]
        = ⟨p.newRoster, p.newThreshold, claimed,
            st.culprits, st.alarms⟩ := by
  obtain ⟨signers, hcert⟩ :=
    recovery_restores_quarantined_cert h
  refine ⟨signers, ?_⟩
  simp only [runFullWitness, List.foldl_cons, List.foldl_nil,
    stepFullWitness_recover, stepFullWitness_witness]
  rw [stepRecovery_of_ok h]
  exact stepUnified_observe_extends hsize hlen hverify hcert

/-- Recovery does not rehabilitate a culprit cosigner:
    after an accepted recovery, an extension cosigned by
    a named culprit (away from a fork) is still inert,
    and the recovered deployment is left exactly as
    recovery installed it. -/
theorem runFullWitness_recovery_culprit_observe_inert
    {st : UnifiedWitnessState} {p : RecoveryProposal}
    {claimed : TreeHead} {extra signers : List Nat}
    {w : Nat}
    (h : recoveryOk st p = true)
    (hwc : w ∈ st.culprits) (hws : w ∈ signers)
    (hfork : ¬ (claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root)) :
    runFullWitness st [.recover p,
        .witness (.observe claimed extra signers)]
      = ⟨p.newRoster, p.newThreshold, st.head, st.culprits,
          st.alarms⟩ := by
  simp only [runFullWitness, List.foldl_cons, List.foldl_nil,
    stepFullWitness_recover, stepFullWitness_witness]
  rw [stepRecovery_of_ok h]
  exact stepUnified_culprit_observe_inert hwc hws hfork

/-- Concrete instance: roster `[1, 2, 3, 4]`, threshold 3,
    culprits `[1, 2]`, head `[20, 10]` — acceptance is
    stalled below threshold. In one mixed stream, unanimous
    active approval `[3, 4]` recovers to `[3, 4, 5, 6]` at
    threshold 3 and the proved extension to `[30, 20, 10]`
    then lands cosigned by `[3, 4, 5]`, culprits and alarms
    preserved. The same extension attempted *before*
    recovery is inert (active `[3, 4]` cannot meet
    threshold 3), and a recovery approved by culprit 1
    inside the stream changes nothing — checked by
    `decide`. -/
example :
    runFullWitness ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        [.recover ⟨[3, 4, 5, 6], 3, [3, 4]⟩,
         .witness (.observe (treeHeadOf [30, 20, 10]) [30]
            [3, 4, 5])]
      = ⟨[3, 4, 5, 6], 3, treeHeadOf [30, 20, 10], [1, 2], 2⟩
    ∧ runFullWitness ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        [.witness (.observe (treeHeadOf [30, 20, 10]) [30]
            [3, 4])]
      = ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
    ∧ runFullWitness ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        [.recover ⟨[3, 4, 5, 6], 3, [1, 3, 4]⟩]
      = ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩ := by
  decide
