import QuarantineGate

/-! Phase 80: Unified witness gate — one state machine
that accepts checkpoints, judges evidence, and enforces
quarantine.

Phases 74, 77 and 79 are three separate rules over three
separate states: the cosign gate moves an accepted head
only on a proved extension with a quorum certificate, the
accountability gate names double-signers from verified
conflicting certificates, and the quarantine predicate
refuses certificates containing a named culprit. Left
separate, a deployment could run the cosign gate with a
stale or empty culprit list and the Phase 79 refusal would
never fire. Phase 80 removes that wiring gap: one state
carries the roster, threshold, accepted head, culprit list
and alarm counter, and one event stream mixes both kinds
of input.

* `observe claimed extra signers` is the Phase 74 rule with
  the certificate strengthened to Phase 79: a same-size
  fork alarms and is never adopted
  (`stepUnified_observe_equivocation`); a larger checkpoint
  is accepted only with a verifying consistency proof of
  exactly the size difference *and* a quarantined
  certificate (`stepUnified_observe_extends`), so acceptance
  really implies no culprit cosigned
  (`stepUnified_accepted_no_culprit`); re-observing the head
  and rollbacks are inert, and any certificate containing a
  named culprit cannot move the gate at all
  (`stepUnified_culprit_observe_inert`).
* `submit a b` is the Phase 77 rule unchanged: verified
  conflicting certificates append their double-signers to
  the culprit list and alarm once
  (`stepUnified_submit_evidence`); anything else is a total
  no-op (`stepUnified_submit_not_evidence`). Evidence
  certificates are checked with the plain Phase 74 rule,
  not quarantine, because the evidence is precisely that
  those witnesses cosigned both sides — possibly before
  they were named.
* The end-to-end consequence is proved, not assumed: after
  evidence is accepted, an extension cosigned by one of
  its double-signers leaves the whole state unchanged
  (`evidence_then_culprit_cannot_move`), while honesty is
  still never refused — a genuine extension with its
  genuine proof and a quarantined certificate is accepted
  (`unified_accepts_honest`).
* The unified gate really is the earlier gates, not a
  lookalike: projecting an `observe` step with a
  quarantined certificate onto the cosign fields gives
  exactly the Phase 74 step
  (`stepUnified_observe_toCosign_of_quarantined`), and
  projecting a `submit` step onto the accountability
  fields gives exactly the Phase 77 step
  (`stepUnified_submit_toAccountability`).
* Streams: roster and threshold never change, accepted
  size never decreases, culprits are never removed, alarms
  grow by at most one per event, and streams compose.

Honest scope: this is the combined acceptance/evidence
rule for events that reach this gate. Signature binding of
signer ids to checkpoints, gossip delivery of checkpoints
and evidence to the gate, merging culprit lists across
peers (Phase 78, over the accountability projection), and
collision resistance of a real digest remain
TCB/deployment items. If quarantine leaves fewer active
witnesses than the threshold, no extension can be
accepted until witnesses are replaced or the threshold is
lowered — Phase 79 proved that bound; this phase does not
claim to solve it.
-/

/-- Unified gate state: fixed roster and threshold, the
    accepted checkpoint, the culprits named by accepted
    evidence so far, and the alarm counter. -/
structure UnifiedWitnessState where
  roster : List Nat
  threshold : Nat
  head : TreeHead
  culprits : List Nat
  alarms : Nat
deriving DecidableEq, Repr

/-- One input to the unified gate: an observed checkpoint
    with its claimed consistency proof and cosigners, or a
    submitted pair of signed checkpoints claimed to be
    conflicting evidence. -/
inductive UnifiedWitnessEvent where
  | observe (claimed : TreeHead) (extra : List Nat)
      (signers : List Nat)
  | submit (a b : SignedCheckpoint)
deriving DecidableEq, Repr

/-- The unified rule, one event. Observation requires a
    quarantined certificate (Phase 79); evidence is judged
    by the plain quorum rule (Phase 77), because the
    double-signing it proves may predate the naming. -/
def stepUnified (st : UnifiedWitnessState) :
    UnifiedWitnessEvent -> UnifiedWitnessState
  | .observe claimed extra signers =>
      if claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root then
        ⟨st.roster, st.threshold, st.head, st.culprits,
          st.alarms + 1⟩
      else if st.head.size < claimed.size
          ∧ extra.length = claimed.size - st.head.size
          ∧ verifyConsistency st.head.root claimed.root
              extra = true
          ∧ quarantinedCertOk st.roster st.threshold
              st.culprits signers = true then
        ⟨st.roster, st.threshold, claimed, st.culprits,
          st.alarms⟩
      else
        st
  | .submit a b =>
      if evidenceOk st.roster st.threshold a b = true then
        ⟨st.roster, st.threshold, st.head,
          st.culprits ++ doubleSigners a b, st.alarms + 1⟩
      else
        st

/-- Run a stream of observations and evidence submissions. -/
def runUnified (st : UnifiedWitnessState)
    (evs : List UnifiedWitnessEvent) : UnifiedWitnessState :=
  evs.foldl stepUnified st

/-- The cosign projection: what Phase 74 sees of this
    state. -/
def unifiedToCosign (st : UnifiedWitnessState) :
    CosignState :=
  ⟨st.roster, st.threshold, st.head, st.alarms⟩

/-- The accountability projection: what Phases 77–78 see
    of this state. -/
def unifiedToAccountability (st : UnifiedWitnessState) :
    AccountabilityState :=
  ⟨st.roster, st.threshold, st.culprits, st.alarms⟩

/-- Equivocation alarms exactly once and is never adopted,
    whatever certificate is attached. -/
theorem stepUnified_observe_equivocation
    {st : UnifiedWitnessState} {claimed : TreeHead}
    {extra signers : List Nat}
    (hsize : claimed.size = st.head.size)
    (hroot : claimed.root ≠ st.head.root) :
    stepUnified st (.observe claimed extra signers)
      = ⟨st.roster, st.threshold, st.head, st.culprits,
          st.alarms + 1⟩ := by
  simp [stepUnified, hsize, hroot]

/-- A proved extension with a quarantined certificate is
    accepted verbatim, culprits and alarms unchanged. -/
theorem stepUnified_observe_extends
    {st : UnifiedWitnessState} {claimed : TreeHead}
    {extra signers : List Nat}
    (hsize : st.head.size < claimed.size)
    (hlen : extra.length = claimed.size - st.head.size)
    (hverify : verifyConsistency st.head.root claimed.root
      extra = true)
    (hcert : quarantinedCertOk st.roster st.threshold
      st.culprits signers = true) :
    stepUnified st (.observe claimed extra signers)
      = ⟨st.roster, st.threshold, claimed, st.culprits,
          st.alarms⟩ := by
  have hnot : ¬ (claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root) := by
    rintro ⟨h, -⟩
    omega
  simp [stepUnified, hnot, hsize, hlen, hverify, hcert]

/-- Re-observing the accepted checkpoint is a no-op,
    whatever proof or certificate is attached. -/
theorem stepUnified_observe_same {st : UnifiedWitnessState}
    {extra signers : List Nat} :
    stepUnified st (.observe st.head extra signers) = st := by
  simp [stepUnified]

/-- A rollback to a smaller checkpoint is inert, whatever
    proof and certificate are attached. -/
theorem stepUnified_rollback_inert
    {st : UnifiedWitnessState} {claimed : TreeHead}
    {extra signers : List Nat}
    (hsize : claimed.size < st.head.size) :
    stepUnified st (.observe claimed extra signers) = st := by
  have hnot : ¬ (claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root) := by
    rintro ⟨h, -⟩
    omega
  have hnot2 : ¬ (st.head.size < claimed.size
      ∧ extra.length = claimed.size - st.head.size
      ∧ verifyConsistency st.head.root claimed.root
          extra = true
      ∧ quarantinedCertOk st.roster st.threshold
          st.culprits signers = true) := by
    rintro ⟨h, -⟩
    omega
  simp [stepUnified, hnot, hnot2]

/-- Without a quarantined certificate an observation can
    at most alarm on a fork; it can never move the head. -/
theorem stepUnified_observe_of_not_quarantined
    {st : UnifiedWitnessState} {claimed : TreeHead}
    {extra signers : List Nat}
    (hcert : ¬ quarantinedCertOk st.roster st.threshold
      st.culprits signers = true) :
    stepUnified st (.observe claimed extra signers) = st
      ∨ stepUnified st (.observe claimed extra signers)
        = ⟨st.roster, st.threshold, st.head, st.culprits,
            st.alarms + 1⟩ := by
  by_cases hfork : claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root
  · exact Or.inr
      (stepUnified_observe_equivocation hfork.1 hfork.2)
  · left
    have hnot2 : ¬ (st.head.size < claimed.size
        ∧ extra.length = claimed.size - st.head.size
        ∧ verifyConsistency st.head.root claimed.root
            extra = true
        ∧ quarantinedCertOk st.roster st.threshold
            st.culprits signers = true) :=
      fun h => hcert h.2.2.2
    simp [stepUnified, hfork, hnot2]

/-- A certificate containing a named culprit cannot move
    the gate: away from a fork (which only alarms), the
    observation is a total no-op, however good the proof
    and however many other witnesses cosigned. -/
theorem stepUnified_culprit_observe_inert
    {st : UnifiedWitnessState} {claimed : TreeHead}
    {extra signers : List Nat} {w : Nat}
    (hwc : w ∈ st.culprits) (hws : w ∈ signers)
    (hfork : ¬ (claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root)) :
    stepUnified st (.observe claimed extra signers) = st := by
  have hcert : ¬ quarantinedCertOk st.roster st.threshold
      st.culprits signers = true :=
    culprit_cannot_cosign hwc hws
  rcases stepUnified_observe_of_not_quarantined hcert with
    h | h
  · exact h
  · exfalso
    apply hfork
    -- The alarm branch is only reached on a fork; recover
    -- it by unfolding the step under the no-quarantine
    -- hypothesis.
    by_cases hf : claimed.size = st.head.size
        ∧ claimed.root ≠ st.head.root
    · exact hf
    · have hnot2 : ¬ (st.head.size < claimed.size
          ∧ extra.length = claimed.size - st.head.size
          ∧ verifyConsistency st.head.root claimed.root
              extra = true
          ∧ quarantinedCertOk st.roster st.threshold
              st.culprits signers = true) :=
        fun hh => hcert hh.2.2.2
      have hstep : stepUnified st
            (.observe claimed extra signers) = st := by
        simp [stepUnified, hf, hnot2]
      rw [hstep] at h
      have h2 := congrArg UnifiedWitnessState.alarms h
      simp at h2

/-- Verified evidence appends exactly its double-signers
    to the culprit list and alarms once; the accepted head
    does not move. -/
theorem stepUnified_submit_evidence
    {st : UnifiedWitnessState} {a b : SignedCheckpoint}
    (hev : evidenceOk st.roster st.threshold a b = true) :
    stepUnified st (.submit a b)
      = ⟨st.roster, st.threshold, st.head,
          st.culprits ++ doubleSigners a b,
          st.alarms + 1⟩ := by
  simp [stepUnified, hev]

/-- Evidence that does not verify is a total no-op: an
    accusation that does not check out names nobody and
    moves nothing. -/
theorem stepUnified_submit_not_evidence
    {st : UnifiedWitnessState} {a b : SignedCheckpoint}
    (hev : ¬ evidenceOk st.roster st.threshold a b = true) :
    stepUnified st (.submit a b) = st := by
  simp [stepUnified, hev]

/-- Acceptance really implies a quarantined certificate
    was presented: if a strictly larger checkpoint became
    the accepted head, its certificate was a valid quorum
    with no culprit among its signers. -/
theorem stepUnified_accepted_quarantined
    {st : UnifiedWitnessState} {claimed : TreeHead}
    {extra signers : List Nat}
    (hsize : st.head.size < claimed.size)
    (hacc : (stepUnified st
      (.observe claimed extra signers)).head = claimed) :
    quarantinedCertOk st.roster st.threshold st.culprits
      signers = true := by
  by_cases hcert : quarantinedCertOk st.roster st.threshold
      st.culprits signers = true
  · exact hcert
  · exfalso
    rcases stepUnified_observe_of_not_quarantined hcert with
      h | h
    · rw [h] at hacc
      have heq : st.head.size = claimed.size := by
        rw [hacc]
      omega
    · rw [h] at hacc
      simp only at hacc
      have heq : st.head.size = claimed.size := by
        rw [hacc]
      omega

/-- In particular, no signer of an accepted extension is
    a named culprit. -/
theorem stepUnified_accepted_no_culprit
    {st : UnifiedWitnessState} {claimed : TreeHead}
    {extra signers : List Nat}
    (hsize : st.head.size < claimed.size)
    (hacc : (stepUnified st
      (.observe claimed extra signers)).head = claimed) :
    ∀ w ∈ signers, w ∉ st.culprits :=
  quarantined_no_culprit
    (stepUnified_accepted_quarantined hsize hacc)

/-- Honesty is never refused: the checkpoint of a genuine
    extension, with the genuine proof and a quarantined
    certificate, is always accepted. -/
theorem unified_accepts_honest
    {roster culprits signers : List Nat}
    {k alarms : Nat} {ys extra : List Nat}
    (hne : extra ≠ [])
    (hcert : quarantinedCertOk roster k culprits signers
      = true) :
    stepUnified ⟨roster, k, treeHeadOf ys, culprits, alarms⟩
        (.observe (treeHeadOf (extra ++ ys)) extra signers)
      = ⟨roster, k, treeHeadOf (extra ++ ys), culprits,
          alarms⟩ := by
  apply stepUnified_observe_extends
  · simp [treeHeadOf]
    have : 0 < extra.length := by
      cases extra with
      | nil => exact absurd rfl hne
      | cons a t => simp
    omega
  · simp [treeHeadOf]
  · simp [treeHeadOf, consistency_complete]
  · exact hcert

/-- The end-to-end consequence: once evidence is accepted,
    an extension cosigned by one of its double-signers
    leaves the whole state unchanged. Naming and exclusion
    are the same machine, so there is no stale-list gap
    between them. -/
theorem evidence_then_culprit_cannot_move
    {st : UnifiedWitnessState} {a b : SignedCheckpoint}
    {claimed : TreeHead} {extra signers : List Nat}
    {w : Nat}
    (hev : evidenceOk st.roster st.threshold a b = true)
    (hw : w ∈ doubleSigners a b) (hws : w ∈ signers)
    (hsize : st.head.size < claimed.size) :
    stepUnified (stepUnified st (.submit a b))
        (.observe claimed extra signers)
      = stepUnified st (.submit a b) := by
  rw [stepUnified_submit_evidence hev]
  apply stepUnified_culprit_observe_inert
    (w := w)
  · exact List.mem_append_right _ hw
  · exact hws
  · rintro ⟨h, -⟩
    simp only at h
    omega

/-- Projection coherence, observation: with a quarantined
    certificate, the unified step projected onto the cosign
    fields is exactly the Phase 74 step. -/
theorem stepUnified_observe_toCosign_of_quarantined
    {st : UnifiedWitnessState} {claimed : TreeHead}
    {extra signers : List Nat}
    (hcert : quarantinedCertOk st.roster st.threshold
      st.culprits signers = true) :
    unifiedToCosign
        (stepUnified st (.observe claimed extra signers))
      = stepCosign (unifiedToCosign st)
          (.observe claimed extra signers) := by
  have hquorum : certOk st.roster st.threshold signers
      = true := quarantined_certOk hcert
  by_cases hfork : claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root
  · rw [stepUnified_observe_equivocation hfork.1 hfork.2,
      stepCosign_equivocation hfork.1 hfork.2]
    rfl
  · by_cases hacc : st.head.size < claimed.size
        ∧ extra.length = claimed.size - st.head.size
        ∧ verifyConsistency st.head.root claimed.root
            extra = true
    · rw [stepUnified_observe_extends hacc.1 hacc.2.1
          hacc.2.2 hcert,
        stepCosign_extends hacc.1 hacc.2.1 hacc.2.2 hquorum]
      rfl
    · have hunified : stepUnified st
            (.observe claimed extra signers) = st := by
        have hnot2 : ¬ (st.head.size < claimed.size
            ∧ extra.length = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
            ∧ quarantinedCertOk st.roster st.threshold
                st.culprits signers = true) :=
          fun h => hacc ⟨h.1, h.2.1, h.2.2.1⟩
        simp [stepUnified, hfork, hnot2]
      have hcosign : stepCosign (unifiedToCosign st)
            (.observe claimed extra signers)
          = unifiedToCosign st := by
        have hnot2 : ¬ (st.head.size < claimed.size
            ∧ extra.length = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
            ∧ certOk st.roster st.threshold signers
                = true) :=
          fun h => hacc ⟨h.1, h.2.1, h.2.2.1⟩
        simp [stepCosign, unifiedToCosign, hfork, hnot2]
      rw [hunified, hcosign]

/-- Projection coherence, evidence: the unified step
    projected onto the accountability fields is exactly
    the Phase 77 step, with no side condition. -/
theorem stepUnified_submit_toAccountability
    (st : UnifiedWitnessState) (a b : SignedCheckpoint) :
    unifiedToAccountability (stepUnified st (.submit a b))
      = stepAccountability (unifiedToAccountability st)
          (.submit a b) := by
  by_cases hev : evidenceOk st.roster st.threshold a b
      = true
  · rw [stepUnified_submit_evidence hev,
      stepAccountability_of_evidence hev]
    rfl
  · rw [stepUnified_submit_not_evidence hev,
      stepAccountability_of_not_evidence hev]

/-- The roster and threshold never change in one step:
    neither an observation nor evidence can rewrite the
    quorum rule. -/
theorem stepUnified_roster_threshold
    (st : UnifiedWitnessState) (ev : UnifiedWitnessEvent) :
    (stepUnified st ev).roster = st.roster
      ∧ (stepUnified st ev).threshold = st.threshold := by
  cases ev with
  | observe claimed extra signers =>
      by_cases hfork : claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
      · rw [stepUnified_observe_equivocation hfork.1 hfork.2]
        exact ⟨rfl, rfl⟩
      · by_cases hacc : st.head.size < claimed.size
            ∧ extra.length
              = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
            ∧ quarantinedCertOk st.roster st.threshold
                st.culprits signers = true
        · rw [stepUnified_observe_extends hacc.1 hacc.2.1
              hacc.2.2.1 hacc.2.2.2]
          exact ⟨rfl, rfl⟩
        · have h : stepUnified st
                (.observe claimed extra signers) = st := by
            simp [stepUnified, hfork, hacc]
          rw [h]
          exact ⟨rfl, rfl⟩
  | submit a b =>
      by_cases hev : evidenceOk st.roster st.threshold a b
          = true
      · rw [stepUnified_submit_evidence hev]
        exact ⟨rfl, rfl⟩
      · rw [stepUnified_submit_not_evidence hev]
        exact ⟨rfl, rfl⟩

/-- Whatever happens, the accepted size never decreases in
    one step; evidence never moves the head at all. -/
theorem stepUnified_size_mono (st : UnifiedWitnessState)
    (ev : UnifiedWitnessEvent) :
    st.head.size ≤ (stepUnified st ev).head.size := by
  cases ev with
  | observe claimed extra signers =>
      by_cases hfork : claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
      · rw [stepUnified_observe_equivocation hfork.1 hfork.2]
        exact Nat.le_refl _
      · by_cases hacc : st.head.size < claimed.size
            ∧ extra.length
              = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
            ∧ quarantinedCertOk st.roster st.threshold
                st.culprits signers = true
        · rw [stepUnified_observe_extends hacc.1 hacc.2.1
              hacc.2.2.1 hacc.2.2.2]
          exact Nat.le_of_lt hacc.1
        · have h : stepUnified st
                (.observe claimed extra signers) = st := by
            simp [stepUnified, hfork, hacc]
          rw [h]
          exact Nat.le_refl _
  | submit a b =>
      by_cases hev : evidenceOk st.roster st.threshold a b
          = true
      · rw [stepUnified_submit_evidence hev]
        exact Nat.le_refl _
      · rw [stepUnified_submit_not_evidence hev]
        exact Nat.le_refl _

/-- Alarms never decrease and grow by at most one per
    event. -/
theorem stepUnified_alarms_bounds (st : UnifiedWitnessState)
    (ev : UnifiedWitnessEvent) :
    st.alarms ≤ (stepUnified st ev).alarms
      ∧ (stepUnified st ev).alarms ≤ st.alarms + 1 := by
  cases ev with
  | observe claimed extra signers =>
      by_cases hfork : claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
      · rw [stepUnified_observe_equivocation hfork.1 hfork.2]
        simp
      · by_cases hacc : st.head.size < claimed.size
            ∧ extra.length
              = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
            ∧ quarantinedCertOk st.roster st.threshold
                st.culprits signers = true
        · rw [stepUnified_observe_extends hacc.1 hacc.2.1
              hacc.2.2.1 hacc.2.2.2]
          simp
        · have h : stepUnified st
                (.observe claimed extra signers) = st := by
            simp [stepUnified, hfork, hacc]
          rw [h]
          simp
  | submit a b =>
      by_cases hev : evidenceOk st.roster st.threshold a b
          = true
      · rw [stepUnified_submit_evidence hev]
        simp
      · rw [stepUnified_submit_not_evidence hev]
        simp

/-- Culprits are never removed in one step: observations
    keep the list, accepted evidence only appends. -/
theorem stepUnified_culprits_mono (st : UnifiedWitnessState)
    (ev : UnifiedWitnessEvent) :
    ∀ w ∈ st.culprits, w ∈ (stepUnified st ev).culprits := by
  cases ev with
  | observe claimed extra signers =>
      by_cases hfork : claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
      · rw [stepUnified_observe_equivocation hfork.1 hfork.2]
        exact fun w hw => hw
      · by_cases hacc : st.head.size < claimed.size
            ∧ extra.length
              = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
            ∧ quarantinedCertOk st.roster st.threshold
                st.culprits signers = true
        · rw [stepUnified_observe_extends hacc.1 hacc.2.1
              hacc.2.2.1 hacc.2.2.2]
          exact fun w hw => hw
        · have h : stepUnified st
                (.observe claimed extra signers) = st := by
            simp [stepUnified, hfork, hacc]
          rw [h]
          exact fun w hw => hw
  | submit a b =>
      by_cases hev : evidenceOk st.roster st.threshold a b
          = true
      · rw [stepUnified_submit_evidence hev]
        exact fun w hw => List.mem_append_left _ hw
      · rw [stepUnified_submit_not_evidence hev]
        exact fun w hw => hw

/-- Streams compose. -/
theorem runUnified_append (st : UnifiedWitnessState)
    (evs₁ evs₂ : List UnifiedWitnessEvent) :
    runUnified st (evs₁ ++ evs₂)
      = runUnified (runUnified st evs₁) evs₂ := by
  simp [runUnified, List.foldl_append]

/-- Over any stream the accepted size never decreases. -/
theorem runUnified_size_mono (st : UnifiedWitnessState)
    (evs : List UnifiedWitnessEvent) :
    st.head.size ≤ (runUnified st evs).head.size := by
  induction evs generalizing st with
  | nil => simp [runUnified]
  | cons ev rest ih =>
      have h1 := stepUnified_size_mono st ev
      have h2 := ih (st := stepUnified st ev)
      simp only [runUnified, List.foldl_cons] at h2 ⊢
      omega

/-- Over any stream alarms grow by at most one per event. -/
theorem runUnified_alarms_le (st : UnifiedWitnessState)
    (evs : List UnifiedWitnessEvent) :
    (runUnified st evs).alarms
      ≤ st.alarms + evs.length := by
  induction evs generalizing st with
  | nil => simp [runUnified]
  | cons ev rest ih =>
      have h1 := (stepUnified_alarms_bounds st ev).2
      have h2 := ih (st := stepUnified st ev)
      simp only [runUnified, List.foldl_cons,
        List.length_cons] at h2 ⊢
      omega

/-- Over any stream the roster and threshold are exactly
    as they started. -/
theorem runUnified_roster_threshold
    (st : UnifiedWitnessState)
    (evs : List UnifiedWitnessEvent) :
    (runUnified st evs).roster = st.roster
      ∧ (runUnified st evs).threshold = st.threshold := by
  induction evs generalizing st with
  | nil => simp [runUnified]
  | cons ev rest ih =>
      have h1 := stepUnified_roster_threshold st ev
      have h2 := ih (st := stepUnified st ev)
      simp only [runUnified, List.foldl_cons] at h2 ⊢
      exact ⟨by rw [h2.1, h1.1], by rw [h2.2, h1.2]⟩

/-- Over any stream, nobody named at the start is ever
    un-named: quarantine never loosens on its own. -/
theorem runUnified_culprits_mono (st : UnifiedWitnessState)
    (evs : List UnifiedWitnessEvent) :
    ∀ w ∈ st.culprits, w ∈ (runUnified st evs).culprits := by
  induction evs generalizing st with
  | nil => simp [runUnified]
  | cons ev rest ih =>
      have h1 := stepUnified_culprits_mono st ev
      have h2 := ih (st := stepUnified st ev)
      simp only [runUnified, List.foldl_cons] at h2 ⊢
      exact fun w hw => h2 w (h1 w hw)

/-- Concrete instance, end to end: roster `[1, 2, 3, 4]`,
    threshold 2, accepted history `[20, 10]`, nobody named
    yet. The fork evidence (`[20, 10]` cosigned by
    `[1, 2, 3]`, `[99, 10]` cosigned by `[1, 2, 4]`) names
    `[1, 2]`; after that the honest extension to
    `[30, 20, 10]` is accepted when cosigned by the active
    witnesses `[3, 4]` and is a total no-op when cosigned
    by culprit 1 with witness 3 — all checked by
    `decide`. -/
example :
    stepUnified ⟨[1, 2, 3, 4], 2, treeHeadOf [20, 10], [], 0⟩
        (.submit ⟨treeHeadOf [20, 10], [1, 2, 3]⟩
          ⟨treeHeadOf [99, 10], [1, 2, 4]⟩)
      = ⟨[1, 2, 3, 4], 2, treeHeadOf [20, 10], [1, 2], 1⟩
    ∧ stepUnified
        ⟨[1, 2, 3, 4], 2, treeHeadOf [20, 10], [1, 2], 1⟩
        (.observe (treeHeadOf [30, 20, 10]) [30] [3, 4])
      = ⟨[1, 2, 3, 4], 2, treeHeadOf [30, 20, 10], [1, 2],
          1⟩
    ∧ stepUnified
        ⟨[1, 2, 3, 4], 2, treeHeadOf [20, 10], [1, 2], 1⟩
        (.observe (treeHeadOf [30, 20, 10]) [30] [1, 3])
      = ⟨[1, 2, 3, 4], 2, treeHeadOf [20, 10], [1, 2],
          1⟩ := by
  decide
