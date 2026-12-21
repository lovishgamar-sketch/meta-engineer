import GossipRecoveryGate

/-! Phase 85: Roster-epoch gate — a lagging peer can
converge onto a recovered roster, and only onto the
*next* roster.

Phase 84 left one seam in its honest scope: merge keeps
the left roster authoritative, so two peers that recovered
to different rosters do not converge rosters, and a peer
that missed a recovery has no rule for adopting the new
roster at all — it keeps judging certificates under the
stalled one forever. The obvious fix, "adopt the peer's
roster when its epoch is higher", is unsafe as stated: an
epoch is just a number a peer claims, so any peer could
claim a huge epoch and install an arbitrary roster.

Phase 85 therefore does not trust the claimed epoch or
the claimed roster. A roster-carrying gossip event must
present the recovery proposal itself — replacement roster,
replacement threshold, approvers — and the proposal is
re-judged here, against the *merged* culprit list, by
exactly the Phase 82 rule (`recoveryOk` on the merged
base). Adoption additionally requires the target epoch to
be exactly the local epoch plus one: no rollback to a
stale epoch, no skipping ahead, and replaying an already
adopted recovery is inert because its target epoch is no
longer next. Culprits and alarms merge first (Phase 81
ordering), so a culprit named by either peer can neither
approve the rotation nor sit on the replacement roster,
and only then is the peer head offered as an observation
under whichever roster survived — the adopted one if the
proposal passed, the local one otherwise.

Local recovery goes through the same epoch discipline:
an accepted Phase 82 recovery increments the epoch by
exactly one, a rejected one changes nothing. One event
stream (`RosterEpochEvent`) mixes witness events, local
recoveries and roster-carrying gossip, so there is no
side channel that changes the roster without moving the
epoch: if a step leaves the epoch unchanged, it leaves
roster and threshold unchanged
(`stepRosterEpoch_no_silent_roster_change`), and the
epoch rises by at most one per event.

Honest scope: approver and roster ids are modelled ids,
as in Phase 82 — signature binding of approvals to this
exact proposal, Sybil resistance of new roster ids, gossip
delivery, and collision resistance of a real digest remain
TCB/deployment items. Two peers that both recover, to
*different* rosters, at the same next epoch still do not
converge here: neither target epoch is next for the other,
so both keep their roster (culprits, alarms and heads
still merge) — resolving that fork needs a further
agreement round under one of the rosters, which this
phase does not claim. Certificate existence is not
liveness.
-/

/-- A unified witness state plus the roster epoch: how
    many accepted recoveries this deployment has applied.
    The epoch only ever moves by one, and only together
    with an accepted recovery. -/
structure RosterEpochState where
  base : UnifiedWitnessState
  epoch : Nat
deriving DecidableEq, Repr

/-- Helper: an observation's head is the old head or the
    claimed head — observation invents no checkpoint. -/
theorem stepUnified_observe_head_cases
    (st : UnifiedWitnessState) (claimed : TreeHead)
    (extra signers : List Nat) :
    (stepUnified st (.observe claimed extra signers)).head
        = st.head
      ∨ (stepUnified st (.observe claimed extra signers)).head
        = claimed := by
  by_cases hfork : claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root
  · left
    rw [stepUnified_observe_equivocation hfork.1 hfork.2]
  · by_cases hacc : st.head.size < claimed.size
        ∧ extra.length = claimed.size - st.head.size
        ∧ verifyConsistency st.head.root claimed.root
            extra = true
        ∧ quarantinedCertOk st.roster st.threshold
            st.culprits signers = true
    · right
      rw [stepUnified_observe_extends hacc.1 hacc.2.1
        hacc.2.2.1 hacc.2.2.2]
    · left
      have h : stepUnified st (.observe claimed extra signers)
          = st := by
        simp [stepUnified, hfork, hacc]
      rw [h]

/-- When may gossip replace the local roster? Exactly
    when the target epoch is the next epoch *and* the
    presented recovery proposal passes the Phase 82 rule
    judged against the merged culprit list. Neither the
    peer's claimed epoch nor its claimed roster is taken
    on trust. -/
def rosterAdoptOk (x y : RosterEpochState)
    (targetEpoch : Nat) (p : RecoveryProposal) : Bool :=
  decide (targetEpoch = x.epoch + 1)
    && recoveryOk (mergedBase x.base y.base) p

/-- The adoption rule unfolds exactly. -/
theorem rosterAdoptOk_iff {x y : RosterEpochState}
    {targetEpoch : Nat} {p : RecoveryProposal} :
    rosterAdoptOk x y targetEpoch p = true
      ↔ targetEpoch = x.epoch + 1
        ∧ recoveryOk (mergedBase x.base y.base) p = true := by
  simp only [rosterAdoptOk, Bool.and_eq_true,
    decide_eq_true_eq]

/-- Merge a peer state that may carry a roster rotation:
    culprits and alarms merge first; if the presented
    proposal is adoptable, the Phase 82 recovery is applied
    to the merged base and the epoch becomes the target
    epoch; either way the peer head is then offered as an
    ordinary Phase 80 observation under the surviving
    roster. A non-adoptable proposal changes no roster:
    the base is exactly the Phase 81 merge. -/
def mergeRosterEpoch (x y : RosterEpochState)
    (targetEpoch : Nat) (p : RecoveryProposal)
    (extra signers : List Nat) : RosterEpochState :=
  if rosterAdoptOk x y targetEpoch p = true then
    ⟨stepUnified
        (stepRecovery (mergedBase x.base y.base) p)
        (.observe y.base.head extra signers), targetEpoch⟩
  else
    ⟨mergeUnified x.base y.base extra signers, x.epoch⟩

/-- An adoptable proposal is applied to the merged base
    before the peer head is judged. -/
theorem mergeRosterEpoch_of_adopted
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    (h : rosterAdoptOk x y targetEpoch p = true) :
    mergeRosterEpoch x y targetEpoch p extra signers
      = ⟨stepUnified
            (stepRecovery (mergedBase x.base y.base) p)
            (.observe y.base.head extra signers),
          targetEpoch⟩ := by
  simp [mergeRosterEpoch, h]

/-- A non-adoptable proposal is exactly the Phase 81
    merge at the local epoch: roster, threshold and epoch
    are untouched, culprits/alarms/head merge as before. -/
theorem mergeRosterEpoch_of_not_adopted
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    (h : ¬ rosterAdoptOk x y targetEpoch p = true) :
    mergeRosterEpoch x y targetEpoch p extra signers
      = ⟨mergeUnified x.base y.base extra signers,
          x.epoch⟩ := by
  simp [mergeRosterEpoch, h]

/-- Roster, threshold and epoch after a non-adopted merge
    are exactly the local ones. -/
theorem mergeRosterEpoch_roster_of_not_adopted
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    (h : ¬ rosterAdoptOk x y targetEpoch p = true) :
    (mergeRosterEpoch x y targetEpoch p extra signers).base.roster
        = x.base.roster
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.threshold = x.base.threshold
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).epoch = x.epoch := by
  rw [mergeRosterEpoch_of_not_adopted h]
  obtain ⟨hr, ht⟩ :=
    mergeUnified_roster_threshold x.base y.base extra signers
  exact ⟨hr, ht, rfl⟩

/-- No rollback: a target epoch at or below the local
    epoch never replaces the roster, however good the
    proposal. Replaying an adopted recovery is this case. -/
theorem mergeRosterEpoch_stale_roster_inert
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    (hstale : targetEpoch ≤ x.epoch) :
    (mergeRosterEpoch x y targetEpoch p extra signers).base.roster
        = x.base.roster
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.threshold = x.base.threshold
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).epoch = x.epoch :=
  mergeRosterEpoch_roster_of_not_adopted (fun h => by
    have hnext := (rosterAdoptOk_iff.mp h).1
    omega)

/-- No skipping: a target epoch beyond the next epoch
    never replaces the roster. A peer cannot jump the
    deployment past a recovery it never judged. -/
theorem mergeRosterEpoch_skip_roster_inert
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    (hskip : x.epoch + 1 < targetEpoch) :
    (mergeRosterEpoch x y targetEpoch p extra signers).base.roster
        = x.base.roster
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.threshold = x.base.threshold
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).epoch = x.epoch :=
  mergeRosterEpoch_roster_of_not_adopted (fun h => by
    have hnext := (rosterAdoptOk_iff.mp h).1
    omega)

/-- A culprit named by either peer cannot approve the
    rotation: peer knowledge is merged before the proposal
    is judged, so approval by a peer-named culprit is
    inert. -/
theorem mergeRosterEpoch_culprit_approver_inert
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    {w : Nat}
    (hw : w ∈ x.base.culprits ∨ w ∈ y.base.culprits)
    (hwa : w ∈ p.approvers) :
    (mergeRosterEpoch x y targetEpoch p extra signers).base.roster
        = x.base.roster
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.threshold = x.base.threshold
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).epoch = x.epoch := by
  apply mergeRosterEpoch_roster_of_not_adopted
  intro h
  have hrec := (rosterAdoptOk_iff.mp h).2
  have hactive := (recoveryOk_iff.mp hrec).2.1 w hwa
  have hnot := (mem_activeSigners.mp hactive).2
  exact hnot (mem_unionCulprits.mpr hw)

/-- A culprit named by either peer cannot be rotated back
    onto the roster through gossip. -/
theorem mergeRosterEpoch_culprit_roster_inert
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    {w : Nat}
    (hw : w ∈ x.base.culprits ∨ w ∈ y.base.culprits)
    (hwr : w ∈ p.newRoster) :
    (mergeRosterEpoch x y targetEpoch p extra signers).base.roster
        = x.base.roster
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.threshold = x.base.threshold
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).epoch = x.epoch := by
  apply mergeRosterEpoch_roster_of_not_adopted
  intro h
  have hrec := (rosterAdoptOk_iff.mp h).2
  have hfree :=
    (recoveryOk_iff.mp hrec).2.2.2.2.2.1 w hwr
  exact hfree (mem_unionCulprits.mpr hw)

/-- A minority replacement threshold is inert: gossip
    cannot weaken the quorum rule. -/
theorem mergeRosterEpoch_minority_roster_inert
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    (hmin : ¬ p.newRoster.length < 2 * p.newThreshold) :
    (mergeRosterEpoch x y targetEpoch p extra signers).base.roster
        = x.base.roster
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.threshold = x.base.threshold
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).epoch = x.epoch := by
  apply mergeRosterEpoch_roster_of_not_adopted
  intro h
  have hrec := (rosterAdoptOk_iff.mp h).2
  exact hmin (recoveryOk_iff.mp hrec).2.2.2.2.2.2.1

/-- An adopted proposal installs exactly its roster and
    threshold, at exactly the next epoch. -/
theorem mergeRosterEpoch_adopts_roster
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    (h : rosterAdoptOk x y targetEpoch p = true) :
    (mergeRosterEpoch x y targetEpoch p extra signers).base.roster
        = p.newRoster
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.threshold = p.newThreshold
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).epoch = targetEpoch
      ∧ targetEpoch = x.epoch + 1 := by
  obtain ⟨hnext, hrec⟩ := rosterAdoptOk_iff.mp h
  rw [mergeRosterEpoch_of_adopted h, stepRecovery_of_ok hrec]
  obtain ⟨hr, ht⟩ := stepUnified_roster_threshold
    ⟨p.newRoster, p.newThreshold,
      (mergedBase x.base y.base).head,
      (mergedBase x.base y.base).culprits,
      (mergedBase x.base y.base).alarms⟩
    (.observe y.base.head extra signers)
  exact ⟨hr, ht, rfl, hnext⟩

/-- Convergence: a lagging peer that is presented the
    very proposal the peer recovered under adopts the
    peer's roster, threshold and epoch exactly. -/
theorem mergeRosterEpoch_converges
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    (h : rosterAdoptOk x y targetEpoch p = true)
    (hroster : p.newRoster = y.base.roster)
    (hthreshold : p.newThreshold = y.base.threshold)
    (hepoch : targetEpoch = y.epoch) :
    (mergeRosterEpoch x y targetEpoch p extra signers).base.roster
        = y.base.roster
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.threshold = y.base.threshold
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).epoch = y.epoch := by
  obtain ⟨hr, ht, he, -⟩ := mergeRosterEpoch_adopts_roster h
  exact ⟨hr.trans hroster, ht.trans hthreshold,
    he.trans hepoch⟩

/-- Replaying an adopted recovery cannot move the roster
    or epoch again: after adoption its target epoch is
    stale. -/
theorem mergeRosterEpoch_replay_inert
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers extra' signers' :
      List Nat}
    (h : rosterAdoptOk x y targetEpoch p = true) :
    (mergeRosterEpoch
        (mergeRosterEpoch x y targetEpoch p extra signers)
        y targetEpoch p extra' signers').base.roster
        = p.newRoster
      ∧ (mergeRosterEpoch
            (mergeRosterEpoch x y targetEpoch p extra signers)
            y targetEpoch p extra' signers').epoch
          = targetEpoch := by
  obtain ⟨hr, -, he, -⟩ :=
    mergeRosterEpoch_adopts_roster (extra := extra)
      (signers := signers) h
  have hstale := mergeRosterEpoch_stale_roster_inert
    (x := mergeRosterEpoch x y targetEpoch p extra signers)
    (y := y) (targetEpoch := targetEpoch) (p := p)
    (extra := extra') (signers := signers') (by omega)
  exact ⟨hstale.1.trans hr, hstale.2.2.trans he⟩

/-- Culprits merge exactly as in Phase 81, whether or not
    the roster rotates: nobody lost, nobody fabricated. -/
theorem mergeRosterEpoch_culprits
    (x y : RosterEpochState) (targetEpoch : Nat)
    (p : RecoveryProposal) (extra signers : List Nat) :
    (mergeRosterEpoch x y targetEpoch p extra signers).base.culprits
      = unionCulprits x.base.culprits y.base.culprits := by
  by_cases h : rosterAdoptOk x y targetEpoch p = true
  · rw [mergeRosterEpoch_of_adopted h,
      stepUnified_observe_culprits,
      (stepRecovery_preserves _ _).2.1]
    rfl
  · rw [mergeRosterEpoch_of_not_adopted h,
      mergeUnified_culprits]

/-- Culprit membership after the merge is membership in
    one source. -/
theorem mem_mergeRosterEpoch_culprits
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    {w : Nat} :
    w ∈ (mergeRosterEpoch x y targetEpoch p
          extra signers).base.culprits
      ↔ w ∈ x.base.culprits ∨ w ∈ y.base.culprits := by
  rw [mergeRosterEpoch_culprits]
  exact mem_unionCulprits

/-- The merged head never rolls back below the local head,
    roster rotation included. -/
theorem mergeRosterEpoch_size_ge
    (x y : RosterEpochState) (targetEpoch : Nat)
    (p : RecoveryProposal) (extra signers : List Nat) :
    x.base.head.size
      ≤ (mergeRosterEpoch x y targetEpoch p
          extra signers).base.head.size := by
  by_cases h : rosterAdoptOk x y targetEpoch p = true
  · rw [mergeRosterEpoch_of_adopted h]
    have hmono := stepUnified_size_mono
      (stepRecovery (mergedBase x.base y.base) p)
      (.observe y.base.head extra signers)
    rw [(stepRecovery_preserves _ _).1] at hmono
    exact hmono
  · rw [mergeRosterEpoch_of_not_adopted h]
    exact mergeUnified_size_ge x.base y.base extra signers

/-- The merged head is one of the two source heads. -/
theorem mergeRosterEpoch_head_cases
    (x y : RosterEpochState) (targetEpoch : Nat)
    (p : RecoveryProposal) (extra signers : List Nat) :
    (mergeRosterEpoch x y targetEpoch p extra signers).base.head
        = x.base.head
      ∨ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.head = y.base.head := by
  by_cases h : rosterAdoptOk x y targetEpoch p = true
  · rw [mergeRosterEpoch_of_adopted h]
    rcases stepUnified_observe_head_cases
        (stepRecovery (mergedBase x.base y.base) p)
        y.base.head extra signers with hhead | hhead
    · left
      rw [hhead, (stepRecovery_preserves _ _).1]
      rfl
    · right
      exact hhead
  · rw [mergeRosterEpoch_of_not_adopted h]
    exact mergeUnified_head_cases x.base y.base extra signers

/-- Alarms never drop below either peer and exceed the
    larger counter by at most the one fork alarm. -/
theorem mergeRosterEpoch_alarms_bounds
    (x y : RosterEpochState) (targetEpoch : Nat)
    (p : RecoveryProposal) (extra signers : List Nat) :
    x.base.alarms
        ≤ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.alarms
      ∧ y.base.alarms
        ≤ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.alarms
      ∧ (mergeRosterEpoch x y targetEpoch p
            extra signers).base.alarms
        ≤ max x.base.alarms y.base.alarms + 1 := by
  by_cases h : rosterAdoptOk x y targetEpoch p = true
  · rw [mergeRosterEpoch_of_adopted h]
    have hb := stepUnified_alarms_bounds
      (stepRecovery (mergedBase x.base y.base) p)
      (.observe y.base.head extra signers)
    rw [(stepRecovery_preserves _ _).2.2] at hb
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) hb.1,
      Nat.le_trans (Nat.le_max_right _ _) hb.1, hb.2⟩
  · rw [mergeRosterEpoch_of_not_adopted h]
    exact mergeUnified_alarms_bounds x.base y.base
      extra signers

/-- Adoption and head acceptance compose: with an
    adoptable proposal, a larger peer head with a verifying
    proof and a certificate quarantined under the *new*
    roster against the merged culprits is adopted in the
    same gossip step, at the next epoch. -/
theorem mergeRosterEpoch_adopts_head
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    (h : rosterAdoptOk x y targetEpoch p = true)
    (hsize : x.base.head.size < y.base.head.size)
    (hlen : extra.length
      = y.base.head.size - x.base.head.size)
    (hverify : verifyConsistency x.base.head.root
      y.base.head.root extra = true)
    (hcert : quarantinedCertOk p.newRoster p.newThreshold
      (unionCulprits x.base.culprits y.base.culprits)
      signers = true) :
    mergeRosterEpoch x y targetEpoch p extra signers
      = ⟨⟨p.newRoster, p.newThreshold, y.base.head,
            unionCulprits x.base.culprits y.base.culprits,
            max x.base.alarms y.base.alarms⟩, targetEpoch⟩ := by
  obtain ⟨-, hrec⟩ := rosterAdoptOk_iff.mp h
  rw [mergeRosterEpoch_of_adopted h, stepRecovery_of_ok hrec]
  exact congrArg
    (fun b : UnifiedWitnessState =>
      (⟨b, targetEpoch⟩ : RosterEpochState))
    (stepUnified_observe_extends
      (st := ⟨p.newRoster, p.newThreshold,
        (mergedBase x.base y.base).head,
        (mergedBase x.base y.base).culprits,
        (mergedBase x.base y.base).alarms⟩)
      hsize hlen hverify hcert)

/-- A feasible strict-majority threshold stays feasible
    strict-majority across the merge. -/
theorem mergeRosterEpoch_majority_preserved
    {x y : RosterEpochState} {targetEpoch : Nat}
    {p : RecoveryProposal} {extra signers : List Nat}
    (hmaj : x.base.roster.length < 2 * x.base.threshold)
    (hle : x.base.threshold ≤ x.base.roster.length) :
    (mergeRosterEpoch x y targetEpoch p
        extra signers).base.roster.length
      < 2 * (mergeRosterEpoch x y targetEpoch p
          extra signers).base.threshold
    ∧ (mergeRosterEpoch x y targetEpoch p
          extra signers).base.threshold
      ≤ (mergeRosterEpoch x y targetEpoch p
          extra signers).base.roster.length := by
  by_cases h : rosterAdoptOk x y targetEpoch p = true
  · obtain ⟨hr, ht, -, -⟩ := mergeRosterEpoch_adopts_roster h
    rw [hr, ht]
    have hrec := (rosterAdoptOk_iff.mp h).2
    exact ⟨(recoveryOk_iff.mp hrec).2.2.2.2.2.2.1,
      (recoveryOk_iff.mp hrec).2.2.2.2.2.2.2⟩
  · obtain ⟨hr, ht, -⟩ :=
      mergeRosterEpoch_roster_of_not_adopted h
    rw [hr, ht]
    exact ⟨hmaj, hle⟩

/-- Local recovery under epoch discipline: an accepted
    Phase 82 recovery increments the epoch by exactly one;
    a rejected one is the identity. -/
def stepRosterRecovery (st : RosterEpochState)
    (p : RecoveryProposal) : RosterEpochState :=
  if recoveryOk st.base p = true then
    ⟨stepRecovery st.base p, st.epoch + 1⟩
  else
    st

/-- An accepted local recovery swaps roster/threshold and
    increments the epoch by exactly one. -/
theorem stepRosterRecovery_of_ok
    {st : RosterEpochState} {p : RecoveryProposal}
    (h : recoveryOk st.base p = true) :
    stepRosterRecovery st p
      = ⟨⟨p.newRoster, p.newThreshold, st.base.head,
            st.base.culprits, st.base.alarms⟩,
          st.epoch + 1⟩ := by
  simp [stepRosterRecovery, h, stepRecovery_of_ok h]

/-- A rejected local recovery is the identity, epoch
    included. -/
theorem stepRosterRecovery_of_not_ok
    {st : RosterEpochState} {p : RecoveryProposal}
    (h : ¬ recoveryOk st.base p = true) :
    stepRosterRecovery st p = st := by
  simp [stepRosterRecovery, h]

/-- One input to the roster-epoch gate: a Phase 80 witness
    event, a local recovery proposal, or roster-carrying
    gossip (peer state, target epoch, the recovery
    proposal to re-judge, consistency proof, cosigners). -/
inductive RosterEpochEvent where
  | witness (ev : UnifiedWitnessEvent)
  | recover (p : RecoveryProposal)
  | gossip (peer : RosterEpochState) (targetEpoch : Nat)
      (p : RecoveryProposal) (extra signers : List Nat)
deriving DecidableEq, Repr

/-- The roster-epoch rule, one event. -/
def stepRosterEpoch (st : RosterEpochState) :
    RosterEpochEvent -> RosterEpochState
  | .witness ev => ⟨stepUnified st.base ev, st.epoch⟩
  | .recover p => stepRosterRecovery st p
  | .gossip peer targetEpoch p extra signers =>
      mergeRosterEpoch st peer targetEpoch p extra signers

/-- Run a mixed stream of witness, recovery and
    roster-carrying gossip events. -/
def runRosterEpoch (st : RosterEpochState)
    (evs : List RosterEpochEvent) : RosterEpochState :=
  evs.foldl stepRosterEpoch st

/-- A witness event is exactly the Phase 80 step at the
    same epoch. -/
theorem stepRosterEpoch_witness (st : RosterEpochState)
    (ev : UnifiedWitnessEvent) :
    stepRosterEpoch st (.witness ev)
      = ⟨stepUnified st.base ev, st.epoch⟩ :=
  rfl

/-- A recover event is exactly the epoch-disciplined
    Phase 82 step. -/
theorem stepRosterEpoch_recover (st : RosterEpochState)
    (p : RecoveryProposal) :
    stepRosterEpoch st (.recover p)
      = stepRosterRecovery st p :=
  rfl

/-- A gossip event is exactly the roster-epoch merge. -/
theorem stepRosterEpoch_gossip (st peer : RosterEpochState)
    (targetEpoch : Nat) (p : RecoveryProposal)
    (extra signers : List Nat) :
    stepRosterEpoch st (.gossip peer targetEpoch p
        extra signers)
      = mergeRosterEpoch st peer targetEpoch p
          extra signers :=
  rfl

/-- A witness-only stream is bit-for-bit the Phase 80 run
    at the starting epoch. -/
theorem runRosterEpoch_witness_map (st : RosterEpochState)
    (evs : List UnifiedWitnessEvent) :
    runRosterEpoch st (evs.map RosterEpochEvent.witness)
      = ⟨runUnified st.base evs, st.epoch⟩ := by
  induction evs generalizing st with
  | nil => rfl
  | cons ev rest ih =>
      simp only [List.map_cons, runRosterEpoch, runUnified,
        List.foldl_cons, stepRosterEpoch_witness]
      simpa only [runRosterEpoch, runUnified] using
        ih (st := ⟨stepUnified st.base ev, st.epoch⟩)

/-- Mixed streams compose. -/
theorem runRosterEpoch_append (st : RosterEpochState)
    (evs₁ evs₂ : List RosterEpochEvent) :
    runRosterEpoch st (evs₁ ++ evs₂)
      = runRosterEpoch (runRosterEpoch st evs₁) evs₂ := by
  simp [runRosterEpoch, List.foldl_append]

/-- One step moves the epoch by zero or exactly one —
    never backwards, never skipping. -/
theorem stepRosterEpoch_epoch_cases (st : RosterEpochState)
    (ev : RosterEpochEvent) :
    (stepRosterEpoch st ev).epoch = st.epoch
      ∨ (stepRosterEpoch st ev).epoch = st.epoch + 1 := by
  cases ev with
  | witness ev => exact Or.inl rfl
  | recover p =>
      by_cases h : recoveryOk st.base p = true
      · right
        rw [stepRosterEpoch_recover, stepRosterRecovery_of_ok h]
      · left
        rw [stepRosterEpoch_recover,
          stepRosterRecovery_of_not_ok h]
  | gossip peer targetEpoch p extra signers =>
      by_cases h : rosterAdoptOk st peer targetEpoch p = true
      · right
        obtain ⟨-, -, he, hnext⟩ :=
          mergeRosterEpoch_adopts_roster h
        rw [stepRosterEpoch_gossip, he, hnext]
      · left
        obtain ⟨-, -, he⟩ :=
          mergeRosterEpoch_roster_of_not_adopted h
        rw [stepRosterEpoch_gossip, he]

/-- No silent roster change: a step that leaves the epoch
    unchanged leaves roster and threshold unchanged. Every
    roster change is paid for with exactly one epoch step,
    so peers can detect a missed rotation by epoch alone. -/
theorem stepRosterEpoch_no_silent_roster_change
    {st : RosterEpochState} {ev : RosterEpochEvent}
    (hepoch : (stepRosterEpoch st ev).epoch = st.epoch) :
    (stepRosterEpoch st ev).base.roster = st.base.roster
      ∧ (stepRosterEpoch st ev).base.threshold
        = st.base.threshold := by
  cases ev with
  | witness ev =>
      exact stepUnified_roster_threshold st.base ev
  | recover p =>
      by_cases h : recoveryOk st.base p = true
      · exfalso
        rw [stepRosterEpoch_recover,
          stepRosterRecovery_of_ok h] at hepoch
        simp at hepoch
      · rw [stepRosterEpoch_recover,
          stepRosterRecovery_of_not_ok h]
        exact ⟨rfl, rfl⟩
  | gossip peer targetEpoch p extra signers =>
      by_cases h : rosterAdoptOk st peer targetEpoch p = true
      · exfalso
        obtain ⟨-, -, he, hnext⟩ :=
          mergeRosterEpoch_adopts_roster h
        rw [stepRosterEpoch_gossip, he, hnext] at hepoch
        simp at hepoch
      · obtain ⟨hr, ht, -⟩ :=
          mergeRosterEpoch_roster_of_not_adopted h
        rw [stepRosterEpoch_gossip]
        exact ⟨hr, ht⟩

/-- One step never rolls the accepted head back. -/
theorem stepRosterEpoch_size_mono (st : RosterEpochState)
    (ev : RosterEpochEvent) :
    st.base.head.size
      ≤ (stepRosterEpoch st ev).base.head.size := by
  cases ev with
  | witness ev => exact stepUnified_size_mono st.base ev
  | recover p =>
      by_cases h : recoveryOk st.base p = true
      · rw [stepRosterEpoch_recover,
          stepRosterRecovery_of_ok h]
        exact Nat.le_refl _
      · rw [stepRosterEpoch_recover,
          stepRosterRecovery_of_not_ok h]
        exact Nat.le_refl _
  | gossip peer targetEpoch p extra signers =>
      exact mergeRosterEpoch_size_ge st peer targetEpoch p
        extra signers

/-- One step never un-names a culprit. -/
theorem stepRosterEpoch_culprits_mono (st : RosterEpochState)
    (ev : RosterEpochEvent) :
    ∀ w ∈ st.base.culprits,
      w ∈ (stepRosterEpoch st ev).base.culprits := by
  cases ev with
  | witness ev => exact stepUnified_culprits_mono st.base ev
  | recover p =>
      by_cases h : recoveryOk st.base p = true
      · rw [stepRosterEpoch_recover,
          stepRosterRecovery_of_ok h]
        exact fun w hw => hw
      · rw [stepRosterEpoch_recover,
          stepRosterRecovery_of_not_ok h]
        exact fun w hw => hw
  | gossip peer targetEpoch p extra signers =>
      intro w hw
      exact mem_mergeRosterEpoch_culprits.mpr (Or.inl hw)

/-- One step preserves a feasible strict-majority
    threshold. -/
theorem stepRosterEpoch_majority_preserved
    {st : RosterEpochState} (ev : RosterEpochEvent)
    (hmaj : st.base.roster.length < 2 * st.base.threshold)
    (hle : st.base.threshold ≤ st.base.roster.length) :
    (stepRosterEpoch st ev).base.roster.length
        < 2 * (stepRosterEpoch st ev).base.threshold
      ∧ (stepRosterEpoch st ev).base.threshold
        ≤ (stepRosterEpoch st ev).base.roster.length := by
  cases ev with
  | witness ev =>
      obtain ⟨hr, ht⟩ := stepUnified_roster_threshold
        st.base ev
      rw [stepRosterEpoch_witness]
      simp only [hr, ht]
      exact ⟨hmaj, hle⟩
  | recover p =>
      by_cases h : recoveryOk st.base p = true
      · rw [stepRosterEpoch_recover,
          stepRosterRecovery_of_ok h]
        exact ⟨(recoveryOk_iff.mp h).2.2.2.2.2.2.1,
          (recoveryOk_iff.mp h).2.2.2.2.2.2.2⟩
      · rw [stepRosterEpoch_recover,
          stepRosterRecovery_of_not_ok h]
        exact ⟨hmaj, hle⟩
  | gossip peer targetEpoch p extra signers =>
      exact mergeRosterEpoch_majority_preserved hmaj hle

/-- Over any interleaving the epoch never decreases. -/
theorem runRosterEpoch_epoch_mono (st : RosterEpochState)
    (evs : List RosterEpochEvent) :
    st.epoch ≤ (runRosterEpoch st evs).epoch := by
  induction evs generalizing st with
  | nil => simp [runRosterEpoch]
  | cons ev rest ih =>
      have h1 := stepRosterEpoch_epoch_cases st ev
      have h2 := ih (st := stepRosterEpoch st ev)
      simp only [runRosterEpoch, List.foldl_cons] at h2 ⊢
      rcases h1 with h1 | h1 <;> omega

/-- Over any interleaving the epoch rises by at most one
    per event. -/
theorem runRosterEpoch_epoch_le (st : RosterEpochState)
    (evs : List RosterEpochEvent) :
    (runRosterEpoch st evs).epoch
      ≤ st.epoch + evs.length := by
  induction evs generalizing st with
  | nil => simp [runRosterEpoch]
  | cons ev rest ih =>
      have h1 := stepRosterEpoch_epoch_cases st ev
      have h2 := ih (st := stepRosterEpoch st ev)
      simp only [runRosterEpoch, List.foldl_cons,
        List.length_cons] at h2 ⊢
      rcases h1 with h1 | h1 <;> omega

/-- Over any interleaving the accepted size never
    decreases and culprits are never un-named. -/
theorem runRosterEpoch_size_mono (st : RosterEpochState)
    (evs : List RosterEpochEvent) :
    st.base.head.size
      ≤ (runRosterEpoch st evs).base.head.size := by
  induction evs generalizing st with
  | nil => simp [runRosterEpoch]
  | cons ev rest ih =>
      have h1 := stepRosterEpoch_size_mono st ev
      have h2 := ih (st := stepRosterEpoch st ev)
      simp only [runRosterEpoch, List.foldl_cons] at h2 ⊢
      omega

/-- Over any interleaving culprits are never removed. -/
theorem runRosterEpoch_culprits_mono (st : RosterEpochState)
    (evs : List RosterEpochEvent) :
    ∀ w ∈ st.base.culprits,
      w ∈ (runRosterEpoch st evs).base.culprits := by
  induction evs generalizing st with
  | nil => simp [runRosterEpoch]
  | cons ev rest ih =>
      have h1 := stepRosterEpoch_culprits_mono st ev
      have h2 := ih (st := stepRosterEpoch st ev)
      simp only [runRosterEpoch, List.foldl_cons] at h2 ⊢
      exact fun w hw => h2 w (h1 w hw)

/-- No interleaving of witness events, recoveries and
    roster-carrying gossip can weaken a strict-majority
    quorum rule to a minority threshold. -/
theorem runRosterEpoch_majority_preserved
    {st : RosterEpochState} (evs : List RosterEpochEvent)
    (hmaj : st.base.roster.length < 2 * st.base.threshold)
    (hle : st.base.threshold ≤ st.base.roster.length) :
    (runRosterEpoch st evs).base.roster.length
        < 2 * (runRosterEpoch st evs).base.threshold
      ∧ (runRosterEpoch st evs).base.threshold
        ≤ (runRosterEpoch st evs).base.roster.length := by
  induction evs generalizing st with
  | nil => exact ⟨hmaj, hle⟩
  | cons ev rest ih =>
      obtain ⟨hmaj', hle'⟩ :=
        stepRosterEpoch_majority_preserved ev hmaj hle
      have h := ih (st := stepRosterEpoch st ev) hmaj' hle'
      simpa only [runRosterEpoch, List.foldl_cons] using h

/-- Concrete instance: stalled roster `[1, 2, 3, 4]`,
    threshold 3, culprits `[1, 2]`, head `[20, 10]`, epoch
    0. A peer that already recovered to `[3, 4, 5, 6]` at
    epoch 1 gossips with the recovery proposal itself
    (approvers `[3, 4]`) and the extension `[30, 20, 10]`
    cosigned by `[3, 4, 6]`: the lagging peer adopts the
    roster, the head and epoch 1 in one step. Replaying
    the same gossip changes nothing. The same proposal
    from a peer that has additionally named culprit 3 is
    inert for the roster — approver 3 is named in the
    merged list — while culprit 3 still merges. Checked by
    `decide`. -/
example :
    mergeRosterEpoch
        ⟨⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          0⟩
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [30, 20, 10], [1, 2],
            2⟩, 1⟩
        1 ⟨[3, 4, 5, 6], 3, [3, 4]⟩ [30] [3, 4, 6]
      = ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [30, 20, 10], [1, 2],
            2⟩, 1⟩
    ∧ mergeRosterEpoch
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [30, 20, 10], [1, 2],
            2⟩, 1⟩
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [30, 20, 10], [1, 2],
            2⟩, 1⟩
        1 ⟨[3, 4, 5, 6], 3, [3, 4]⟩ [30] [3, 4, 6]
      = ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [30, 20, 10], [1, 2],
            2⟩, 1⟩
    ∧ mergeRosterEpoch
        ⟨⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          0⟩
        ⟨⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [3], 0⟩, 1⟩
        1 ⟨[3, 4, 5, 6], 3, [3, 4]⟩ [] [3, 4]
      = ⟨⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2, 3],
            2⟩, 0⟩ := by
  decide
