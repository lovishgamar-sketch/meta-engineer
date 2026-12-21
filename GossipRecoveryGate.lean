import UnifiedRecoveryGate
import UnifiedGossipGate

/-! Phase 84: Gossip-recovery gate — one event stream for
checkpoint acceptance, evidence, quarantine, roster
recovery, *and* peer gossip.

Phase 81 merged two unified states and Phase 83 unified
observe/submit/recover into one stream, but gossip still
sat outside that stream. A deployment could therefore
merge a peer's culprits into a copy, recover against a
stale culprit list, or keep accepting under a roster the
merged culprit knowledge had already stalled — the same
wiring seam Phases 80 and 83 removed, one level up.

Phase 84 closes it: `FullGossipEvent` wraps a Phase 83
event or a gossip merge (peer state, claimed consistency
proof, cosigners), and `stepFullGossip` dispatches to
exactly `stepFullWitness` or exactly `mergeUnified`. A
stream with no gossip is bit-for-bit the Phase 83 run
(`runFullGossip_full_map`).

What any interleaving guarantees:

* Head size never decreases and culprits are never
  un-named (`runFullGossip_size_mono`,
  `runFullGossip_culprits_mono`); a culprit learned from
  a peer survives every later event, recovery included.
* Roster and threshold change only through an accepted
  recovery: witness *and gossip* events keep them
  (`stepFullGossip_gossip_roster_threshold`), so gossip
  cannot renegotiate the quorum rule and a recovered
  roster cannot be silently reverted by merging a peer
  still on the old one. A feasible strict-majority
  threshold stays strict-majority
  (`runFullGossip_majority_preserved`).
* Cross-effects are proved, not assumed: after gossip
  names a culprit, that culprit approving a recovery is
  inert (`runFullGossip_peer_culprit_recover_inert`) and
  that culprit cosigning an extension is inert
  (`runFullGossip_peer_culprit_observe_inert`); gossip
  after an accepted recovery merges culprits and can
  adopt the peer head under the *recovered* roster,
  judged against the merged quarantine
  (`runFullGossip_recovery_then_gossip_adopts`).
* Alarms: a gossip step never drops below either peer
  and exceeds the larger counter by at most the one fork
  alarm (`stepFullGossip_gossip_alarms_bounds`) — unlike
  witness/recovery steps, gossip can import a peer's
  larger counter, so no per-event `+1` bound over the
  local counter is claimed for mixed streams.

Honest scope: dispatch/interleaving rule for events that
reach this gate; the peer state in a gossip event is a
modelled state, so gossip delivery, signature binding of
signers/approvers, Sybil resistance of new roster ids,
and collision resistance of a real digest remain
TCB/deployment items, as in Phases 81 and 83. Merge keeps
the left roster/threshold authoritative (Phase 81), so
two peers that recovered to *different* rosters do not
converge rosters here — that needs a roster-agreement
rule this phase does not claim. Certificate existence is
not liveness.
-/

/-- One input to the full gate: a Phase 83 event
    (observe / submit / recover) or a gossip merge of a
    peer state carrying a claimed consistency proof and
    cosigners for the peer head. -/
inductive FullGossipEvent where
  | full (ev : FullWitnessEvent)
  | gossip (peer : UnifiedWitnessState)
      (extra signers : List Nat)
deriving DecidableEq, Repr

/-- The full rule, one event: dispatch to exactly the
    Phase 83 step or exactly the Phase 81 merge. -/
def stepFullGossip (st : UnifiedWitnessState) :
    FullGossipEvent -> UnifiedWitnessState
  | .full ev => stepFullWitness st ev
  | .gossip peer extra signers =>
      mergeUnified st peer extra signers

/-- Run a mixed stream of witness, recovery and gossip
    events. -/
def runFullGossip (st : UnifiedWitnessState)
    (evs : List FullGossipEvent) : UnifiedWitnessState :=
  evs.foldl stepFullGossip st

/-- A full event is exactly the Phase 83 step. -/
theorem stepFullGossip_full (st : UnifiedWitnessState)
    (ev : FullWitnessEvent) :
    stepFullGossip st (.full ev) = stepFullWitness st ev :=
  rfl

/-- A gossip event is exactly the Phase 81 merge. -/
theorem stepFullGossip_gossip (st peer : UnifiedWitnessState)
    (extra signers : List Nat) :
    stepFullGossip st (.gossip peer extra signers)
      = mergeUnified st peer extra signers :=
  rfl

/-- A stream with no gossip is bit-for-bit the Phase 83
    run: adding the gossip constructor changed nothing
    for existing deployments. -/
theorem runFullGossip_full_map (st : UnifiedWitnessState)
    (evs : List FullWitnessEvent) :
    runFullGossip st (evs.map FullGossipEvent.full)
      = runFullWitness st evs := by
  induction evs generalizing st with
  | nil => rfl
  | cons ev rest ih =>
      simp only [List.map_cons, runFullGossip, runFullWitness,
        List.foldl_cons, stepFullGossip_full]
      simpa only [runFullGossip, runFullWitness] using
        ih (st := stepFullWitness st ev)

/-- Mixed streams compose. -/
theorem runFullGossip_append (st : UnifiedWitnessState)
    (evs₁ evs₂ : List FullGossipEvent) :
    runFullGossip st (evs₁ ++ evs₂)
      = runFullGossip (runFullGossip st evs₁) evs₂ := by
  simp [runFullGossip, List.foldl_append]

/-- One full-gossip step never rolls the accepted head
    back, gossip included. -/
theorem stepFullGossip_size_mono (st : UnifiedWitnessState)
    (ev : FullGossipEvent) :
    st.head.size ≤ (stepFullGossip st ev).head.size := by
  cases ev with
  | full ev => exact stepFullWitness_size_mono st ev
  | gossip peer extra signers =>
      exact mergeUnified_size_ge st peer extra signers

/-- Over any interleaving the accepted size never
    decreases. -/
theorem runFullGossip_size_mono (st : UnifiedWitnessState)
    (evs : List FullGossipEvent) :
    st.head.size ≤ (runFullGossip st evs).head.size := by
  induction evs generalizing st with
  | nil => simp [runFullGossip]
  | cons ev rest ih =>
      have h1 := stepFullGossip_size_mono st ev
      have h2 := ih (st := stepFullGossip st ev)
      simp only [runFullGossip, List.foldl_cons] at h2 ⊢
      omega

/-- One full-gossip step never un-names a culprit. -/
theorem stepFullGossip_culprits_mono
    (st : UnifiedWitnessState) (ev : FullGossipEvent) :
    ∀ w ∈ st.culprits, w ∈ (stepFullGossip st ev).culprits := by
  cases ev with
  | full ev => exact stepFullWitness_culprits_mono st ev
  | gossip peer extra signers =>
      intro w hw
      exact mem_mergeUnified_culprits.mpr (Or.inl hw)

/-- Over any interleaving culprits are never removed:
    neither recovery nor gossip can launder accountability
    away. -/
theorem runFullGossip_culprits_mono
    (st : UnifiedWitnessState) (evs : List FullGossipEvent) :
    ∀ w ∈ st.culprits, w ∈ (runFullGossip st evs).culprits := by
  induction evs generalizing st with
  | nil => simp [runFullGossip]
  | cons ev rest ih =>
      have h1 := stepFullGossip_culprits_mono st ev
      have h2 := ih (st := stepFullGossip st ev)
      simp only [runFullGossip, List.foldl_cons] at h2 ⊢
      exact fun w hw => h2 w (h1 w hw)

/-- A culprit learned from a peer survives every later
    event in the stream, recovery included. -/
theorem runFullGossip_peer_culprit_survives
    {st peer : UnifiedWitnessState}
    {extra signers : List Nat}
    {evs : List FullGossipEvent} {w : Nat}
    (hw : w ∈ peer.culprits) :
    w ∈ (runFullGossip st
          (.gossip peer extra signers :: evs)).culprits := by
  have hmem : w ∈ (stepFullGossip st
      (.gossip peer extra signers)).culprits :=
    mem_mergeUnified_culprits.mpr (Or.inr hw)
  have h := runFullGossip_culprits_mono
    (stepFullGossip st (.gossip peer extra signers)) evs w hmem
  simpa only [runFullGossip, List.foldl_cons] using h

/-- Gossip never touches roster or threshold: merging a
    peer still on an old roster cannot revert a recovered
    deployment, and gossip cannot renegotiate the quorum
    rule. Only an accepted recovery changes either field. -/
theorem stepFullGossip_gossip_roster_threshold
    (st peer : UnifiedWitnessState) (extra signers : List Nat) :
    (stepFullGossip st (.gossip peer extra signers)).roster
        = st.roster
      ∧ (stepFullGossip st (.gossip peer extra signers)).threshold
        = st.threshold :=
  mergeUnified_roster_threshold st peer extra signers

/-- A gossip step's alarms never drop below either peer
    and exceed the larger counter by at most the one fork
    alarm. -/
theorem stepFullGossip_gossip_alarms_bounds
    (st peer : UnifiedWitnessState) (extra signers : List Nat) :
    st.alarms
        ≤ (stepFullGossip st (.gossip peer extra signers)).alarms
      ∧ peer.alarms
        ≤ (stepFullGossip st (.gossip peer extra signers)).alarms
      ∧ (stepFullGossip st (.gossip peer extra signers)).alarms
        ≤ max st.alarms peer.alarms + 1 :=
  mergeUnified_alarms_bounds st peer extra signers

/-- One full-gossip step preserves a feasible
    strict-majority threshold. -/
theorem stepFullGossip_majority_preserved
    {st : UnifiedWitnessState} (ev : FullGossipEvent)
    (hmaj : st.roster.length < 2 * st.threshold)
    (hle : st.threshold ≤ st.roster.length) :
    (stepFullGossip st ev).roster.length
        < 2 * (stepFullGossip st ev).threshold
      ∧ (stepFullGossip st ev).threshold
        ≤ (stepFullGossip st ev).roster.length := by
  cases ev with
  | full ev =>
      exact stepFullWitness_majority_preserved ev hmaj hle
  | gossip peer extra signers =>
      obtain ⟨hr, ht⟩ :=
        stepFullGossip_gossip_roster_threshold st peer
          extra signers
      rw [hr, ht]
      exact ⟨hmaj, hle⟩

/-- No interleaving of observations, evidence, recoveries
    and gossip can weaken a strict-majority quorum rule to
    a minority threshold. -/
theorem runFullGossip_majority_preserved
    {st : UnifiedWitnessState} (evs : List FullGossipEvent)
    (hmaj : st.roster.length < 2 * st.threshold)
    (hle : st.threshold ≤ st.roster.length) :
    (runFullGossip st evs).roster.length
        < 2 * (runFullGossip st evs).threshold
      ∧ (runFullGossip st evs).threshold
        ≤ (runFullGossip st evs).roster.length := by
  induction evs generalizing st with
  | nil => exact ⟨hmaj, hle⟩
  | cons ev rest ih =>
      obtain ⟨hmaj', hle'⟩ :=
        stepFullGossip_majority_preserved ev hmaj hle
      have h := ih (st := stepFullGossip st ev) hmaj' hle'
      simpa only [runFullGossip, List.foldl_cons] using h

/-- After gossip names a culprit, a recovery approved by
    that culprit is inert in-stream: peer knowledge is in
    force before recovery is judged, so recovery cannot be
    run against a stale culprit list. -/
theorem runFullGossip_peer_culprit_recover_inert
    {st peer : UnifiedWitnessState}
    {extra signers : List Nat} {p : RecoveryProposal}
    {w : Nat}
    (hw : w ∈ peer.culprits) (hwa : w ∈ p.approvers) :
    runFullGossip st
        [.gossip peer extra signers,
         .full (.recover p)]
      = mergeUnified st peer extra signers := by
  simp only [runFullGossip, List.foldl_cons, List.foldl_nil,
    stepFullGossip_gossip, stepFullGossip_full]
  exact stepFullWitness_culprit_recover_inert
    (mem_mergeUnified_culprits.mpr (Or.inr hw)) hwa

/-- After gossip names a culprit, an extension cosigned by
    that culprit (away from a fork) is inert in-stream and
    the merged state is left exactly as gossip left it. -/
theorem runFullGossip_peer_culprit_observe_inert
    {st peer : UnifiedWitnessState}
    {extra signers : List Nat}
    {claimed : TreeHead} {extra' signers' : List Nat}
    {w : Nat}
    (hw : w ∈ peer.culprits) (hws : w ∈ signers')
    (hfork : ¬ (claimed.size
        = (mergeUnified st peer extra signers).head.size
      ∧ claimed.root
        ≠ (mergeUnified st peer extra signers).head.root)) :
    runFullGossip st
        [.gossip peer extra signers,
         .full (.witness (.observe claimed extra' signers'))]
      = mergeUnified st peer extra signers := by
  simp only [runFullGossip, List.foldl_cons, List.foldl_nil,
    stepFullGossip_gossip, stepFullGossip_full,
    stepFullWitness_witness]
  exact stepUnified_culprit_observe_inert
    (mem_mergeUnified_culprits.mpr (Or.inr hw)) hws hfork

/-- Gossip after an accepted recovery adopts a larger peer
    head under the *recovered* roster and threshold, with
    the certificate quarantined against the merged culprit
    list, and preserves the recovered deployment fields. -/
theorem runFullGossip_recovery_then_gossip_adopts
    {st peer : UnifiedWitnessState} {p : RecoveryProposal}
    {extra signers : List Nat}
    (h : recoveryOk st p = true)
    (hsize : st.head.size < peer.head.size)
    (hlen : extra.length = peer.head.size - st.head.size)
    (hverify : verifyConsistency st.head.root peer.head.root
      extra = true)
    (hcert : quarantinedCertOk p.newRoster p.newThreshold
      (unionCulprits st.culprits peer.culprits)
      signers = true) :
    runFullGossip st
        [.full (.recover p), .gossip peer extra signers]
      = ⟨p.newRoster, p.newThreshold, peer.head,
          unionCulprits st.culprits peer.culprits,
          max st.alarms peer.alarms⟩ := by
  simp only [runFullGossip, List.foldl_cons, List.foldl_nil,
    stepFullGossip_full, stepFullGossip_gossip,
    stepFullWitness_recover]
  rw [stepRecovery_of_ok h]
  exact mergeUnified_adopts hsize hlen hverify hcert

/-- Concrete instance: roster `[1, 2, 3, 4]`, threshold 3,
    culprits `[1, 2]`, head `[20, 10]` — stalled. In one
    stream, unanimous active approval `[3, 4]` recovers to
    `[3, 4, 5, 6]` at threshold 3, then gossip from a peer
    at the extension `[30, 20, 10]` that has named culprit
    5 adopts the extension cosigned by active `[3, 4, 6]`,
    culprits `[1, 2, 5]`, recovered roster kept. The same
    gossip cosigned by peer-named culprit 5 merges culprits
    but keeps the old head, and gossip first naming 3 makes
    the recovery approved by `[3, 4]` inert — checked by
    `decide`. -/
example :
    runFullGossip ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        [.full (.recover ⟨[3, 4, 5, 6], 3, [3, 4]⟩),
         .gossip ⟨[1, 2, 3, 4], 3, treeHeadOf [30, 20, 10],
            [5], 0⟩ [30] [3, 4, 6]]
      = ⟨[3, 4, 5, 6], 3, treeHeadOf [30, 20, 10], [1, 2, 5], 2⟩
    ∧ runFullGossip ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        [.full (.recover ⟨[3, 4, 5, 6], 3, [3, 4]⟩),
         .gossip ⟨[1, 2, 3, 4], 3, treeHeadOf [30, 20, 10],
            [5], 0⟩ [30] [3, 4, 5]]
      = ⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2, 5], 2⟩
    ∧ runFullGossip ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2], 2⟩
        [.gossip ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10],
            [3], 0⟩ [] [3, 4],
         .full (.recover ⟨[3, 4, 5, 6], 3, [3, 4]⟩)]
      = ⟨[1, 2, 3, 4], 3, treeHeadOf [20, 10], [1, 2, 3], 2⟩ := by
  decide
