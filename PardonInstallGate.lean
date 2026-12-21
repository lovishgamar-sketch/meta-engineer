import PardonOrderGate
import ForkInstallGate

/-! Phase 106: Pardon install gate — a propagated
pardon actually re-opens the roster, and a blocked
pardon provably does not.

Phases 101-105 un-name a culprit in gossip state:
rehabilitation, certificate propagation, epidemic and
batch merges, and the order-sensitivity of sequential
vs batch judgement. Phase 89 installs a roster by
re-judging recovery proposals (`resolveForkList`).
But nothing connected the two: a pardon could survive
every stale peer and still nobody had proved the
pardoned subject could actually be seated by the
fork-install rule, nor that a batch-blocked pardon
(Phase 105's fallen approver) keeps the subject
un-installable rather than merely named. This phase
closes that gap.

The combined state (`PardonForkState`) is a
`RosterForkState` plus the pardon certificates it
carries. The carrier judged by the batch merge is
`⟨forkJudgeBase x.fork, x.pardons⟩`: the pardon is
judged against the previous roster plus the local
culprit list — deliberately the *same* base fork
proposals are judged against in Phase 89, so the
certificate verdict and the install verdict can never
disagree about which roster's active set counts.
`mergePardonForkBatch` batch-merges that carrier
with any peer list (Phase 104) and writes the merged
culprits, alarms and certificates back into the fork
state, preserving roster, threshold, head, epoch,
previous roster and adopted proposal verbatim.

What is proved:

* Exactness and order-freedom carry over: final
  culprit membership is named-by-carrier-or-some-peer
  minus subjects of certificates valid against the
  total union (`mem_mergePardonForkBatch_culprits`),
  nobody is fabricated
  (`mergePardonForkBatch_no_fabrication`), and
  permuting the peers does not change who is named
  (`mergePardonForkBatch_perm_mem`).
* Headline A (`pardon_installs_after_stale_batch`):
  a unanimous pardon judged against the pre-pardon
  judge base, carried as the state's only certificate
  and batch-merged with any number of completely
  stale peers, leaves the subject un-named and every
  other pre-pardon culprit named — and the subject
  becomes installable: a singleton-roster recovery
  proposal seating them, approved by the whole
  post-merge active set, passes the Phase 82 rule
  against the merged judge base, so Phase 89's
  `resolveForkList` installs exactly that roster and
  threshold. Before the pardon, every proposal
  seating the subject is invalid against the judge
  base and its singleton resolution is inert.
* Headline B (`batch_blocked_pardon_does_not_install`):
  if some peer names an approver of the pardon and
  the subject is named by the carrier or some peer,
  with peers carrying no certificates, the subject
  stays named after the batch merge — so every
  proposal seating them is invalid against the
  merged judge base and its singleton resolution is
  inert. Phase 105's fail-closed batch verdict is
  thereby an install verdict, not just a naming one.

Honest scope: the previous roster is the judge
roster by the design choice stated above; a
deployment that judges pardons against the current
roster instead is outside this claim. The pardon is
the state's only certificate in both headlines and
peers carry none, as in Phases 103-105. Installing
the singleton roster is an existence witness that
the door is open, not a recommendation to seat the
pardoned subject alone. Modelled ids, signature
binding, Sybil resistance and gossip delivery remain
TCB/deployment items. Certificate existence is not
liveness. No claim beyond what is proved here.
-/

/-- A fork state plus the rehabilitation certificates
    it carries for gossip. -/
structure PardonForkState where
  fork : RosterForkState
  pardons : List RehabProposal
deriving DecidableEq, Repr

/-- The pardon carrier of a combined state: the
    certificates judged against `forkJudgeBase` —
    previous roster plus local culprits, the same
    base Phase 89 judges fork proposals against, so
    pardon and install verdicts share one active
    set. -/
def pardonForkCarrier (x : PardonForkState) :
    PardonState :=
  ⟨forkJudgeBase x.fork, x.pardons⟩

/-- Batch-merge the carrier with a peer list
    (Phase 104) and write merged culprits, alarms
    and certificates back into the fork state.
    Roster, threshold, head, epoch, previous roster
    and adopted proposal are kept verbatim: gossip
    about pardons never rotates the roster by
    itself — installation stays Phase 89's step. -/
def mergePardonForkBatch (x : PardonForkState)
    (peers : List PardonState) : PardonForkState :=
  ⟨⟨⟨x.fork.base.roster, x.fork.base.threshold,
        x.fork.base.head,
        (mergePardonBatch (pardonForkCarrier x)
          peers).base.culprits,
        (mergePardonBatch (pardonForkCarrier x)
          peers).base.alarms⟩,
      x.fork.epoch, x.fork.prevRoster,
      x.fork.adopted⟩,
    (mergePardonBatch (pardonForkCarrier x)
      peers).pardons⟩

/-- The batch write-back preserves roster, threshold,
    head, epoch, previous roster and adopted proposal
    verbatim; alarms are at least the carrier's and
    every peer's; certificates accumulate exactly —
    the carrier's and every peer's all survive. -/
theorem mergePardonForkBatch_preserves
    (x : PardonForkState) (peers : List PardonState) :
    (mergePardonForkBatch x peers).fork.base.roster
        = x.fork.base.roster
    ∧ (mergePardonForkBatch x peers).fork.base.threshold
        = x.fork.base.threshold
    ∧ (mergePardonForkBatch x peers).fork.base.head
        = x.fork.base.head
    ∧ (mergePardonForkBatch x peers).fork.epoch
        = x.fork.epoch
    ∧ (mergePardonForkBatch x peers).fork.prevRoster
        = x.fork.prevRoster
    ∧ (mergePardonForkBatch x peers).fork.adopted
        = x.fork.adopted
    ∧ x.fork.base.alarms
        ≤ (mergePardonForkBatch x peers).fork.base.alarms
    ∧ (∀ y ∈ peers, y.base.alarms
        ≤ (mergePardonForkBatch x peers).fork.base.alarms)
    ∧ (mergePardonForkBatch x peers).pardons
        = batchPardons (pardonForkCarrier x) peers
    ∧ (∀ p ∈ x.pardons,
        p ∈ (mergePardonForkBatch x peers).pardons)
    ∧ ∀ y ∈ peers, ∀ p ∈ y.pardons,
        p ∈ (mergePardonForkBatch x peers).pardons := by
  have hpres := mergePardonBatch_preserves
    (pardonForkCarrier x) peers
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    hpres.2.2.2.2.1, hpres.2.2.2.2.2, rfl, ?_, ?_⟩
  · intro p hp
    exact mem_batchPardons.mpr (Or.inl hp)
  · intro y hy p hp
    exact mem_batchPardons.mpr (Or.inr ⟨y, hy, hp⟩)

/-- Exactness: culprit membership after the batch
    write-back is named-by-carrier-or-some-peer minus
    subjects of certificates valid against the total
    union, judged on the previous roster. -/
theorem mem_mergePardonForkBatch_culprits
    {x : PardonForkState} {peers : List PardonState}
    {w : Nat} :
    w ∈ (mergePardonForkBatch x peers).fork.base.culprits
      ↔ (w ∈ x.fork.base.culprits
          ∨ ∃ y ∈ peers, w ∈ y.base.culprits)
        ∧ ∀ p ∈ batchPardons (pardonForkCarrier x)
            peers,
            pardonCertOk x.fork.prevRoster
              (batchUnion (pardonForkCarrier x) peers)
              p = true
            → w ≠ p.subject :=
  mem_mergePardonBatch_culprits

/-- Nobody is fabricated by the batch write-back:
    every final culprit was named by the carrier or
    some peer. -/
theorem mergePardonForkBatch_no_fabrication
    {x : PardonForkState} {peers : List PardonState}
    {w : Nat}
    (hw : w ∈ (mergePardonForkBatch x peers).fork.base.culprits) :
    w ∈ x.fork.base.culprits
      ∨ ∃ y ∈ peers, w ∈ y.base.culprits :=
  (mem_mergePardonForkBatch_culprits.mp hw).1

/-- Arrival order does not matter: permuting the
    peer list changes neither who is named after
    the batch write-back. -/
theorem mergePardonForkBatch_perm_mem
    {x : PardonForkState}
    {peers peers' : List PardonState}
    (hperm : List.Perm peers peers') {w : Nat} :
    w ∈ (mergePardonForkBatch x peers).fork.base.culprits
      ↔ w ∈ (mergePardonForkBatch x peers').fork.base.culprits :=
  mergePardonBatch_perm_mem hperm

/-- A named id cannot be installed: any recovery
    proposal seating them is invalid against the
    judge base (the culprit-free roster rule), and
    its singleton Phase 89 resolution is inert. -/
theorem fork_named_id_uninstallable
    {x : RosterForkState} {w : Nat}
    (hw : w ∈ x.base.culprits)
    {q : RecoveryProposal} (hq : w ∈ q.newRoster) :
    ¬ recoveryOk (forkJudgeBase x) q = true
    ∧ resolveForkList x [q] = x := by
  have hinvalid : ¬ recoveryOk (forkJudgeBase x) q
      = true := fun hok =>
    (recoveryOk_iff.mp hok).2.2.2.2.2.1 w hq hw
  exact ⟨hinvalid,
    resolveForkList_singleton_invalid hinvalid⟩

/-- An un-named id can be installed, provided the
    previous roster is duplicate-free and its active
    set is nonempty: the singleton roster at
    threshold 1, approved by the whole active set,
    passes the Phase 82 rule against the judge base
    and Phase 89 installs exactly it. -/
theorem singleton_roster_installable_of_unnamed
    {x : RosterForkState} {w : Nat}
    (hw : w ∉ x.base.culprits)
    (hnodup : x.prevRoster.Nodup)
    (hactive : 0 < (activeSigners x.prevRoster
      x.base.culprits).length) :
    ∃ q : RecoveryProposal,
      q.newRoster = [w] ∧ q.newThreshold = 1
      ∧ recoveryOk (forkJudgeBase x) q = true
      ∧ resolveForkList x [q]
          = ⟨⟨[w], 1, x.base.head, x.base.culprits,
                x.base.alarms + 1⟩,
              x.epoch, x.prevRoster, some q⟩ := by
  refine ⟨⟨[w], 1,
    activeSigners x.prevRoster x.base.culprits⟩,
    rfl, rfl, ?_, ?_⟩
  · rw [recoveryOk_iff]
    exact ⟨List.filter_sublist.nodup hnodup,
      fun _ hw' => hw', fun _ hw' => hw', hactive,
      by simp, fun v hv => by
        rw [List.mem_singleton] at hv
        rw [hv]; exact hw, by simp, by simp⟩
  · exact resolveForkList_singleton_valid (by
      rw [recoveryOk_iff]
      exact ⟨List.filter_sublist.nodup hnodup,
        fun _ hw' => hw', fun _ hw' => hw', hactive,
        by simp, fun v hv => by
          rw [List.mem_singleton] at hv
          rw [hv]; exact hw, by simp, by simp⟩)

/-- Headline A: a unanimous pardon judged against
    the pre-pardon judge base, carried as the state's
    only certificate and batch-merged with any number
    of completely stale peers (same culprit membership
    as the carrier, no certificates), leaves the
    subject un-named and every other pre-pardon
    culprit named — and the subject becomes
    installable: some recovery proposal seating them
    passes against the merged judge base and Phase 89
    installs exactly its roster and threshold.
    Before the pardon, every proposal seating the
    subject is invalid and inert. The previous roster
    must be duplicate-free for the install witness;
    the post-merge active set is nonempty because the
    pre-pardon active witnesses stay un-named. -/
theorem pardon_installs_after_stale_batch
    {x : PardonForkState} {p : RehabProposal}
    (h : rehabOk (forkJudgeBase x.fork) p = true)
    (hcert : x.pardons = [p])
    (hnodup : x.fork.prevRoster.Nodup)
    {peers : List PardonState}
    (hstale : ∀ y ∈ peers, ∀ w,
      w ∈ y.base.culprits ↔ w ∈ x.fork.base.culprits)
    (hnocert : ∀ y ∈ peers, y.pardons = []) :
    p.subject ∉ (mergePardonForkBatch x peers).fork.base.culprits
    ∧ (∀ a ∈ x.fork.base.culprits, a ≠ p.subject →
        a ∈ (mergePardonForkBatch x peers).fork.base.culprits)
    ∧ (∃ q : RecoveryProposal,
        q.newRoster = [p.subject]
        ∧ q.newThreshold = 1
        ∧ recoveryOk
            (forkJudgeBase
              (mergePardonForkBatch x peers).fork)
            q = true
        ∧ resolveForkList
            (mergePardonForkBatch x peers).fork [q]
            = ⟨⟨[p.subject], 1,
                  (mergePardonForkBatch x peers).fork.base.head,
                  (mergePardonForkBatch x peers).fork.base.culprits,
                  (mergePardonForkBatch x peers).fork.base.alarms + 1⟩,
                (mergePardonForkBatch x peers).fork.epoch,
                (mergePardonForkBatch x peers).fork.prevRoster,
                some q⟩)
    ∧ ∀ q : RecoveryProposal,
        p.subject ∈ q.newRoster →
        ¬ recoveryOk (forkJudgeBase x.fork) q = true
        ∧ resolveForkList x.fork [q] = x.fork := by
  have hsubj_pre : p.subject ∈ x.fork.base.culprits :=
    (rehabOk_iff.mp h).1
  -- The total union has exactly the pre-pardon
  -- membership: stale peers name nobody new.
  have hunion : ∀ a,
      a ∈ batchUnion (pardonForkCarrier x) peers
        ↔ a ∈ x.fork.base.culprits := by
    intro a
    rw [mem_batchUnion]
    constructor
    · rintro (ha | ⟨y, hy, ha⟩)
      · exact ha
      · exact (hstale y hy a).mp ha
    · exact fun ha => Or.inl ha
  -- So the certificate re-validates against the
  -- total union, exactly as it validated pre-pardon.
  have hcert_ok : pardonCertOk x.fork.prevRoster
      (batchUnion (pardonForkCarrier x) peers) p
      = true := by
    rw [pardonCertOk_eq_of_culprits_mem_eq hunion]
    exact h
  have honly : ∀ q ∈ batchPardons
        (pardonForkCarrier x) peers, q = p := by
    intro q hq
    rcases mem_batchPardons.mp hq with hq | ⟨y, hy, hq⟩
    · have hq' : q ∈ x.pardons := hq
      rw [hcert] at hq'
      simpa using hq'
    · rw [hnocert y hy] at hq
      simp at hq
  have hunnamed : p.subject
      ∉ (mergePardonForkBatch x peers).fork.base.culprits :=
    batch_pardon_survives
      (mem_batchPardons.mpr (Or.inl (by
        show p ∈ x.pardons
        rw [hcert]; simp)))
      hcert_ok
  have hothers : ∀ a ∈ x.fork.base.culprits,
      a ≠ p.subject →
      a ∈ (mergePardonForkBatch x peers).fork.base.culprits := by
    intro a ha hane
    apply mergePardonBatch_keeps_unpardoned
      (Or.inl ha)
    intro q hq _
    rw [honly q hq]
    exact hane
  -- Post-merge active set is nonempty: a pre-pardon
  -- active witness is named by nobody in the batch
  -- result, whose culprits all come from the
  -- pre-pardon list.
  have hactive : 0 < (activeSigners
      (mergePardonForkBatch x peers).fork.prevRoster
      (mergePardonForkBatch x peers).fork.base.culprits).length := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos
      (rehabOk_iff.mp h).2.2.2.2
    rw [mem_activeSigners] at hw
    apply List.length_pos_of_mem
    rw [mem_activeSigners]
    refine ⟨hw.1, fun hwmerged => hw.2 ?_⟩
    rcases mergePardonForkBatch_no_fabrication
        hwmerged with hw' | ⟨y, hy, hw'⟩
    · exact hw'
    · exact (hstale y hy w).mp hw'
  exact ⟨hunnamed, hothers,
    singleton_roster_installable_of_unnamed
      hunnamed hnodup hactive,
    fun q hq =>
      fork_named_id_uninstallable hsubj_pre hq⟩

/-- Headline B: if some peer in the batch names an
    approver of the pardon and the subject is named
    by the carrier or some peer, with the pardon the
    state's only certificate and peers carrying none,
    the subject stays named after the batch merge —
    so every proposal seating them is invalid against
    the merged judge base and its singleton Phase 89
    resolution is inert. The batch-blocked pardon
    does not install. (No pre-pardon validity of the
    pardon is needed: the fallen approver alone
    fails the certificate closed against the total
    union, Phase 105's mechanism.) -/
theorem batch_blocked_pardon_does_not_install
    {x : PardonForkState} {p : RehabProposal}
    (hcert : x.pardons = [p])
    {peers : List PardonState}
    (hnocert : ∀ y ∈ peers, y.pardons = [])
    {fallen : PardonState} {w : Nat}
    (hw : w ∈ p.approvers)
    (hfallen_mem : fallen ∈ peers)
    (hfallen : w ∈ fallen.base.culprits)
    (hnamed : p.subject ∈ x.fork.base.culprits
      ∨ ∃ y ∈ peers,
          p.subject ∈ y.base.culprits) :
    p.subject ∈ (mergePardonForkBatch x peers).fork.base.culprits
    ∧ ∀ q : RecoveryProposal,
        p.subject ∈ q.newRoster →
        ¬ recoveryOk
            (forkJudgeBase
              (mergePardonForkBatch x peers).fork)
            q = true
        ∧ resolveForkList
            (mergePardonForkBatch x peers).fork [q]
            = (mergePardonForkBatch x peers).fork := by
  have hstays : p.subject
      ∈ (mergePardonForkBatch x peers).fork.base.culprits := by
    apply mergePardonBatch_keeps_unpardoned hnamed
    intro q hq hok
    have hqp : q = p := by
      rcases mem_batchPardons.mp hq with hq
        | ⟨y, hy, hq⟩
      · have hq' : q ∈ x.pardons := hq
        rw [hcert] at hq'
        simpa using hq'
      · rw [hnocert y hy] at hq
        simp at hq
    subst hqp
    exact absurd hok
      (batch_pardon_invalid_of_approver_named hw
        (Or.inr ⟨fallen, hfallen_mem, hfallen⟩))
  exact ⟨hstays, fun q hq =>
    fork_named_id_uninstallable hstays hq⟩

/-- Concrete instance: roster and previous roster
    `[4, 5, 6, 7]`, culprits `[1, 2, 3]`, unanimous
    pardon of 1 carried by the state (Phases
    101-105's shape). Batch-merged with a stale peer
    still naming `[1, 2, 3]`, culprits become
    `[2, 3]` and the singleton proposal seating 1
    (threshold 1, approvers `[4, 5, 6, 7]`) installs
    roster `[1]` with the alarm raised. Before the
    merge that same proposal is inert. Batch-merged
    instead with a peer who knows approver 4 fell
    (`[2, 3, 4]`), culprits become `[1, 2, 3, 4]` —
    1 stays named and the proposal is inert.
    Checked by `decide`. -/
example :
    let x : PardonForkState :=
      ⟨⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
          [1, 2, 3], 0⟩,
        1, [4, 5, 6, 7], none⟩,
        [⟨1, [4, 5, 6, 7]⟩]⟩
    let stale : PardonState :=
      ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
        [1, 2, 3], 0⟩, []⟩
    let fallen : PardonState :=
      ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
        [2, 3, 4], 0⟩, []⟩
    let q : RecoveryProposal :=
      ⟨[1], 1, [4, 5, 6, 7]⟩
    (mergePardonForkBatch x [stale]).fork.base.culprits
      = [2, 3]
    ∧ resolveForkList
        (mergePardonForkBatch x [stale]).fork [q]
      = ⟨⟨[1], 1, treeHeadOf [20, 10], [2, 3], 1⟩,
          1, [4, 5, 6, 7], some q⟩
    ∧ resolveForkList x.fork [q] = x.fork
    ∧ (mergePardonForkBatch x [fallen]).fork.base.culprits
      = [1, 2, 3, 4]
    ∧ resolveForkList
        (mergePardonForkBatch x [fallen]).fork [q]
      = (mergePardonForkBatch x [fallen]).fork := by
  decide
