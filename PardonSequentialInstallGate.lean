import PardonInstallGate

/-! Phase 107: Pardon sequential install gate —
arrival order decides who can be seated, not just
who is named.

Phase 105 proved sequential pardon judgement is
order-sensitive and batch judgement is not, at the
level of culprit naming. Phase 106 connected batch
judgement to roster installation. This phase closes
the remaining corner: the same order sensitivity,
stated as an install verdict.

`mergePardonForkSequential` applies the pardon to
the judge base first (`stepPardon`, Phase 102's
carrier), folds the peers in arrival order
(Phase 103's `mergePardonAll`), and writes culprits,
alarms and certificates back into the fork state,
preserving roster, threshold, head, epoch, previous
roster and adopted proposal verbatim — as in
Phase 106, gossip never rotates the roster itself;
installation stays Phase 89's step.

Headline (`pardon_install_order_sensitive`): one
state, one unanimous pardon, one stale crowd, one
peer who knows an approver has fallen but does not
name the subject. Sequentially, stale-first leaves
the subject un-named and installable (a singleton
proposal passes and Phase 89 installs it), while
fallen-first keeps the subject named and every
proposal seating them inert. In a batch, both
orders keep the subject named and un-installable.
So the choice of judgement is a choice about who
can be seated on yesterday's approver set, with
proved consequences either way.

Honest scope: the stale crowd is nonempty and
completely stale, peers carry no certificates, the
fallen peer does not name the subject, and one
approver must survive un-named by the fallen peer
for the install witness's active set to be
nonempty — all stated as hypotheses, none hidden.
The singleton install is an existence witness, not
a recommendation. Modelled ids, signature binding,
Sybil resistance and gossip delivery remain
TCB/deployment items. Certificate existence is not
liveness. No claim beyond what is proved here.
-/

/-- Write a merged pardon state back into a fork
    state: culprits, alarms and certificates from
    the merge; roster, threshold, head, epoch,
    previous roster and adopted proposal verbatim. -/
def writeBackPardonFork (x : PardonForkState)
    (s : PardonState) : PardonForkState :=
  ⟨⟨⟨x.fork.base.roster, x.fork.base.threshold,
        x.fork.base.head, s.base.culprits,
        s.base.alarms⟩,
      x.fork.epoch, x.fork.prevRoster,
      x.fork.adopted⟩,
    s.pardons⟩

/-- The sequential carrier: the pardon applied to
    the judge base (previous roster plus local
    culprits — the same base Phase 89 judges fork
    proposals against), certificate recorded. An
    invalid pardon leaves the judge base unchanged
    and records nothing (`stepPardon`). -/
def sequentialPardonCarrier (x : PardonForkState)
    (p : RehabProposal) : PardonState :=
  stepPardon ⟨forkJudgeBase x.fork, []⟩ p

/-- Sequential pardon gossip for a fork state:
    apply the pardon, fold peers in arrival order
    re-validating against the union seen so far
    (Phase 103), write the result back. -/
def mergePardonForkSequential (x : PardonForkState)
    (p : RehabProposal) (peers : List PardonState) :
    PardonForkState :=
  writeBackPardonFork x
    (mergePardonAll (sequentialPardonCarrier x p)
      peers)

/-- The carrier never silences or invents alarms:
    its alarm counter is the fork state's own,
    whether the pardon was accepted or not. -/
theorem sequentialPardonCarrier_alarms
    (x : PardonForkState) (p : RehabProposal) :
    (sequentialPardonCarrier x p).base.alarms
      = x.fork.base.alarms := by
  by_cases h : rehabOk (forkJudgeBase x.fork) p
      = true
  · rw [sequentialPardonCarrier, stepPardon_of_ok h]
    exact (stepRehab_preserves _ p).2.2.2
  · simp only [sequentialPardonCarrier, stepPardon, h]
    rfl

/-- The sequential write-back preserves roster,
    threshold, head, epoch, previous roster and
    adopted proposal verbatim; alarms are at least
    the carrier's and every peer's; certificates
    accumulate exactly — the carrier's, then every
    peer's in arrival order. -/
theorem mergePardonForkSequential_preserves
    (x : PardonForkState) (p : RehabProposal)
    (peers : List PardonState) :
    (mergePardonForkSequential x p peers).fork.base.roster
        = x.fork.base.roster
    ∧ (mergePardonForkSequential x p
        peers).fork.base.threshold
        = x.fork.base.threshold
    ∧ (mergePardonForkSequential x p peers).fork.base.head
        = x.fork.base.head
    ∧ (mergePardonForkSequential x p peers).fork.epoch
        = x.fork.epoch
    ∧ (mergePardonForkSequential x p
        peers).fork.prevRoster
        = x.fork.prevRoster
    ∧ (mergePardonForkSequential x p peers).fork.adopted
        = x.fork.adopted
    ∧ x.fork.base.alarms
        ≤ (mergePardonForkSequential x p
            peers).fork.base.alarms
    ∧ (∀ y ∈ peers, y.base.alarms
        ≤ (mergePardonForkSequential x p
            peers).fork.base.alarms)
    ∧ (mergePardonForkSequential x p peers).pardons
        = (sequentialPardonCarrier x p).pardons
          ++ (peers.map PardonState.pardons).flatten := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [← sequentialPardonCarrier_alarms x p]
    exact mergePardonAll_alarms_le _ _
  · intro y hy
    exact mergePardonAll_peer_alarms_le hy
  · exact mergePardonAll_pardons _ _

/-- Nobody is fabricated by sequential gossip: every
    final culprit was named by the carrier or some
    peer, in whatever order they arrived. -/
theorem mergePardonForkSequential_no_fabrication
    {x : PardonForkState} {p : RehabProposal}
    {peers : List PardonState} {w : Nat}
    (hw : w ∈ (mergePardonForkSequential x p
        peers).fork.base.culprits) :
    w ∈ (sequentialPardonCarrier x p).base.culprits
      ∨ ∃ y ∈ peers, w ∈ y.base.culprits :=
  mergePardonAll_no_fabrication hw

/-- Headline: arrival order is an install verdict.
    A unanimous pardon, a nonempty completely stale
    crowd carrying no certificates, and one peer who
    names a fallen approver but not the subject.
    Sequential stale-first: subject un-named and
    installable. Sequential fallen-first: subject
    named, every seating proposal inert. Batch,
    either order: subject named, every seating
    proposal inert. One approver un-named by the
    fallen peer keeps the post-merge active set
    nonempty for the install witness. -/
theorem pardon_install_order_sensitive
    {x : PardonForkState} {p : RehabProposal}
    (h : rehabOk (forkJudgeBase x.fork) p = true)
    (hcert : x.pardons = [p])
    (hnodup : x.fork.prevRoster.Nodup)
    {stale : List PardonState}
    (hstale : ∀ y ∈ stale, ∀ w,
      w ∈ y.base.culprits ↔ w ∈ x.fork.base.culprits)
    (hnocert : ∀ y ∈ stale, y.pardons = [])
    (hstale_ne : stale ≠ [])
    {fallen : PardonState} {w : Nat}
    (hw : w ∈ p.approvers)
    (hfallen : w ∈ fallen.base.culprits)
    (hfallen_subj : p.subject ∉ fallen.base.culprits)
    (hfallen_cert : fallen.pardons = [])
    (hwitness : ∃ v ∈ p.approvers,
      v ∉ fallen.base.culprits) :
    (p.subject ∉ (mergePardonForkSequential x p
        (stale ++ [fallen])).fork.base.culprits
      ∧ ∃ q : RecoveryProposal,
          q.newRoster = [p.subject]
          ∧ q.newThreshold = 1
          ∧ recoveryOk
              (forkJudgeBase
                (mergePardonForkSequential x p
                  (stale ++ [fallen])).fork)
              q = true
          ∧ resolveForkList
              (mergePardonForkSequential x p
                (stale ++ [fallen])).fork [q]
              = ⟨⟨[p.subject], 1,
                    (mergePardonForkSequential x p
                      (stale ++ [fallen])).fork.base.head,
                    (mergePardonForkSequential x p
                      (stale ++ [fallen])).fork.base.culprits,
                    (mergePardonForkSequential x p
                      (stale ++ [fallen])).fork.base.alarms
                      + 1⟩,
                  (mergePardonForkSequential x p
                    (stale ++ [fallen])).fork.epoch,
                  (mergePardonForkSequential x p
                    (stale ++ [fallen])).fork.prevRoster,
                  some q⟩)
    ∧ (p.subject ∈ (mergePardonForkSequential x p
          (fallen :: stale)).fork.base.culprits
        ∧ ∀ q : RecoveryProposal,
            p.subject ∈ q.newRoster →
            ¬ recoveryOk
                (forkJudgeBase
                  (mergePardonForkSequential x p
                    (fallen :: stale)).fork)
                q = true
            ∧ resolveForkList
                (mergePardonForkSequential x p
                  (fallen :: stale)).fork [q]
                = (mergePardonForkSequential x p
                    (fallen :: stale)).fork)
    ∧ (p.subject ∈ (mergePardonForkBatch x
          (stale ++ [fallen])).fork.base.culprits
        ∧ ∀ q : RecoveryProposal,
            p.subject ∈ q.newRoster →
            ¬ recoveryOk
                (forkJudgeBase
                  (mergePardonForkBatch x
                    (stale ++ [fallen])).fork)
                q = true
            ∧ resolveForkList
                (mergePardonForkBatch x
                  (stale ++ [fallen])).fork [q]
                = (mergePardonForkBatch x
                    (stale ++ [fallen])).fork)
    ∧ (p.subject ∈ (mergePardonForkBatch x
          (fallen :: stale)).fork.base.culprits
        ∧ ∀ q : RecoveryProposal,
            p.subject ∈ q.newRoster →
            ¬ recoveryOk
                (forkJudgeBase
                  (mergePardonForkBatch x
                    (fallen :: stale)).fork)
                q = true
            ∧ resolveForkList
                (mergePardonForkBatch x
                  (fallen :: stale)).fork [q]
                = (mergePardonForkBatch x
                    (fallen :: stale)).fork) := by
  have hsubj_pre : p.subject ∈ x.fork.base.culprits :=
    (rehabOk_iff.mp h).1
  -- Phase 105's naming verdicts, on the judge base.
  have horder := pardon_order_sensitive h hstale
    hnocert hstale_ne hw hfallen hfallen_subj
    hfallen_cert
  -- Sequential stale-first: the surviving approver
  -- witness is named by nobody after the fold, so
  -- the active set is nonempty and Phase 106's
  -- install witness applies.
  obtain ⟨v, hv_app, hv_fallen⟩ := hwitness
  have hv_active : v ∈ activeSigners
      x.fork.prevRoster x.fork.base.culprits :=
    (rehabOk_iff.mp h).2.2.1 v hv_app
  rw [mem_activeSigners] at hv_active
  have hv_unnamed : v ∉ (mergePardonForkSequential
      x p (stale ++ [fallen])).fork.base.culprits := by
    intro hv
    rcases mergePardonForkSequential_no_fabrication
        hv with hv' | ⟨y, hy, hv'⟩
    · -- Carrier culprits are a subset of the
      -- pre-pardon culprits.
      rw [sequentialPardonCarrier,
        stepPardon_of_ok h] at hv'
      exact hv_active.2
        (stepRehab_culprits_subset (forkJudgeBase x.fork) p v hv')
    · rw [List.mem_append] at hy
      rcases hy with hy | hy
      · exact hv_active.2 ((hstale y hy v).mp hv')
      · rw [List.mem_singleton] at hy
        subst hy
        exact hv_fallen hv'
  have hactive : 0 < (activeSigners
      (mergePardonForkSequential x p
        (stale ++ [fallen])).fork.prevRoster
      (mergePardonForkSequential x p
        (stale ++ [fallen])).fork.base.culprits).length :=
    List.length_pos_of_mem
      (mem_activeSigners.mpr
        ⟨hv_active.1, hv_unnamed⟩)
  -- Batch verdicts, both orders, from Phase 106.
  have hbatch : ∀ peers : List PardonState,
      fallen ∈ peers →
      (∀ y ∈ peers, y.pardons = []) →
      p.subject ∈ (mergePardonForkBatch x
          peers).fork.base.culprits
      ∧ ∀ q : RecoveryProposal,
          p.subject ∈ q.newRoster →
          ¬ recoveryOk
              (forkJudgeBase
                (mergePardonForkBatch x peers).fork)
              q = true
          ∧ resolveForkList
              (mergePardonForkBatch x peers).fork [q]
              = (mergePardonForkBatch x peers).fork :=
    fun peers hmem hnc =>
      batch_blocked_pardon_does_not_install hcert hnc
        hw hmem hfallen (Or.inl hsubj_pre)
  refine ⟨⟨horder.1,
      singleton_roster_installable_of_unnamed
        horder.1 hnodup hactive⟩,
    ⟨horder.2.1,
      fun q hq =>
        fork_named_id_uninstallable horder.2.1 hq⟩,
    hbatch _ (by simp) (fun y hy => by
      rw [List.mem_append] at hy
      rcases hy with hy | hy
      · exact hnocert y hy
      · rw [List.mem_singleton] at hy
        subst hy
        exact hfallen_cert),
    hbatch _ List.mem_cons_self (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hfallen_cert
      · exact hnocert y hy)⟩

/-- Concrete instance: roster and previous roster
    `[4, 5, 6, 7]`, culprits `[1, 2, 3]`, unanimous
    pardon of 1 (Phases 101-106's shape), stale peer
    still naming `[1, 2, 3]`, fallen peer naming
    `[2, 3, 4]`. Sequential stale-first ends naming
    `[2, 3, 4]` — 1 un-named, and the singleton
    proposal seating 1 (approvers `[5, 6, 7]`, the
    surviving active set) installs roster `[1]`.
    Sequential fallen-first ends naming
    `[2, 3, 4, 1]` and that proposal is inert.
    Batch either order keeps 1 named and the
    proposal inert. Checked by `decide`. -/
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
    let p : RehabProposal := ⟨1, [4, 5, 6, 7]⟩
    let q : RecoveryProposal := ⟨[1], 1, [5, 6, 7]⟩
    (mergePardonForkSequential x p
        [stale, fallen]).fork.base.culprits
      = [2, 3, 4]
    ∧ resolveForkList
        (mergePardonForkSequential x p
          [stale, fallen]).fork [q]
      = ⟨⟨[1], 1, treeHeadOf [20, 10], [2, 3, 4], 1⟩,
          1, [4, 5, 6, 7], some q⟩
    ∧ (mergePardonForkSequential x p
        [fallen, stale]).fork.base.culprits
      = [2, 3, 4, 1]
    ∧ resolveForkList
        (mergePardonForkSequential x p
          [fallen, stale]).fork [q]
      = (mergePardonForkSequential x p
          [fallen, stale]).fork
    ∧ 1 ∈ (mergePardonForkBatch x
        [stale, fallen]).fork.base.culprits
    ∧ resolveForkList
        (mergePardonForkBatch x [stale, fallen]).fork
        [q]
      = (mergePardonForkBatch x [stale, fallen]).fork
    ∧ 1 ∈ (mergePardonForkBatch x
        [fallen, stale]).fork.base.culprits
    ∧ resolveForkList
        (mergePardonForkBatch x [fallen, stale]).fork
        [q]
      = (mergePardonForkBatch x [fallen, stale]).fork := by
  decide
