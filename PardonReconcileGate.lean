import PardonSequentialInstallGate

/-! Phase 108: Pardon reconcile gate — two nodes that
diverged by arrival order converge again, fail-closed.

Phase 107 proved sequential pardon judgement is
order-sensitive as an install verdict: stale-first can
seat the pardoned subject, fallen-first cannot. That
leaves the obvious deployment question: when the two
diverged nodes later exchange state, do they converge,
and to which verdict? This phase answers it for the
batch reconciliation step.

`reconcilePardonFork x y` batch-merges `x`'s carrier
with `y`'s carrier (Phase 106's `mergePardonForkBatch`
with the single peer `pardonForkCarrier y`): culprits,
alarms and certificates are re-judged against the total
union, while `x`'s roster, threshold, head, epoch,
previous roster and adopted proposal are kept verbatim.

What is proved:

* Exactness (`mem_reconcilePardonFork_culprits`): after
  reconciliation, `w` is named iff `w` was named by `x`
  or by `y`, minus subjects of certificates either side
  carries that are valid against the total union.
  Nobody is fabricated and nobody silently disappears.
* Convergence of naming (`reconcile_comm_mem`): when
  both nodes share the previous roster (the judge
  roster), who is named after reconciliation does not
  depend on who initiates it — `reconcile x y` and
  `reconcile y x` name exactly the same ids, even
  though each keeps its own roster fields verbatim.
* Headline (`reconcile_blocked_pardon_uninstallable`):
  if both nodes carry the same single pardon `p`, some
  approver of `p` is named by either node, and the
  subject is named by either node, then reconciliation
  in *either* direction keeps the subject named, so
  every proposal seating them is invalid and inert.
  The stale-first node's installable verdict does not
  survive contact with the fallen-first node's state:
  convergence is to the fail-closed verdict, not to
  whichever node speaks first.
* The dual (`reconcile_valid_pardon_unnames`): a pardon
  carried by either side that is still valid against
  the total union un-names its subject after
  reconciliation in either direction, so convergence
  does not resurrect culprits a valid pardon cleared.

Honest scope: both nodes must share the previous
roster for the either-direction claims (that roster is
the judge roster by Phase 106's design); each node
carries the same single certificate in the headline;
reconciliation is one batch exchange of carriers, not
a gossip schedule, and it never rotates the roster
itself — installation stays Phase 89's step, and a
roster already installed on the stale-first node
before reconciliation is not undone here. Modelled
ids, signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items. Certificate
existence is not liveness. No claim beyond what is
proved here.
-/

/-- Reconcile two pardon-carrying fork states: batch-
    merge `x`'s carrier with `y`'s carrier as the sole
    peer, re-judging every certificate against the
    total union. `x`'s roster fields are kept verbatim;
    only culprits, alarms and certificates move. -/
def reconcilePardonFork (x y : PardonForkState) :
    PardonForkState :=
  mergePardonForkBatch x [pardonForkCarrier y]

/-- Exactness: `w` is named after reconciliation iff
    `x` or `y` named `w`, and no certificate carried
    by either side that is valid against the total
    union pardons `w`. -/
theorem mem_reconcilePardonFork_culprits
    {x y : PardonForkState} {w : Nat} :
    w ∈ (reconcilePardonFork x y).fork.base.culprits
      ↔ (w ∈ x.fork.base.culprits
          ∨ w ∈ y.fork.base.culprits)
        ∧ ∀ p : RehabProposal,
            (p ∈ x.pardons ∨ p ∈ y.pardons)
            → pardonCertOk x.fork.prevRoster
                (batchUnion (pardonForkCarrier x)
                  [pardonForkCarrier y]) p = true
            → w ≠ p.subject := by
  rw [reconcilePardonFork,
    mem_mergePardonForkBatch_culprits]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨?_, fun p hp hok =>
      hno p ?_ hok⟩
    · rcases hw with hw | ⟨z, hz, hw⟩
      · exact Or.inl hw
      · rw [List.mem_singleton] at hz
        subst hz
        exact Or.inr hw
    · rw [mem_batchPardons]
      rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr ⟨pardonForkCarrier y,
          List.mem_cons_self, hp⟩
  · rintro ⟨hw, hno⟩
    refine ⟨?_, fun p hp hok => hno p ?_ hok⟩
    · rcases hw with hw | hw
      · exact Or.inl hw
      · exact Or.inr ⟨pardonForkCarrier y,
          List.mem_cons_self, hw⟩
    · rw [mem_batchPardons] at hp
      rcases hp with hp | ⟨z, hz, hp⟩
      · exact Or.inl hp
      · rw [List.mem_singleton] at hz
        subst hz
        exact Or.inr hp

/-- Nobody is fabricated by reconciliation: every
    culprit afterwards was named by one side or the
    other. -/
theorem reconcilePardonFork_no_fabrication
    {x y : PardonForkState} {w : Nat}
    (hw : w ∈ (reconcilePardonFork x
        y).fork.base.culprits) :
    w ∈ x.fork.base.culprits
      ∨ w ∈ y.fork.base.culprits :=
  (mem_reconcilePardonFork_culprits.mp hw).1

/-- Reconciliation preserves the initiator's roster,
    threshold, head, epoch, previous roster and adopted
    proposal verbatim; alarms are at least either
    side's; every certificate either side carries
    survives. -/
theorem reconcilePardonFork_preserves
    (x y : PardonForkState) :
    (reconcilePardonFork x y).fork.base.roster
        = x.fork.base.roster
    ∧ (reconcilePardonFork x y).fork.base.threshold
        = x.fork.base.threshold
    ∧ (reconcilePardonFork x y).fork.base.head
        = x.fork.base.head
    ∧ (reconcilePardonFork x y).fork.epoch
        = x.fork.epoch
    ∧ (reconcilePardonFork x y).fork.prevRoster
        = x.fork.prevRoster
    ∧ (reconcilePardonFork x y).fork.adopted
        = x.fork.adopted
    ∧ x.fork.base.alarms
        ≤ (reconcilePardonFork x y).fork.base.alarms
    ∧ y.fork.base.alarms
        ≤ (reconcilePardonFork x y).fork.base.alarms
    ∧ (∀ p ∈ x.pardons,
        p ∈ (reconcilePardonFork x y).pardons)
    ∧ ∀ p ∈ y.pardons,
        p ∈ (reconcilePardonFork x y).pardons := by
  have h := mergePardonForkBatch_preserves x
    [pardonForkCarrier y]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1 (pardonForkCarrier y)
      List.mem_cons_self,
    h.2.2.2.2.2.2.2.2.2.1,
    fun p hp => h.2.2.2.2.2.2.2.2.2.2
      (pardonForkCarrier y) List.mem_cons_self p hp⟩

/-- Convergence of naming: with a shared previous
    (judge) roster, reconciliation names exactly the
    same ids whichever side initiates it. The roster
    fields each side keeps are its own; who is a
    culprit is not up for negotiation. -/
theorem reconcile_comm_mem
    {x y : PardonForkState}
    (hprev : x.fork.prevRoster = y.fork.prevRoster)
    {w : Nat} :
    w ∈ (reconcilePardonFork x y).fork.base.culprits
      ↔ w ∈ (reconcilePardonFork y
          x).fork.base.culprits := by
  rw [mem_reconcilePardonFork_culprits,
    mem_reconcilePardonFork_culprits]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨hw.symm, fun p hp hok => hno p hp.symm ?_⟩
    rwa [← hprev,
      pardonCertOk_eq_of_culprits_mem_eq
        (c1 := batchUnion (pardonForkCarrier y)
          [pardonForkCarrier x])
        (c2 := batchUnion (pardonForkCarrier x)
          [pardonForkCarrier y])
        (fun a => by
          rw [mem_batchUnion, mem_batchUnion]
          constructor
          · rintro (ha | ⟨z, hz, ha⟩)
            · exact Or.inr ⟨pardonForkCarrier y,
                List.mem_cons_self, ha⟩
            · rw [List.mem_singleton] at hz
              subst hz
              exact Or.inl ha
          · rintro (ha | ⟨z, hz, ha⟩)
            · exact Or.inr ⟨pardonForkCarrier x,
                List.mem_cons_self, ha⟩
            · rw [List.mem_singleton] at hz
              subst hz
              exact Or.inl ha)] at hok
  · rintro ⟨hw, hno⟩
    refine ⟨hw.symm, fun p hp hok => hno p hp.symm ?_⟩
    rwa [hprev,
      pardonCertOk_eq_of_culprits_mem_eq
        (c1 := batchUnion (pardonForkCarrier x)
          [pardonForkCarrier y])
        (c2 := batchUnion (pardonForkCarrier y)
          [pardonForkCarrier x])
        (fun a => by
          rw [mem_batchUnion, mem_batchUnion]
          constructor
          · rintro (ha | ⟨z, hz, ha⟩)
            · exact Or.inr ⟨pardonForkCarrier x,
                List.mem_cons_self, ha⟩
            · rw [List.mem_singleton] at hz
              subst hz
              exact Or.inl ha
          · rintro (ha | ⟨z, hz, ha⟩)
            · exact Or.inr ⟨pardonForkCarrier y,
                List.mem_cons_self, ha⟩
            · rw [List.mem_singleton] at hz
              subst hz
              exact Or.inl ha)] at hok

/-- Headline: convergence is fail-closed. Both nodes
    carry the same single pardon, share the judge
    roster, some approver is named by either node and
    the subject is named by either node — then
    reconciliation in either direction keeps the
    subject named, and every proposal seating them is
    invalid against the reconciled judge base and
    inert. A node that reached the installable verdict
    by arrival order (Phase 107) loses it on contact
    with a node that knows an approver has fallen. -/
theorem reconcile_blocked_pardon_uninstallable
    {x y : PardonForkState} {p : RehabProposal}
    (hx : x.pardons = [p]) (hy : y.pardons = [p])
    (hprev : x.fork.prevRoster = y.fork.prevRoster)
    {w : Nat} (hw : w ∈ p.approvers)
    (hfallen : w ∈ x.fork.base.culprits
      ∨ w ∈ y.fork.base.culprits)
    (hnamed : p.subject ∈ x.fork.base.culprits
      ∨ p.subject ∈ y.fork.base.culprits) :
    p.subject ∈ (reconcilePardonFork x
        y).fork.base.culprits
    ∧ p.subject ∈ (reconcilePardonFork y
        x).fork.base.culprits
    ∧ (∀ q : RecoveryProposal,
        p.subject ∈ q.newRoster
        → ¬ recoveryOk
            (forkJudgeBase
              (reconcilePardonFork x y).fork) q = true
          ∧ resolveForkList
              (reconcilePardonFork x y).fork [q]
              = (reconcilePardonFork x y).fork)
    ∧ ∀ q : RecoveryProposal,
        p.subject ∈ q.newRoster
        → ¬ recoveryOk
            (forkJudgeBase
              (reconcilePardonFork y x).fork) q = true
          ∧ resolveForkList
              (reconcilePardonFork y x).fork [q]
              = (reconcilePardonFork y x).fork := by
  have hstays : p.subject
      ∈ (reconcilePardonFork x y).fork.base.culprits := by
    rw [mem_reconcilePardonFork_culprits]
    refine ⟨hnamed, fun q hq hok hsub => ?_⟩
    have hqp : q = p := by
      rcases hq with hq | hq
      · rw [hx] at hq
        exact List.mem_singleton.mp hq
      · rw [hy] at hq
        exact List.mem_singleton.mp hq
    subst hqp
    exact pardonCertOk_invalid_of_approver_named hw
      (mem_batchUnion.mpr (by
        rcases hfallen with hf | hf
        · exact Or.inl hf
        · exact Or.inr ⟨pardonForkCarrier y,
            List.mem_cons_self, hf⟩)) hok
  have hstays' : p.subject
      ∈ (reconcilePardonFork y x).fork.base.culprits :=
    (reconcile_comm_mem hprev).mp hstays
  exact ⟨hstays, hstays',
    fun q hq => fork_named_id_uninstallable hstays hq,
    fun q hq => fork_named_id_uninstallable hstays' hq⟩

/-- The dual: a pardon carried by either side that is
    still valid against the total union un-names its
    subject after reconciliation in either direction.
    Convergence does not resurrect a culprit a valid
    pardon cleared. -/
theorem reconcile_valid_pardon_unnames
    {x y : PardonForkState} {p : RehabProposal}
    (hprev : x.fork.prevRoster = y.fork.prevRoster)
    (hcert : p ∈ x.pardons ∨ p ∈ y.pardons)
    (hok : pardonCertOk x.fork.prevRoster
      (batchUnion (pardonForkCarrier x)
        [pardonForkCarrier y]) p = true) :
    p.subject ∉ (reconcilePardonFork x
        y).fork.base.culprits
    ∧ p.subject ∉ (reconcilePardonFork y
        x).fork.base.culprits := by
  have hunnamed : p.subject
      ∉ (reconcilePardonFork x y).fork.base.culprits :=
    fun hmem =>
      (mem_reconcilePardonFork_culprits.mp hmem).2
        p hcert hok rfl
  exact ⟨hunnamed, fun hmem =>
    hunnamed ((reconcile_comm_mem hprev).mpr hmem)⟩

/-- Concrete instance, continuing Phase 107's shape:
    roster and previous roster `[4, 5, 6, 7]`,
    culprits `[1, 2, 3]`, unanimous pardon of 1, stale
    peer `[1, 2, 3]`, fallen peer `[2, 3, 4]`. The
    stale-first node ends naming `[2, 3, 4]` with 1
    installable; the fallen-first node ends naming
    `[2, 3, 4, 1]`. Reconciling the two diverged nodes
    in either direction names 1 again and the
    singleton proposal seating 1 is inert both ways —
    the installable verdict does not survive contact.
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
    let p : RehabProposal := ⟨1, [4, 5, 6, 7]⟩
    let q : RecoveryProposal := ⟨[1], 1, [5, 6, 7]⟩
    let a := mergePardonForkSequential x p
      [stale, fallen]
    let b := mergePardonForkSequential x p
      [fallen, stale]
    a.fork.base.culprits = [2, 3, 4]
    ∧ b.fork.base.culprits = [2, 3, 4, 1]
    ∧ 1 ∈ (reconcilePardonFork a
        b).fork.base.culprits
    ∧ 1 ∈ (reconcilePardonFork b
        a).fork.base.culprits
    ∧ resolveForkList (reconcilePardonFork a b).fork
        [q] = (reconcilePardonFork a b).fork
    ∧ resolveForkList (reconcilePardonFork b a).fork
        [q] = (reconcilePardonFork b a).fork := by
  decide
