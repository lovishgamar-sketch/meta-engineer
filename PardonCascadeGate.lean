import PardonReconcileGate

/-! Phase 109: Pardon cascade gate — one reconcile
round is not closure; iterated reconciliation shrinks
naming monotonically and can cascade.

Phase 108 proved two diverged nodes converge
fail-closed in one batch exchange. It did not prove
the converged verdict is a fixed point, and in fact
it need not be: a certificate is valid only when its
approvers are exactly the active set (Phase 101's
rule), so clearing a named approver in round one
enlarges the active set and can make a second
certificate — invalid against the original union —
valid in round two. This phase pins down iteration.

`reconcileSelf x` reconciles a node with itself
(Phase 108 with `y := x`): after a pair has converged,
both sides name the same ids and carry the same
certificates, so a further exchange is this step.
`reconcileIter n x` iterates it `n` times.

What is proved:

* Exactness (`mem_reconcileSelf_iff`): after a
  self-reconcile, `w` is named iff `w` was named and
  no certificate the node carries, valid against its
  own culprits on the previous roster, pardons `w`.
* Monotonicity (`reconcileSelf_subset`,
  `mem_reconcileIter_succ_subset`,
  `mem_reconcileIter_subset_initial`): iteration
  never fabricates a culprit — each round names a
  subset of the previous round, hence of the start.
  Naming can only shrink; it never oscillates back.
* Stability (`reconcileIter_stable_of_no_valid`):
  if no carried certificate valid against the
  current culprits pardons a currently named id,
  the next round changes naming not at all. A
  converged verdict with no live pardon is a fixed
  point; one with a live pardon is not closure.
* Headline (`pardon_cascade_exists`): the cascade
  is real, not hypothetical. Culprits `[1, 4]` on
  previous roster `[4, 5, 6, 7]`, carrying a pardon
  of 4 by `[5, 6, 7]` and a pardon of 1 by
  `[4, 5, 6, 7]`: round one clears 4 only (1's
  approvers are not yet the active set), round two
  clears 1. One exchange would have left 1 named
  and un-installable; iteration seats nobody by
  itself but un-names in dependency order.
  Checked by `decide`.

Honest scope: iteration here is repeated batch
self-reconciliation of one node's carrier, not a
gossip schedule, and no termination bound is proved
— monotonicity over a finite initial culprit list
bounds distinct names informally, but the formal
claim is subset-only, plus the stability condition.
Roster installation stays Phase 89's step. Modelled
ids, signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items. Certificate
existence is not liveness. No claim beyond what is
proved here.
-/

/-- Reconcile a node with itself: re-judge every
    carried certificate against its own culprits.
    This is the step a converged pair repeats. -/
def reconcileSelf (x : PardonForkState) :
    PardonForkState :=
  reconcilePardonFork x x

/-- Iterate self-reconciliation `n` times. -/
def reconcileIter : Nat → PardonForkState →
    PardonForkState
  | 0, x => x
  | n + 1, x => reconcileSelf (reconcileIter n x)

/-- Exactness: `w` survives a self-reconcile iff `w`
    was named and no carried certificate valid
    against the node's own culprits pardons `w`. -/
theorem mem_reconcileSelf_iff
    {x : PardonForkState} {w : Nat} :
    w ∈ (reconcileSelf x).fork.base.culprits
      ↔ w ∈ x.fork.base.culprits
        ∧ ∀ p ∈ x.pardons,
            pardonCertOk x.fork.prevRoster
                x.fork.base.culprits p = true
            → w ≠ p.subject := by
  have hunion : ∀ a : Nat,
      a ∈ batchUnion (pardonForkCarrier x)
          [pardonForkCarrier x]
        ↔ a ∈ x.fork.base.culprits := by
    intro a
    rw [mem_batchUnion]
    constructor
    · rintro (ha | ⟨z, hz, ha⟩)
      · exact ha
      · rw [List.mem_singleton] at hz
        subst hz
        exact ha
    · exact fun ha => Or.inl ha
  rw [reconcileSelf, mem_reconcilePardonFork_culprits]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨hw.elim id id, fun p hp hok =>
      hno p (Or.inl hp) ?_⟩
    rwa [pardonCertOk_eq_of_culprits_mem_eq hunion]
  · rintro ⟨hw, hno⟩
    refine ⟨Or.inl hw, fun p hp hok =>
      hno p (hp.elim id id) ?_⟩
    rwa [pardonCertOk_eq_of_culprits_mem_eq hunion]
      at hok

/-- Nobody is fabricated by a self-reconcile. -/
theorem reconcileSelf_subset
    {x : PardonForkState} {w : Nat}
    (hw : w ∈ (reconcileSelf x).fork.base.culprits) :
    w ∈ x.fork.base.culprits :=
  (mem_reconcileSelf_iff.mp hw).1

/-- A self-reconcile preserves roster, threshold,
    head, epoch, previous roster and adopted
    proposal verbatim; alarms never drop; every
    carried certificate survives. -/
theorem reconcileSelf_preserves (x : PardonForkState) :
    (reconcileSelf x).fork.base.roster
        = x.fork.base.roster
    ∧ (reconcileSelf x).fork.base.threshold
        = x.fork.base.threshold
    ∧ (reconcileSelf x).fork.base.head
        = x.fork.base.head
    ∧ (reconcileSelf x).fork.epoch = x.fork.epoch
    ∧ (reconcileSelf x).fork.prevRoster
        = x.fork.prevRoster
    ∧ (reconcileSelf x).fork.adopted = x.fork.adopted
    ∧ x.fork.base.alarms
        ≤ (reconcileSelf x).fork.base.alarms
    ∧ ∀ p ∈ x.pardons, p ∈ (reconcileSelf x).pardons := by
  have h := reconcilePardonFork_preserves x x
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1⟩

/-- Each iteration round names a subset of the
    previous round: naming never grows back. -/
theorem mem_reconcileIter_succ_subset
    {n : Nat} {x : PardonForkState} {w : Nat}
    (hw : w ∈ (reconcileIter (n + 1) x).fork.base.culprits) :
    w ∈ (reconcileIter n x).fork.base.culprits :=
  reconcileSelf_subset hw

/-- Every iterate names a subset of the start. -/
theorem mem_reconcileIter_subset_initial
    {n : Nat} {x : PardonForkState} {w : Nat}
    (hw : w ∈ (reconcileIter n x).fork.base.culprits) :
    w ∈ x.fork.base.culprits := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    exact ih (mem_reconcileIter_succ_subset hw)

/-- Stability: if no carried certificate valid
    against the current culprits pardons a currently
    named id, the next round is a fixed point for
    naming. Closure is exactly "no live pardon". -/
theorem reconcileIter_stable_of_no_valid
    {n : Nat} {x : PardonForkState}
    (hno : ∀ p ∈ (reconcileIter n x).pardons,
        pardonCertOk (reconcileIter n x).fork.prevRoster
            (reconcileIter n x).fork.base.culprits p
          = true
        → p.subject ∉ (reconcileIter n x).fork.base.culprits)
    {w : Nat} :
    w ∈ (reconcileIter (n + 1) x).fork.base.culprits
      ↔ w ∈ (reconcileIter n x).fork.base.culprits := by
  show w ∈ (reconcileSelf (reconcileIter n
      x)).fork.base.culprits ↔ _
  rw [mem_reconcileSelf_iff]
  constructor
  · exact fun h => h.1
  · intro hw
    refine ⟨hw, fun p hp hok hweq => ?_⟩
    exact hno p hp hok (hweq ▸ hw)

/-- Headline: the cascade is real. One round clears
    the named approver 4 but leaves 1 named, because
    1's pardon lists 4 among its approvers and 4 is
    not active until cleared; the second round then
    clears 1. A single exchange is not closure.
    Checked by `decide`. -/
theorem pardon_cascade_exists :
    ∃ x : PardonForkState,
      x.fork.base.culprits = [1, 4]
      ∧ (reconcileIter 1 x).fork.base.culprits = [1]
      ∧ (reconcileIter 2 x).fork.base.culprits = []
      ∧ 1 ∈ (reconcileIter 1 x).fork.base.culprits
      ∧ 1 ∉ (reconcileIter 2 x).fork.base.culprits := by
  refine ⟨⟨⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
      [1, 4], 0⟩, 1, [4, 5, 6, 7], none⟩,
      [⟨4, [5, 6, 7]⟩, ⟨1, [4, 5, 6, 7]⟩]⟩, ?_⟩
  decide
