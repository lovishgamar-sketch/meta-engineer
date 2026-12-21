import PardonConfluenceGate

/-! Phase 112: Pardon monotonicity gate — more
certificates help for one round, and can hurt at
closure.

Phase 111 gave a closure operator and proved it
confluent. A deployment will naturally assume
monotonicity: a node carrying *more* pardon
certificates should name *no more* ids at closure
than a node carrying fewer — gossip delivering an
extra certificate should never resurrect anybody.
This phase tests that assumption and finds it half
true, which is exactly why it had to be checked
instead of assumed.

What is proved:

* One round is monotone (`reconcileSelf_antitone_
  pardons`): from the same judge roster and the
  same naming, if every certificate `x` carries is
  also carried by `y`, then whoever `y` still names
  after one self-reconcile, `x` also still names.
  Judged against identical culprits, extra
  certificates can only clear more people.
* Closure is not monotone
  (`pardon_closure_not_monotone_pardons`): there
  are states with the *same fork* where `y` carries
  every certificate `x` carries plus one more —
  itself valid against the starting culprits — yet
  `x` closes naming `[3]` while `y` closes naming
  `[1]`. The mechanism is the exact active-set
  rule (Phase 101): a certificate is valid only
  when its approvers are *exactly* the active set.
  Culprits `[1, 2, 3]` on previous roster
  `[2, 3, 4, 5]`, pardons of 2 by `[4, 5]` and of
  1 by `[2, 4, 5]`: round one clears 2, the active
  set becomes `[2, 4, 5]`, round two clears 1.
  Add a pardon of 3 by `[4, 5]` and round one
  clears 2 *and* 3; the active set overshoots to
  `[2, 3, 4, 5]`, 1's approvers are no longer
  exactly the active set, and 1 stays named
  forever. The extra pardon is genuine; it blocks
  the cascade by succeeding too well. Checked by
  `decide`.
* What does survive is irrelevance of presentation
  (`pardonClosure_mem_eq_of_pardons_mem_eq`,
  `pardonClosure_add_duplicate_mem`): states
  agreeing on judge roster, naming and *which*
  certificates they carry — order and duplicates
  aside — close naming the same ids, and adding a
  duplicate of an already-carried certificate
  changes closure naming not at all. Gossip may
  reorder or repeat certificates freely; it may
  not assume a genuinely new certificate only
  helps.

Design consequence, stated plainly: under the
exact active-set rule, a pardon certificate is
valid for one specific active set, so a cascade
that clears an extra approver can strand a later
certificate permanently. A deployment that wants
1 cleared in the example must re-issue 1's pardon
against the new active set `[2, 3, 4, 5]`; no
amount of re-gossiping the old certificate helps.
Whether the rule should instead accept approver
*supersets* is a governance/design question this
phase does not decide — it proves the current
rule's consequence so the choice is made with
eyes open.

Honest scope: same fork / shared judge roster
assumed throughout, as in Phases 108–111; batch
self-reconciliation, not a gossip schedule.
Installation stays Phase 89's step. Modelled ids,
signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items. Certificate
existence is not liveness. No claim beyond what
is proved here.
-/

/-- One round is monotone in certificates: from the
    same judge roster and the same naming, a node
    carrying every certificate another carries (and
    possibly more) names a subset of the other's
    names after one self-reconcile. Extra
    certificates judged against identical culprits
    can only clear more people. -/
theorem reconcileSelf_antitone_pardons
    {x y : PardonForkState}
    (hprev : x.fork.prevRoster = y.fork.prevRoster)
    (hculp : ∀ w : Nat,
      w ∈ x.fork.base.culprits
        ↔ w ∈ y.fork.base.culprits)
    (hpard : ∀ p ∈ x.pardons, p ∈ y.pardons)
    {w : Nat}
    (hw : w ∈ (reconcileSelf y).fork.base.culprits) :
    w ∈ (reconcileSelf x).fork.base.culprits := by
  rw [mem_reconcileSelf_iff] at hw ⊢
  refine ⟨(hculp w).mpr hw.1, fun p hp hok => ?_⟩
  apply hw.2 p (hpard p hp)
  have hok' := hok
  rw [hprev,
    pardonCertOk_eq_of_culprits_mem_eq hculp] at hok'
  exact hok'

/-- Closure naming depends only on judge roster,
    who is named, and which certificates are
    carried — not on certificate order or
    duplicates. Two states agreeing on those three
    close naming exactly the same ids. -/
theorem pardonClosure_mem_eq_of_pardons_mem_eq
    {x y : PardonForkState}
    (hprev : x.fork.prevRoster = y.fork.prevRoster)
    (hculp : ∀ w : Nat,
      w ∈ x.fork.base.culprits
        ↔ w ∈ y.fork.base.culprits)
    (hpard : ∀ p : RehabProposal,
      p ∈ x.pardons ↔ p ∈ y.pardons)
    {w : Nat} :
    w ∈ (pardonClosure x).fork.base.culprits
      ↔ w ∈ (pardonClosure y).fork.base.culprits := by
  have hfuel : (distinctIds x.fork.base.culprits).length
      = (distinctIds y.fork.base.culprits).length :=
    distinctIds_length_eq_of_mem_eq hculp
  unfold pardonClosure
  rw [hfuel]
  exact reconcileIter_mem_eq_of_equiv
    hprev hculp hpard _

/-- Adding a duplicate of an already-carried
    certificate changes closure naming not at all:
    gossip repetition is harmless, even though a
    genuinely new certificate need not be. -/
theorem pardonClosure_add_duplicate_mem
    {x : PardonForkState} {p : RehabProposal}
    (hp : p ∈ x.pardons) {w : Nat} :
    w ∈ (pardonClosure
        ⟨x.fork, p :: x.pardons⟩).fork.base.culprits
      ↔ w ∈ (pardonClosure x).fork.base.culprits :=
  pardonClosure_mem_eq_of_pardons_mem_eq
    (x := ⟨x.fork, p :: x.pardons⟩) (y := x) rfl
    (fun _ => Iff.rfl)
    (fun q => by
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact hp
        · exact h
      · intro h
        exact List.mem_cons_of_mem p h)

/-- Headline: closure is not monotone in
    certificates. Same fork, `y` carries every
    certificate `x` carries plus one more that is
    itself valid against the starting culprits —
    yet `x` closes naming `[3]` (1 cleared by the
    cascade) while `y` closes naming `[1]` (the
    extra pardon cleared 3 in round one, the active
    set overshot 1's approver list, and 1's
    certificate can never validate again). More
    genuine pardons can leave more people named.
    Checked by `decide`. -/
theorem pardon_closure_not_monotone_pardons :
    ∃ x y : PardonForkState,
      x.fork = y.fork
      ∧ (∀ p ∈ x.pardons, p ∈ y.pardons)
      ∧ (∃ p ∈ y.pardons, p ∉ x.pardons
          ∧ pardonCertOk x.fork.prevRoster
              x.fork.base.culprits p = true)
      ∧ (pardonClosure x).fork.base.culprits = [3]
      ∧ (pardonClosure y).fork.base.culprits = [1]
      ∧ 1 ∉ (pardonClosure x).fork.base.culprits
      ∧ 1 ∈ (pardonClosure y).fork.base.culprits := by
  refine ⟨⟨⟨⟨[2, 3, 4, 5], 3, treeHeadOf [20, 10],
      [1, 2, 3], 0⟩, 1, [2, 3, 4, 5], none⟩,
      [⟨2, [4, 5]⟩, ⟨1, [2, 4, 5]⟩]⟩,
    ⟨⟨⟨[2, 3, 4, 5], 3, treeHeadOf [20, 10],
      [1, 2, 3], 0⟩, 1, [2, 3, 4, 5], none⟩,
      [⟨2, [4, 5]⟩, ⟨1, [2, 4, 5]⟩,
       ⟨3, [4, 5]⟩]⟩, ?_⟩
  decide
