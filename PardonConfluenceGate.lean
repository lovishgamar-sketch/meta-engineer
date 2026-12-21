import PardonClosureGate

/-! Phase 111: Pardon confluence gate — closure as an
operator, and it does not depend on who spoke first.

Phase 108 proved two diverged nodes name the same ids
after one reconciliation, whichever side initiates.
Phase 110 proved iterated self-reconciliation reaches
a naming fixed point within the distinct-culprit
bound. Neither gave a closure *operator* a deployment
can call, nor proved that closing after reconciliation
is independent of the initiator: the two reconciled
states keep different roster fields verbatim and their
culprit lists may differ in order and duplicates, so
"same naming now" does not by itself say "same naming
at closure".

`pardonClosure x` iterates self-reconciliation
exactly the initial distinct-culprit count of times —
the Phase 110 bound, used as fuel, no search. What is
proved:

* `pardonClosure_fixed`: the closure really is closed
  — one more round names exactly the same ids. The
  fixed point Phase 110 finds at some round `n` within
  the bound is still the naming at the bound itself,
  because a fixed point stays fixed.
* `pardonClosure_no_live_pardon`: at closure no
  carried certificate valid against the closed culprits
  pardons a named id — closure is exactly "no live
  pardon", not merely "fuel ran out".
* `pardonClosure_subset_initial`: closure fabricates
  nobody; everyone named at closure was named at the
  start.
* `pardonClosure_idempotent_mem`: closing an already
  closed state changes naming not at all, so running
  closure twice (or on a peer that already closed) is
  harmless.
* Headline (`pardon_closure_confluent`): with a shared
  previous (judge) roster, closing after reconciling
  `x` with `y` names exactly who closing after
  reconciling `y` with `x` names. The engine of the
  proof is `reconcileIter_mem_eq_of_equiv`: states that
  agree on judge roster, on who is named, and on which
  certificates they carry name the same ids after any
  number of rounds — order, duplicates and the roster
  fields each side kept verbatim cannot leak into the
  verdict. Fuel also agrees, because the distinct
  count depends only on who is named
  (`distinctIds_length_eq_of_mem_eq`).
* Concrete instance (`pardon_closure_cascade_example`):
  Phase 110's tight cascade closes to naming nobody,
  while one round still names `[1, 4]` — closure is
  doing real work, checked by `decide`.

Honest scope: confluence is about *naming* (culprit
membership), not whole-state equality — each side
keeps its own roster fields, alarms and list order.
It assumes a shared judge roster, as Phase 108 did,
and batch reconciliation, not a gossip schedule;
certificates a node never receives cannot pardon
anybody there. Installation of a roster stays Phase
89's step. Modelled ids, signature binding, Sybil
resistance and gossip delivery remain TCB/deployment
items. Certificate existence is not liveness. No
claim beyond what is proved here.
-/

/-- Reconciliation carries exactly the certificates
    either side carries: none fabricated, none
    dropped. Phase 108 proved each side's survive;
    this is the exact converse. -/
theorem mem_reconcilePardonFork_pardons
    {x y : PardonForkState} {p : RehabProposal} :
    p ∈ (reconcilePardonFork x y).pardons
      ↔ p ∈ x.pardons ∨ p ∈ y.pardons := by
  show p ∈ batchPardons (pardonForkCarrier x)
      [pardonForkCarrier y] ↔ _
  rw [mem_batchPardons]
  constructor
  · rintro (h | ⟨z, hz, h⟩)
    · exact Or.inl h
    · rw [List.mem_singleton] at hz
      subst hz
      exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨pardonForkCarrier y,
        List.mem_cons_self, h⟩

/-- The distinct count depends only on who is named,
    not on order or duplicates: lists naming the same
    ids have the same number of distinct ids. So two
    converged nodes also agree on closure fuel. -/
theorem distinctIds_length_eq_of_mem_eq
    {l₁ l₂ : List Nat}
    (h : ∀ w : Nat, w ∈ l₁ ↔ w ∈ l₂) :
    (distinctIds l₁).length
      = (distinctIds l₂).length := by
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset
      (nodup_distinctIds l₁)
    intro a ha
    rw [mem_distinctIds] at ha ⊢
    exact (h a).mp ha
  · apply List.Nodup.length_le_of_subset
      (nodup_distinctIds l₂)
    intro a ha
    rw [mem_distinctIds] at ha ⊢
    exact (h a).mpr ha

/-- Equivalent states stay equivalent under iteration:
    if two states share the judge roster, name the
    same ids and carry the same certificates, then
    after any number of self-reconcile rounds they
    still name the same ids. List order, duplicates
    and verbatim roster fields cannot leak into the
    naming verdict. -/
theorem reconcileIter_mem_eq_of_equiv
    {x y : PardonForkState}
    (hprev : x.fork.prevRoster = y.fork.prevRoster)
    (hculp : ∀ w : Nat,
      w ∈ x.fork.base.culprits
        ↔ w ∈ y.fork.base.culprits)
    (hpard : ∀ p : RehabProposal,
      p ∈ x.pardons ↔ p ∈ y.pardons)
    (n : Nat) {w : Nat} :
    w ∈ (reconcileIter n x).fork.base.culprits
      ↔ w ∈ (reconcileIter n y).fork.base.culprits := by
  have key : ∀ a b : PardonForkState,
      a.fork.prevRoster = b.fork.prevRoster
      → (∀ v : Nat, v ∈ a.fork.base.culprits
          ↔ v ∈ b.fork.base.culprits)
      → (∀ p : RehabProposal,
          p ∈ a.pardons ↔ p ∈ b.pardons)
      → ∀ v : Nat,
          v ∈ (reconcileSelf a).fork.base.culprits
            ↔ v ∈ (reconcileSelf
                b).fork.base.culprits := by
    intro a b hab hculp' hpard' v
    rw [mem_reconcileSelf_iff, mem_reconcileSelf_iff]
    constructor
    · rintro ⟨hv, hno⟩
      refine ⟨(hculp' v).mp hv, fun p hp hok =>
        hno p ((hpard' p).mpr hp) ?_⟩
      rw [hab,
        pardonCertOk_eq_of_culprits_mem_eq hculp']
      exact hok
    · rintro ⟨hv, hno⟩
      refine ⟨(hculp' v).mpr hv, fun p hp hok =>
        hno p ((hpard' p).mp hp) ?_⟩
      rw [← hab,
        pardonCertOk_eq_of_culprits_mem_eq
          (fun u => (hculp' u).symm)]
      exact hok
  have aux : ∀ m : Nat, ∀ v : Nat,
      v ∈ (reconcileIter m x).fork.base.culprits
        ↔ v ∈ (reconcileIter m
            y).fork.base.culprits := by
    intro m
    induction m with
    | zero => exact hculp
    | succ m ih =>
      intro v
      show v ∈ (reconcileSelf (reconcileIter m
          x)).fork.base.culprits
        ↔ v ∈ (reconcileSelf (reconcileIter m
            y)).fork.base.culprits
      refine key _ _ ?_ ih (fun p => ?_) v
      · rw [reconcileIter_prevRoster,
          reconcileIter_prevRoster]
        exact hprev
      · exact Iff.trans
          (mem_reconcileIter_pardons m)
          (Iff.trans (hpard p)
            (mem_reconcileIter_pardons m).symm)
  exact aux n w

/-- The closure operator: iterate self-reconciliation
    exactly the initial distinct-culprit count of
    times — Phase 110's bound used as fuel. No search
    for the fixed round is needed; by the bound, this
    many rounds always suffice. -/
def pardonClosure (x : PardonForkState) :
    PardonForkState :=
  reconcileIter
    (distinctIds x.fork.base.culprits).length x

/-- Closure fabricates nobody: everyone named at
    closure was named at the start. -/
theorem pardonClosure_subset_initial
    {x : PardonForkState} {w : Nat}
    (hw : w ∈ (pardonClosure
        x).fork.base.culprits) :
    w ∈ x.fork.base.culprits :=
  mem_reconcileIter_subset_initial hw

/-- The closure really is closed: one more round
    names exactly the same ids. Phase 110 finds a
    fixed round within the bound; a fixed point stays
    fixed, so the naming at the bound itself — which
    is what `pardonClosure` returns — is that fixed
    naming. -/
theorem pardonClosure_fixed (x : PardonForkState)
    {w : Nat} :
    w ∈ (reconcileSelf (pardonClosure
        x)).fork.base.culprits
      ↔ w ∈ (pardonClosure x).fork.base.culprits := by
  obtain ⟨n, hn, hfixed⟩ :=
    reconcileIter_reaches_fixed_point x
  have hstay : ∀ k : Nat, ∀ v : Nat,
      v ∈ (reconcileIter (n + k)
          x).fork.base.culprits
        ↔ v ∈ (reconcileIter n
            x).fork.base.culprits :=
    fun k v => reconcileIter_fixed_forever hfixed k
  have e1 : (distinctIds x.fork.base.culprits).length + 1
      = n + ((distinctIds x.fork.base.culprits).length
          - n + 1) := by omega
  have e2 : (distinctIds x.fork.base.culprits).length
      = n + ((distinctIds x.fork.base.culprits).length
          - n) := by omega
  show w ∈ (reconcileIter
        ((distinctIds x.fork.base.culprits).length
          + 1) x).fork.base.culprits
    ↔ w ∈ (reconcileIter
        (distinctIds x.fork.base.culprits).length
        x).fork.base.culprits
  rw [e1, e2]
  exact Iff.trans (hstay _ w) (hstay _ w).symm

/-- At closure there is no live pardon: no carried
    certificate valid against the closed culprits
    pardons a currently named id. Closure means the
    cascade is exhausted, not that fuel ran out. -/
theorem pardonClosure_no_live_pardon
    {x : PardonForkState} :
    ∀ p ∈ (pardonClosure x).pardons,
      pardonCertOk (pardonClosure x).fork.prevRoster
          (pardonClosure x).fork.base.culprits p
        = true
      → p.subject ∉ (pardonClosure
          x).fork.base.culprits :=
  reconcileSelf_fixed_iff_no_valid.mp
    (fun _w => pardonClosure_fixed x)

/-- Iterating a state that is already a naming fixed
    point never changes who is named, however many
    rounds run. -/
theorem reconcileIter_mem_eq_of_fixed
    {y : PardonForkState}
    (hfixed : ∀ w : Nat,
      w ∈ (reconcileSelf y).fork.base.culprits
        ↔ w ∈ y.fork.base.culprits)
    (k : Nat) {w : Nat} :
    w ∈ (reconcileIter k y).fork.base.culprits
      ↔ w ∈ y.fork.base.culprits := by
  have h := reconcileIter_fixed_forever
    (n := 0) (x := y) hfixed k (w := w)
  rw [Nat.zero_add] at h
  exact h

/-- Closure is idempotent for naming: closing an
    already closed state names exactly the same ids.
    Running closure twice, or on a peer that already
    closed, is harmless. -/
theorem pardonClosure_idempotent_mem
    (x : PardonForkState) {w : Nat} :
    w ∈ (pardonClosure (pardonClosure
        x)).fork.base.culprits
      ↔ w ∈ (pardonClosure x).fork.base.culprits :=
  reconcileIter_mem_eq_of_fixed
    (fun _v => pardonClosure_fixed x) _

/-- Headline: closure after reconciliation does not
    depend on who initiated it. With a shared judge
    roster, closing `reconcile x y` and closing
    `reconcile y x` name exactly the same ids — even
    though each side kept its own roster fields
    verbatim and the culprit lists may differ in order
    and duplicates. Convergence (Phase 108) plus
    closure (Phase 110) is confluent, not
    first-speaker-wins. -/
theorem pardon_closure_confluent
    {x y : PardonForkState}
    (hprev : x.fork.prevRoster = y.fork.prevRoster)
    {w : Nat} :
    w ∈ (pardonClosure (reconcilePardonFork x
        y)).fork.base.culprits
      ↔ w ∈ (pardonClosure (reconcilePardonFork y
          x)).fork.base.culprits := by
  have hxy := reconcilePardonFork_preserves x y
  have hyx := reconcilePardonFork_preserves y x
  have hprev' : (reconcilePardonFork x
        y).fork.prevRoster
      = (reconcilePardonFork y x).fork.prevRoster := by
    rw [hxy.2.2.2.2.1, hyx.2.2.2.2.1]
    exact hprev
  have hculp : ∀ v : Nat,
      v ∈ (reconcilePardonFork x
          y).fork.base.culprits
        ↔ v ∈ (reconcilePardonFork y
            x).fork.base.culprits :=
    fun v => reconcile_comm_mem hprev
  have hpard : ∀ p : RehabProposal,
      p ∈ (reconcilePardonFork x y).pardons
        ↔ p ∈ (reconcilePardonFork y x).pardons :=
    fun p => by
      rw [mem_reconcilePardonFork_pardons,
        mem_reconcilePardonFork_pardons]
      exact ⟨Or.symm, Or.symm⟩
  have hfuel : (distinctIds (reconcilePardonFork x
        y).fork.base.culprits).length
      = (distinctIds (reconcilePardonFork y
          x).fork.base.culprits).length :=
    distinctIds_length_eq_of_mem_eq hculp
  unfold pardonClosure
  rw [hfuel]
  exact reconcileIter_mem_eq_of_equiv
    hprev' hculp hpard _

/-- Concrete instance: Phase 110's tight cascade —
    culprits `[1, 4, 8]`, pardons clearing one id per
    round — closes to naming nobody, while a single
    round still names `[1, 4]`. Closure does real
    work beyond one exchange. Checked by `decide`. -/
theorem pardon_closure_cascade_example :
    ∃ x : PardonForkState,
      (reconcileIter 1 x).fork.base.culprits
          = [1, 4]
      ∧ (pardonClosure x).fork.base.culprits
          = [] := by
  refine ⟨⟨⟨⟨[4, 5, 6, 7, 8], 3, treeHeadOf [20, 10],
      [1, 4, 8], 0⟩, 1, [4, 5, 6, 7, 8], none⟩,
      [⟨8, [5, 6, 7]⟩, ⟨4, [5, 6, 7, 8]⟩,
       ⟨1, [4, 5, 6, 7, 8]⟩]⟩, ?_⟩
  decide
