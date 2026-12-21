import PardonEpidemicGate

/-! Phase 104: Batch pardon gate — many peers judged
at once, arrival order irrelevant.

Phase 103 folded `mergePardon` over a peer list in
arrival order: each merge re-validates certificates
against the union seen *so far*. That leaves one
question a deployment will ask: if the same peers
arrive in a different order, or all at once, is the
answer the same? Sequential re-validation judges a
certificate against a partial union, so order is at
least a thing one has to argue about.

This phase defines the one-shot version
(`mergePardonBatch`): take the union of everybody's
culprits first — carrier and every peer — collect
every certificate anybody carried, re-validate each
certificate once against that total union, and
remove exactly the subjects of the certificates that
validate. What is proved:

* Exactness (`mem_mergePardonBatch_culprits`): final
  culprit membership is "named by the carrier or by
  some peer, and not the subject of any certificate
  valid against the total union". Nobody fabricated
  (`mergePardonBatch_no_fabrication`), nobody removed
  except by a certificate valid against everybody's
  combined knowledge
  (`mergePardonBatch_keeps_unpardoned`), and a valid
  certificate's subject is out
  (`batch_pardon_survives`) whichever peer carried
  the certificate and whichever peer still names the
  subject.
* Arrival order does not matter
  (`mergePardonBatch_perm_mem`): permuting the peer
  list changes neither who is named nor (by the
  exact pardons equation) which certificates are
  carried, up to order. The total union and the
  certificate set are order-free, so the verdict is.
* Fail-closed against the whole room
  (`batch_pardon_invalid_of_approver_named`): if an
  approver of a certificate is named by the carrier
  or by *any* peer in the batch, the certificate
  does not validate in the batch — no arrival order
  can sneak it past the peer who knows the approver
  fell, because there is no "before that peer
  arrived" in a one-shot judgement. This is Phase
  102's proved limitation, strengthened from one
  peer to the entire batch at once.
* Compatibility: a one-peer batch names exactly who
  Phase 102's `mergePardon` names
  (`mergePardonBatch_singleton_mem`), roster /
  threshold / head are the carrier's verbatim,
  certificates accumulate exactly, and alarms are at
  least the carrier's and every peer's.
* Headline (`batch_pardon_survives_stale_peers`): a
  unanimous pardon judged in one batch against any
  number of completely stale peers keeps the subject
  un-named and every other culprit named — Phase
  103's crowd result without the fold.

Honest scope: batch and sequential (Phase 103)
judgement are *not* claimed equal in general — they
re-validate against different unions (total vs
prefix), and which one a deployment wants is a
policy choice; what is proved is that the batch
verdict is exact, order-free, and fail-closed
against the whole batch. Roster/threshold/head come
from the carrier, as in Phases 81/102, so batches
are for states of one deployment. Modelled ids,
signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items, as in Phases
82/85-103. Certificate existence is not liveness.
-/

/-- Membership in a folded culprit union: the initial
    list, or some list folded in. -/
theorem mem_foldl_unionCulprits
    {init : List Nat} {ls : List (List Nat)}
    {w : Nat} :
    w ∈ ls.foldl unionCulprits init
      ↔ w ∈ init ∨ ∃ l ∈ ls, w ∈ l := by
  induction ls generalizing init with
  | nil => simp
  | cons l ls ih =>
    rw [List.foldl_cons, ih, mem_unionCulprits]
    constructor
    · rintro ((hw | hw) | ⟨l', hl', hw⟩)
      · exact Or.inl hw
      · exact Or.inr ⟨l, List.mem_cons_self, hw⟩
      · exact Or.inr
          ⟨l', List.mem_cons_of_mem l hl', hw⟩
    · rintro (hw | ⟨l', hl', hw⟩)
      · exact Or.inl (Or.inl hw)
      · rcases List.mem_cons.mp hl' with rfl | hl''
        · exact Or.inl (Or.inr hw)
        · exact Or.inr ⟨l', hl'', hw⟩

/-- The total culprit union of a batch: the carrier's
    culprits folded together with every peer's. -/
def batchUnion (x : PardonState)
    (peers : List PardonState) : List Nat :=
  (peers.map (fun y => y.base.culprits)).foldl
    unionCulprits x.base.culprits

/-- Total-union membership is named-by-somebody:
    carrier or some peer, nobody else. -/
theorem mem_batchUnion {x : PardonState}
    {peers : List PardonState} {w : Nat} :
    w ∈ batchUnion x peers
      ↔ w ∈ x.base.culprits
        ∨ ∃ y ∈ peers, w ∈ y.base.culprits := by
  rw [batchUnion, mem_foldl_unionCulprits]
  constructor
  · rintro (hw | ⟨l, hl, hw⟩)
    · exact Or.inl hw
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      exact Or.inr ⟨y, hy, hw⟩
  · rintro (hw | ⟨y, hy, hw⟩)
    · exact Or.inl hw
    · exact Or.inr
        ⟨y.base.culprits,
          List.mem_map.mpr ⟨y, hy, rfl⟩, hw⟩

/-- Every certificate in the batch: the carrier's
    followed by every peer's, in peer order. -/
def batchPardons (x : PardonState)
    (peers : List PardonState) : List RehabProposal :=
  x.pardons
    ++ (peers.map PardonState.pardons).flatten

/-- Batch certificate membership is carried-by-
    somebody: carrier or some peer. -/
theorem mem_batchPardons {x : PardonState}
    {peers : List PardonState} {p : RehabProposal} :
    p ∈ batchPardons x peers
      ↔ p ∈ x.pardons
        ∨ ∃ y ∈ peers, p ∈ y.pardons := by
  rw [batchPardons, List.mem_append, List.mem_flatten]
  constructor
  · rintro (hp | ⟨l, hl, hp⟩)
    · exact Or.inl hp
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      exact Or.inr ⟨y, hy, hp⟩
  · rintro (hp | ⟨y, hy, hp⟩)
    · exact Or.inl hp
    · exact Or.inr
        ⟨y.pardons,
          List.mem_map.mpr ⟨y, hy, rfl⟩, hp⟩

/-- The batch alarm counter: the maximum over the
    carrier and every peer. -/
def batchAlarms (x : PardonState)
    (peers : List PardonState) : Nat :=
  peers.foldl (fun a y => max a y.base.alarms)
    x.base.alarms

theorem foldl_max_alarms_ge_init
    (peers : List PardonState) (a : Nat) :
    a ≤ peers.foldl (fun a y => max a y.base.alarms)
      a := by
  induction peers generalizing a with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    show a ≤ ys.foldl (fun a y => max a y.base.alarms)
      (max a y.base.alarms)
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_alarms_ge_peer
    {peers : List PardonState} {y : PardonState}
    (hy : y ∈ peers) (a : Nat) :
    y.base.alarms
      ≤ peers.foldl (fun a y => max a y.base.alarms)
        a := by
  induction peers generalizing a with
  | nil => simp at hy
  | cons z zs ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Nat.le_trans (Nat.le_max_right _ _)
        (foldl_max_alarms_ge_init zs _)
    · exact ih hy' _

/-- One-shot batch merge: carrier roster / threshold /
    head, total-union culprits minus subjects of
    certificates valid against that total union,
    maximum alarm counter, every certificate kept. -/
def mergePardonBatch (x : PardonState)
    (peers : List PardonState) : PardonState :=
  ⟨⟨x.base.roster, x.base.threshold, x.base.head,
      (batchUnion x peers).filter (fun w =>
        !(validPardonSubjects x.base.roster
            (batchUnion x peers)
            (batchPardons x peers)).contains w),
      batchAlarms x peers⟩,
    batchPardons x peers⟩

/-- Headline exactness: batch culprit membership is
    named-by-somebody minus subjects of certificates
    valid against the total union. -/
theorem mem_mergePardonBatch_culprits
    {x : PardonState} {peers : List PardonState}
    {w : Nat} :
    w ∈ (mergePardonBatch x peers).base.culprits
      ↔ (w ∈ x.base.culprits
          ∨ ∃ y ∈ peers, w ∈ y.base.culprits)
        ∧ ∀ p ∈ batchPardons x peers,
            pardonCertOk x.base.roster
              (batchUnion x peers) p = true
            → w ≠ p.subject := by
  show w ∈ (batchUnion x peers).filter _ ↔ _
  rw [List.mem_filter, mem_batchUnion]
  constructor
  · rintro ⟨hu, hnot⟩
    have hnotmem : w ∉ validPardonSubjects
        x.base.roster (batchUnion x peers)
        (batchPardons x peers) := by
      simpa [List.contains_eq_mem] using hnot
    refine ⟨hu, ?_⟩
    intro p hp hok hweq
    apply hnotmem
    rw [validPardonSubjects, List.mem_map]
    exact ⟨p, List.mem_filter.mpr ⟨hp, hok⟩,
      hweq.symm⟩
  · rintro ⟨hu, hno⟩
    refine ⟨hu, ?_⟩
    have hnotmem : w ∉ validPardonSubjects
        x.base.roster (batchUnion x peers)
        (batchPardons x peers) := by
      intro hm
      rw [validPardonSubjects, List.mem_map] at hm
      obtain ⟨p, hp, hpsubj⟩ := hm
      obtain ⟨hp_in, hp_ok⟩ := List.mem_filter.mp hp
      exact hno p hp_in hp_ok hpsubj.symm
    simp [List.contains_eq_mem, hnotmem]

/-- Nobody is fabricated by a batch: every final
    culprit was named by the carrier or some peer. -/
theorem mergePardonBatch_no_fabrication
    {x : PardonState} {peers : List PardonState}
    {w : Nat}
    (hw : w ∈ (mergePardonBatch x peers).base.culprits) :
    w ∈ x.base.culprits
      ∨ ∃ y ∈ peers, w ∈ y.base.culprits :=
  (mem_mergePardonBatch_culprits.mp hw).1

/-- A certificate valid against the total union keeps
    its subject out of the batch result, whichever
    peer carried it and whichever peer names the
    subject. -/
theorem batch_pardon_survives
    {x : PardonState} {peers : List PardonState}
    {p : RehabProposal}
    (hp : p ∈ batchPardons x peers)
    (hok : pardonCertOk x.base.roster
      (batchUnion x peers) p = true) :
    p.subject
      ∉ (mergePardonBatch x peers).base.culprits :=
  fun hw =>
    (mem_mergePardonBatch_culprits.mp hw).2 p hp hok
      rfl

/-- No valid certificate, no removal: anyone named by
    somebody who is not the subject of a certificate
    valid against the total union stays named. -/
theorem mergePardonBatch_keeps_unpardoned
    {x : PardonState} {peers : List PardonState}
    {w : Nat}
    (hw : w ∈ x.base.culprits
      ∨ ∃ y ∈ peers, w ∈ y.base.culprits)
    (hno : ∀ p ∈ batchPardons x peers,
      pardonCertOk x.base.roster
        (batchUnion x peers) p = true
      → w ≠ p.subject) :
    w ∈ (mergePardonBatch x peers).base.culprits :=
  mem_mergePardonBatch_culprits.mpr ⟨hw, hno⟩

/-- A batch keeps the carrier's roster, threshold and
    head verbatim, accumulates certificates exactly,
    and its alarm counter is at least the carrier's
    and every peer's: judging everybody at once
    cannot rotate the roster, weaken the threshold,
    move the head, drop a certificate, or silence an
    alarm. -/
theorem mergePardonBatch_preserves
    (x : PardonState) (peers : List PardonState) :
    (mergePardonBatch x peers).base.roster
        = x.base.roster
    ∧ (mergePardonBatch x peers).base.threshold
        = x.base.threshold
    ∧ (mergePardonBatch x peers).base.head
        = x.base.head
    ∧ (mergePardonBatch x peers).pardons
        = batchPardons x peers
    ∧ x.base.alarms
        ≤ (mergePardonBatch x peers).base.alarms
    ∧ ∀ y ∈ peers, y.base.alarms
        ≤ (mergePardonBatch x peers).base.alarms :=
  ⟨rfl, rfl, rfl, rfl,
    foldl_max_alarms_ge_init peers _,
    fun _y hy => foldl_max_alarms_ge_peer hy _⟩

/-- Arrival order does not matter: permuting the peer
    list changes neither who is named. The total
    union and the certificate set are order-free, so
    the one-shot verdict is too. -/
theorem mergePardonBatch_perm_mem
    {x : PardonState} {peers peers' : List PardonState}
    (hperm : List.Perm peers peers') {w : Nat} :
    w ∈ (mergePardonBatch x peers).base.culprits
      ↔ w ∈ (mergePardonBatch x peers').base.culprits := by
  have hunion : ∀ a, a ∈ batchUnion x peers
      ↔ a ∈ batchUnion x peers' := by
    intro a
    rw [mem_batchUnion, mem_batchUnion]
    constructor
    · rintro (ha | ⟨y, hy, ha⟩)
      · exact Or.inl ha
      · exact Or.inr
          ⟨y, hperm.mem_iff.mp hy, ha⟩
    · rintro (ha | ⟨y, hy, ha⟩)
      · exact Or.inl ha
      · exact Or.inr
          ⟨y, hperm.mem_iff.mpr hy, ha⟩
  have hcerts : ∀ p, p ∈ batchPardons x peers
      ↔ p ∈ batchPardons x peers' := by
    intro p
    rw [mem_batchPardons, mem_batchPardons]
    constructor
    · rintro (hp | ⟨y, hy, hp⟩)
      · exact Or.inl hp
      · exact Or.inr
          ⟨y, hperm.mem_iff.mp hy, hp⟩
    · rintro (hp | ⟨y, hy, hp⟩)
      · exact Or.inl hp
      · exact Or.inr
          ⟨y, hperm.mem_iff.mpr hy, hp⟩
  rw [mem_mergePardonBatch_culprits,
    mem_mergePardonBatch_culprits]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨(by rwa [← mem_batchUnion, hunion,
      mem_batchUnion] at hw), ?_⟩
    intro p hp hok
    apply hno p ((hcerts p).mpr hp)
    rwa [pardonCertOk_eq_of_culprits_mem_eq hunion]
  · rintro ⟨hw, hno⟩
    refine ⟨(by rwa [← mem_batchUnion,
      fun a => (hunion a).symm, mem_batchUnion]
      at hw), ?_⟩
    intro p hp hok
    apply hno p ((hcerts p).mp hp)
    rwa [pardonCertOk_eq_of_culprits_mem_eq
      (fun a => (hunion a).symm)]

/-- Fail-closed against the whole room: if an approver
    of a certificate is named by the carrier or by
    any peer in the batch, the certificate does not
    validate in the batch. No arrival order can sneak
    it past the peer who knows the approver fell. -/
theorem batch_pardon_invalid_of_approver_named
    {x : PardonState} {peers : List PardonState}
    {p : RehabProposal} {w : Nat}
    (hw : w ∈ p.approvers)
    (hnamed : w ∈ x.base.culprits
      ∨ ∃ y ∈ peers, w ∈ y.base.culprits) :
    pardonCertOk x.base.roster
      (batchUnion x peers) p ≠ true :=
  pardonCertOk_invalid_of_approver_named hw
    (mem_batchUnion.mpr hnamed)

/-- Compatibility: a one-peer batch names exactly who
    Phase 102's pairwise `mergePardon` names. The
    batch is the same judgement, generalised. -/
theorem mergePardonBatch_singleton_mem
    {x y : PardonState} {w : Nat} :
    w ∈ (mergePardonBatch x [y]).base.culprits
      ↔ w ∈ (mergePardon x y).base.culprits := by
  have hunion : ∀ a, a ∈ batchUnion x [y]
      ↔ a ∈ unionCulprits x.base.culprits
        y.base.culprits := by
    intro a
    rw [mem_batchUnion, mem_unionCulprits]
    simp
  have hcerts : ∀ p, p ∈ batchPardons x [y]
      ↔ p ∈ x.pardons ++ y.pardons := by
    intro p
    rw [mem_batchPardons, List.mem_append]
    simp
  rw [mem_mergePardonBatch_culprits,
    mem_mergePardon_culprits]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨(by rwa [← mem_batchUnion, hunion,
      mem_unionCulprits] at hw), ?_⟩
    intro p hp hok
    apply hno p ((hcerts p).mpr hp)
    rwa [pardonCertOk_eq_of_culprits_mem_eq hunion]
  · rintro ⟨hw, hno⟩
    refine ⟨(by rwa [← mem_unionCulprits,
      fun a => (hunion a).symm, mem_batchUnion]
      at hw), ?_⟩
    intro p hp hok
    apply hno p ((hcerts p).mp hp)
    rwa [pardonCertOk_eq_of_culprits_mem_eq
      (fun a => (hunion a).symm)]

/-- Headline: a unanimous pardon judged in one batch
    against any number of completely stale peers
    keeps the subject un-named and every other
    culprit named. Phase 103's crowd result, without
    the fold and without an arrival order. -/
theorem batch_pardon_survives_stale_peers
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true)
    {peers : List PardonState}
    (hstale : ∀ y ∈ peers, ∀ w,
      w ∈ y.base.culprits ↔ w ∈ st.culprits)
    (hnocert : ∀ y ∈ peers, y.pardons = []) :
    p.subject ∉ (mergePardonBatch
        (stepPardon ⟨st, []⟩ p) peers).base.culprits
    ∧ ∀ a ∈ st.culprits, a ≠ p.subject →
        a ∈ (mergePardonBatch
          (stepPardon ⟨st, []⟩ p) peers).base.culprits := by
  have hstep : stepPardon ⟨st, []⟩ p
      = ⟨stepRehab st p, [p]⟩ :=
    stepPardon_of_ok h
  rw [hstep]
  -- The only certificate in the batch is `p` itself.
  have honly : ∀ q ∈ batchPardons ⟨stepRehab st p, [p]⟩ peers,
      q = p := by
    intro q hq
    rcases mem_batchPardons.mp hq with hq | ⟨y, hy, hq⟩
    · simpa using hq
    · rw [hnocert y hy] at hq
      simp at hq
  constructor
  · intro hw
    -- Under the assumption the subject is back, some
    -- peer names it, so the total union has exactly
    -- the pre-pardon membership and `p` re-validates.
    have hunion : ∀ a, a ∈ batchUnion ⟨stepRehab st p, [p]⟩ peers
        ↔ a ∈ st.culprits := by
      intro a
      rw [mem_batchUnion]
      constructor
      · rintro (ha | ⟨y, hy, ha⟩)
        · exact stepRehab_culprits_subset st p a ha
        · exact (hstale y hy a).mp ha
      · intro ha
        by_cases hane : a = p.subject
        · subst hane
          rcases mergePardonBatch_no_fabrication hw
            with hw' | ⟨y, hy, hw'⟩
          · exact absurd hw' (rehab_subject_removed h)
          · exact Or.inr ⟨y, hy, hw'⟩
        · exact Or.inl
            ((rehab_removes_exactly_subject h a).mpr
              ⟨ha, hane⟩)
    have hcert : pardonCertOk (⟨stepRehab st p, [p]⟩ : PardonState).base.roster
        (batchUnion ⟨stepRehab st p, [p]⟩ peers) p = true := by
      show pardonCertOk (stepRehab st p).roster
          (batchUnion ⟨stepRehab st p, [p]⟩ peers)
          p = true
      rw [(stepRehab_preserves st p).1,
        pardonCertOk_eq_of_culprits_mem_eq hunion,
        ← rehabOk_eq_pardonCertOk]
      exact h
    exact batch_pardon_survives
      (mem_batchPardons.mpr (Or.inl (by simp)))
      hcert hw
  · intro a ha hane
    apply mergePardonBatch_keeps_unpardoned
    · exact Or.inl
        ((rehab_removes_exactly_subject h a).mpr
          ⟨ha, hane⟩)
    · intro q hq _hqok
      rw [honly q hq]
      exact hane

/-- Concrete instance: roster `[4, 5, 6, 7]`, culprits
    `[1, 2, 3]` (Phases 101-103's shape). A unanimous
    pardon of 1 judged in one batch against three
    stale peers leaves culprits at `[2, 3]`; adding
    a peer who knows approver 4 has fallen makes the
    certificate fail closed against the whole batch
    and 1 returns; a forged certificate missing
    approver 7 removes nobody. Checked by `decide`. -/
example :
    let st : UnifiedWitnessState :=
      ⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10], [1, 2, 3], 0⟩
    let carrier : PardonState :=
      stepPardon ⟨st, []⟩ ⟨1, [4, 5, 6, 7]⟩
    (mergePardonBatch carrier
        [⟨st, []⟩, ⟨st, []⟩, ⟨st, []⟩]).base.culprits
      = [2, 3]
    ∧ (mergePardonBatch carrier
        [⟨st, []⟩,
          ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
            [1, 2, 3, 4], 0⟩, []⟩]).base.culprits
      = [2, 3, 1, 4]
    ∧ (mergePardonBatch ⟨st, [⟨1, [4, 5, 6]⟩]⟩
        [⟨st, []⟩]).base.culprits = [1, 2, 3] := by
  decide
