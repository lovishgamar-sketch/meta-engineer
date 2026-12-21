import PardonBatchGate

/-! Phase 105: Pardon order gate — sequential judgement
is order-sensitive, batch judgement is not, and the
two really can disagree.

Phase 104 closed with an honest gap: batch judgement
(`mergePardonBatch`, every certificate re-validated
once against the total union) and sequential judgement
(`mergePardonAll`, Phase 103's fold, re-validating
against the union seen so far) were *not* claimed
equal, because they judge against different unions.
This phase settles whether that difference is real or
only hypothetical. It is real, and the mechanism is
exactly Phase 102's proved limitation arriving at
different times:

* A peer who knows an approver has fallen, but does
  not themselves name the subject, blocks the pardon
  in a batch no matter where they sit in the peer
  list (`batch_pardon_blocked_by_fallen_peer`): the
  certificate is judged against the total union,
  the fallen approver is in it, so it fails closed
  and the subject — named by some stale peer — stays
  named. This holds for *any* peer list containing
  such a peer and a peer naming the subject.
* The same peer arriving *last* in the sequential
  fold does not block anything
  (`sequential_pardon_before_fallen_peer`): the
  stale peers are merged first, the certificate
  re-validates against their union and removes the
  subject (Phase 103), and afterwards nobody in the
  room names the subject, so no later merge can
  resurrect them (`mergePardon_no_fabrication`).
  Sequential judgement pardons where batch refuses.
* The same peer arriving *first* in the sequential
  fold blocks the pardon
  (`sequential_fallen_peer_first_blocks`): once the
  fallen approver is named in the carrier, the
  certificate can never re-validate again, so every
  later stale peer's naming of the subject sticks.

Headline (`pardon_order_sensitive`): one carrier, one
stale crowd, one fallen-approver peer — sequential
judgement gives opposite answers for the two arrival
orders, batch judgement gives the fail-closed answer
for both. Which judgement a deployment wants is
therefore a real policy choice with proved
consequences, not a presentational one: batch is
order-free and fail-closed against the whole room;
sequential can pardon on yesterday's approver set if
the news of an approver's fall arrives after the
stale peers and does not itself re-name the subject.

Honest scope: the fallen peer must not name the
subject for the sequential-pardons direction (if they
do, they resurrect the subject themselves and both
judgements refuse — the concrete instance checks
that variant too), and peers carry no certificates
of their own, as in Phases 103-104's headlines.
Modelled ids, signature binding, Sybil resistance
and gossip delivery remain TCB/deployment items.
Certificate existence is not liveness.
-/

/-- The sequential fold splits over appended peer
    lists: merging with `ps` then `qs` is merging
    with `ps ++ qs`. -/
theorem mergePardonAll_append (x : PardonState)
    (ps qs : List PardonState) :
    mergePardonAll x (ps ++ qs)
      = mergePardonAll (mergePardonAll x ps) qs := by
  simp [mergePardonAll, List.foldl_append]

/-- Sequential judgement, fallen peer last: a
    unanimous pardon merged sequentially with any
    number of completely stale peers and then with a
    peer who does not name the subject leaves the
    subject un-named — whatever else that last peer
    knows, including that an approver has fallen.
    By the time the news arrives, nobody names the
    subject, and merges never fabricate a culprit. -/
theorem sequential_pardon_before_fallen_peer
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true)
    {stale : List PardonState}
    (hstale : ∀ y ∈ stale, ∀ w,
      w ∈ y.base.culprits ↔ w ∈ st.culprits)
    (hnocert : ∀ y ∈ stale, y.pardons = [])
    {fallen : PardonState}
    (hfallen : p.subject ∉ fallen.base.culprits) :
    p.subject ∉ (mergePardonAll
        (stepPardon ⟨st, []⟩ p)
        (stale ++ [fallen])).base.culprits := by
  rw [mergePardonAll_append]
  show p.subject ∉ (mergePardon
      (mergePardonAll (stepPardon ⟨st, []⟩ p) stale)
      fallen).base.culprits
  intro hw
  rcases mergePardon_no_fabrication hw with hw' | hw'
  · exact (pardon_survives_stale_peers h hstale
      hnocert).1 hw'
  · exact hfallen hw'

/-- Batch judgement, fallen peer anywhere: in any
    peer list where some peer still names the subject
    and some peer names one of the certificate's
    approvers, a batch keeps the subject named. The
    certificate is judged against the total union,
    the fallen approver is in it, so it fails closed
    — arrival order cannot sneak it past. Peers
    carry no certificates of their own. -/
theorem batch_pardon_blocked_by_fallen_peer
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true)
    {peers : List PardonState}
    (hnamed : ∃ y ∈ peers,
      p.subject ∈ y.base.culprits)
    {fallen : PardonState} {w : Nat}
    (hw : w ∈ p.approvers)
    (hfallen_mem : fallen ∈ peers)
    (hfallen : w ∈ fallen.base.culprits)
    (hnocert : ∀ y ∈ peers, y.pardons = []) :
    p.subject ∈ (mergePardonBatch
        (stepPardon ⟨st, []⟩ p) peers).base.culprits := by
  rw [stepPardon_of_ok h]
  apply mergePardonBatch_keeps_unpardoned
  · obtain ⟨y, hy, hsubj⟩ := hnamed
    exact Or.inr ⟨y, hy, hsubj⟩
  · intro q hq hok
    -- The only certificate in the batch is `p`.
    have hqp : q = p := by
      rcases mem_batchPardons.mp hq with hq | ⟨y, hy, hq⟩
      · simpa using hq
      · rw [hnocert y hy] at hq
        simp at hq
    subst hqp
    exact absurd hok
      (batch_pardon_invalid_of_approver_named hw
        (Or.inr ⟨fallen, hfallen_mem, hfallen⟩))

/-- Sequential judgement, fallen peer first: if the
    peer who names a fallen approver is merged before
    the stale crowd, the certificate can never
    re-validate again, so the subject ends named —
    provided the subject is named by that first peer
    or by at least one stale peer after it. Same
    peers as `sequential_pardon_before_fallen_peer`,
    opposite answer: the fold's verdict depends on
    arrival order. -/
theorem sequential_fallen_peer_first_blocks
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true)
    {stale : List PardonState}
    (hstale : ∀ y ∈ stale, ∀ w,
      w ∈ y.base.culprits ↔ w ∈ st.culprits)
    (hnocert : ∀ y ∈ stale, y.pardons = [])
    {fallen : PardonState} {w : Nat}
    (hw : w ∈ p.approvers)
    (hfallen : w ∈ fallen.base.culprits)
    (hfallen_cert : fallen.pardons = [])
    (horder : p.subject ∈ fallen.base.culprits
      ∨ stale ≠ []) :
    p.subject ∈ (mergePardonAll
        (stepPardon ⟨st, []⟩ p)
        (fallen :: stale)).base.culprits := by
  -- The fallen approver is not the subject: approvers
  -- were active (un-named) when the pardon was
  -- granted, the subject was named.
  have hsubj_st : p.subject ∈ st.culprits :=
    (rehabOk_iff.mp h).1
  have hw_not_st : w ∉ st.culprits :=
    (mem_activeSigners.mp
      ((rehabOk_iff.mp h).2.2.1 w hw)).2
  have hw_ne : w ≠ p.subject :=
    fun he => hw_not_st (he ▸ hsubj_st)
  -- Invariant over the stale tail: fallen approver
  -- named in the carrier, only certificate is `p`,
  -- and the subject is named in the carrier or by a
  -- peer still to come. Then the subject ends named
  -- and the approver stays named.
  have key : ∀ (s : PardonState)
      (ps : List PardonState),
      w ∈ s.base.culprits →
      s.pardons = [p] →
      (∀ y ∈ ps, y.pardons = []
        ∧ p.subject ∈ y.base.culprits) →
      (ps ≠ [] ∨ p.subject ∈ s.base.culprits) →
      p.subject ∈ (mergePardonAll s ps).base.culprits
      ∧ w ∈ (mergePardonAll s ps).base.culprits := by
    intro s ps
    induction ps generalizing s with
    | nil =>
      intro hw_s _ _ hsubj
      rcases hsubj with hne | hsubj
      · exact absurd rfl hne
      · exact ⟨hsubj, hw_s⟩
    | cons y ys ih =>
      intro hw_s hpardons hpeers _
      have hy := hpeers y (List.mem_cons_self)
      have hcerts : ∀ q ∈ s.pardons ++ y.pardons,
          q = p := by
        intro q hq
        rw [hpardons, hy.1] at hq
        simpa using hq
      have hsubj' : p.subject
          ∈ (mergePardon s y).base.culprits := by
        apply mergePardon_keeps_unpardoned (Or.inr hy.2)
        intro q hq hok
        rw [hcerts q hq] at hok
        exact absurd hok
          (pardonCertOk_invalid_of_approver_named hw
            (mem_unionCulprits.mpr (Or.inl hw_s)))
      have hw' : w ∈ (mergePardon s y).base.culprits := by
        apply mergePardon_keeps_unpardoned (Or.inl hw_s)
        intro q hq _
        rw [hcerts q hq]
        exact hw_ne
      exact ih (s := mergePardon s y) hw'
        (by rw [mergePardon_pardons, hpardons, hy.1];
            simp)
        (fun z hz =>
          hpeers z (List.mem_cons_of_mem y hz))
        (Or.inr hsubj')
  -- First merge: the fallen peer alone.
  show p.subject ∈ (mergePardonAll
      (mergePardon (stepPardon ⟨st, []⟩ p) fallen)
      stale).base.culprits
  have hcarrier : stepPardon ⟨st, []⟩ p
      = ⟨stepRehab st p, [p]⟩ := stepPardon_of_ok h
  have hcerts0 : ∀ q ∈ (stepPardon ⟨st, []⟩ p).pardons
        ++ fallen.pardons, q = p := by
    intro q hq
    rw [hcarrier, hfallen_cert] at hq
    simpa using hq
  have hw0 : w ∈ (mergePardon
      (stepPardon ⟨st, []⟩ p) fallen).base.culprits := by
    apply mergePardon_keeps_unpardoned (Or.inr hfallen)
    intro q hq _
    rw [hcerts0 q hq]
    exact hw_ne
  have hsubj0 : stale ≠ []
      ∨ p.subject ∈ (mergePardon
          (stepPardon ⟨st, []⟩ p) fallen).base.culprits := by
    rcases horder with hsubj | hne
    · refine Or.inr ?_
      apply mergePardon_keeps_unpardoned (Or.inr hsubj)
      intro q hq hok
      rw [hcerts0 q hq] at hok
      exact absurd hok
        (pardonCertOk_invalid_of_approver_named hw
          (mem_unionCulprits.mpr (Or.inr hfallen)))
    · exact Or.inl hne
  exact (key _ stale hw0
    (by rw [mergePardon_pardons, hcarrier,
        hfallen_cert]; simp)
    (fun y hy => ⟨hnocert y hy,
      (hstale y hy p.subject).mpr hsubj_st⟩)
    hsubj0).1

/-- Headline: one carrier, one stale crowd, one peer
    who knows an approver fell but does not name the
    subject. Sequential judgement pardons if that
    peer arrives last and refuses if it arrives
    first; batch judgement refuses in both orders.
    The Phase 104 policy choice is real: batch is
    order-free and fail-closed against the whole
    room, sequential can pardon on yesterday's
    approver set. -/
theorem pardon_order_sensitive
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true)
    {stale : List PardonState}
    (hstale : ∀ y ∈ stale, ∀ w,
      w ∈ y.base.culprits ↔ w ∈ st.culprits)
    (hnocert : ∀ y ∈ stale, y.pardons = [])
    (hstale_ne : stale ≠ [])
    {fallen : PardonState} {w : Nat}
    (hw : w ∈ p.approvers)
    (hfallen : w ∈ fallen.base.culprits)
    (hfallen_subj : p.subject ∉ fallen.base.culprits)
    (hfallen_cert : fallen.pardons = []) :
    p.subject ∉ (mergePardonAll
        (stepPardon ⟨st, []⟩ p)
        (stale ++ [fallen])).base.culprits
    ∧ p.subject ∈ (mergePardonAll
        (stepPardon ⟨st, []⟩ p)
        (fallen :: stale)).base.culprits
    ∧ p.subject ∈ (mergePardonBatch
        (stepPardon ⟨st, []⟩ p)
        (stale ++ [fallen])).base.culprits
    ∧ p.subject ∈ (mergePardonBatch
        (stepPardon ⟨st, []⟩ p)
        (fallen :: stale)).base.culprits := by
  have hsubj_st : p.subject ∈ st.culprits :=
    (rehabOk_iff.mp h).1
  obtain ⟨y0, hy0⟩ : ∃ y, y ∈ stale := by
    cases stale with
    | nil => exact absurd rfl hstale_ne
    | cons y ys => exact ⟨y, List.mem_cons_self⟩
  have hy0_subj : p.subject ∈ y0.base.culprits :=
    (hstale y0 hy0 p.subject).mpr hsubj_st
  refine ⟨sequential_pardon_before_fallen_peer h
      hstale hnocert hfallen_subj,
    sequential_fallen_peer_first_blocks h hstale
      hnocert hw hfallen hfallen_cert (Or.inr hstale_ne),
    batch_pardon_blocked_by_fallen_peer h
      ⟨y0, List.mem_append_left [fallen] hy0, hy0_subj⟩
      hw (by simp) hfallen
      (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact hnocert y hy
        · rw [List.mem_singleton.mp hy]
          exact hfallen_cert),
    batch_pardon_blocked_by_fallen_peer h
      ⟨y0, List.mem_cons_of_mem fallen hy0, hy0_subj⟩
      hw (List.mem_cons_self) hfallen
      (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hfallen_cert
        · exact hnocert y hy)⟩

/-- Concrete instance: roster `[4, 5, 6, 7]`, culprits
    `[1, 2, 3]`, unanimous pardon of 1 (Phases
    101-104's shape). One stale peer still naming
    `[1, 2, 3]`; one peer who knows approver 4 fell
    (`[2, 3, 4]`) but does not name 1. Sequential
    stale-then-fallen pardons (`[2, 3, 4]`);
    sequential fallen-then-stale refuses
    (`[2, 3, 4, 1]`); batch refuses in both orders
    (`[2, 3, 1, 4]` / `[2, 3, 4, 1]` — same
    membership, list order follows the union). If the fallen peer also names
    the subject (`[1, 2, 3, 4]`), even sequential
    last refuses (`[2, 3, 1, 4]`) — the boundary of
    the divergence. Checked by `decide`. -/
example :
    let st : UnifiedWitnessState :=
      ⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10], [1, 2, 3], 0⟩
    let carrier : PardonState :=
      stepPardon ⟨st, []⟩ ⟨1, [4, 5, 6, 7]⟩
    let stale : PardonState := ⟨st, []⟩
    let fallen : PardonState :=
      ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
        [2, 3, 4], 0⟩, []⟩
    let fallenNaming : PardonState :=
      ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
        [1, 2, 3, 4], 0⟩, []⟩
    (mergePardonAll carrier [stale, fallen]).base.culprits
      = [2, 3, 4]
    ∧ (mergePardonAll carrier
        [fallen, stale]).base.culprits = [2, 3, 4, 1]
    ∧ (mergePardonBatch carrier
        [stale, fallen]).base.culprits = [2, 3, 1, 4]
    ∧ (mergePardonBatch carrier
        [fallen, stale]).base.culprits = [2, 3, 4, 1]
    ∧ (mergePardonAll carrier
        [stale, fallenNaming]).base.culprits
      = [2, 3, 1, 4] := by
  decide
