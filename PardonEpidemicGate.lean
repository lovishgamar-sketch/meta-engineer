import PardonGate

/-! Phase 103: Pardon epidemic — a pardon survives
any number of completely stale peers, not just one.

Phase 102 proved a recorded pardon survives merging
with one stale peer still holding the pre-pardon
state (`pardon_then_stale_merge`). A real gossip
deployment does not meet one stale peer; it meets a
stream of them, in an order nobody controls, and
each merge re-runs Phase 102's re-validation against
a fresh union. This phase folds `mergePardon` over
an arbitrary peer list (`mergePardonAll`, carrier
first, peers in arrival order) and proves the fold
keeps every Phase 102 guarantee:

* Roster, threshold and head are the carrier's
  verbatim after any number of merges, and alarms
  never decrease (`mergePardonAll_preserves`,
  `mergePardonAll_alarms_le`,
  `mergePardonAll_peer_alarms_le`): gossiping a
  pardon through a crowd cannot rotate the roster,
  weaken the threshold, move the head, or silence
  an alarm any peer raised.
* Certificates accumulate exactly: the final list is
  the carrier's followed by every peer's, in order
  (`mergePardonAll_pardons`), so no certificate is
  dropped or invented on the way through the crowd
  and every one of them keeps propagating.
* Nobody is fabricated: every final culprit was
  named by the carrier or by some peer in the list
  (`mergePardonAll_no_fabrication`).
* Headline: a unanimous pardon, then merging with
  any list of completely stale peers — each naming
  exactly the pre-pardon culprits and carrying no
  certificates, i.e. each missed the pardon
  entirely — leaves the subject un-named and every
  other culprit named, however many stale peers
  there are and in whatever order they arrive
  (`pardon_survives_stale_peers`). Each merge's
  union has exactly the pre-pardon culprit
  membership, so the certificate re-validates at
  every step, not just the first.

Honest scope: "completely stale" is the proved
hypothesis, stated in the theorem — a peer that
names somebody new (in particular a fallen
approver, Phase 102's proved limitation) is outside
the headline claim and can still bring the subject
back, failing closed. Peers carrying their own
valid certificates for other subjects are also
outside the headline: such a certificate would
legitimately un-name its subject during the fold,
which is correct behaviour but not the "every other
culprit stays named" statement. Modelled ids,
signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items, as in
Phases 82/85-102. Certificate existence is not
liveness.
-/

/-- Merge a carrier pardon state with a list of peers
    in arrival order: Phase 102's `mergePardon`
    folded left over the peer list. -/
def mergePardonAll (x : PardonState)
    (peers : List PardonState) : PardonState :=
  peers.foldl mergePardon x

/-- Merging with nobody is the identity. -/
theorem mergePardonAll_nil (x : PardonState) :
    mergePardonAll x [] = x :=
  rfl

/-- Merging with one peer is exactly Phase 102. -/
theorem mergePardonAll_singleton (x y : PardonState) :
    mergePardonAll x [y] = mergePardon x y :=
  rfl

/-- Any number of merges keep the carrier's roster,
    threshold and head verbatim: a crowd of peers
    gossiping pardons cannot rotate the roster,
    weaken the threshold, or move the head. -/
theorem mergePardonAll_preserves (x : PardonState)
    (peers : List PardonState) :
    (mergePardonAll x peers).base.roster
        = x.base.roster
    ∧ (mergePardonAll x peers).base.threshold
        = x.base.threshold
    ∧ (mergePardonAll x peers).base.head
        = x.base.head := by
  induction peers generalizing x with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons y ys ih =>
    have h := ih (x := mergePardon x y)
    have hp := mergePardon_preserves x y
    exact ⟨h.1.trans hp.1, h.2.1.trans hp.2.1,
      h.2.2.trans hp.2.2.1⟩

/-- Alarms never decrease along the fold: the
    carrier's own alarm count is a floor. -/
theorem mergePardonAll_alarms_le (x : PardonState)
    (peers : List PardonState) :
    x.base.alarms
      ≤ (mergePardonAll x peers).base.alarms := by
  induction peers generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    refine Nat.le_trans ?_ (ih (x := mergePardon x y))
    rw [(mergePardon_preserves x y).2.2.2]
    exact Nat.le_max_left _ _

/-- Every peer's alarm count is also a floor: no
    peer's alarm is silenced by passing through the
    crowd. -/
theorem mergePardonAll_peer_alarms_le
    {x : PardonState} {peers : List PardonState}
    {y : PardonState} (hy : y ∈ peers) :
    y.base.alarms
      ≤ (mergePardonAll x peers).base.alarms := by
  induction peers generalizing x with
  | nil => simp at hy
  | cons z zs ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · refine Nat.le_trans ?_
        (mergePardonAll_alarms_le (mergePardon x y) zs)
      rw [(mergePardon_preserves x y).2.2.2]
      exact Nat.le_max_right _ _
    · exact ih hy'

/-- Certificates accumulate exactly: the final list
    is the carrier's certificates followed by every
    peer's, in arrival order. Nothing dropped,
    nothing invented, order preserved. -/
theorem mergePardonAll_pardons (x : PardonState)
    (peers : List PardonState) :
    (mergePardonAll x peers).pardons
      = x.pardons
        ++ (peers.map PardonState.pardons).flatten := by
  induction peers generalizing x with
  | nil => simp [mergePardonAll]
  | cons y ys ih =>
    rw [show mergePardonAll x (y :: ys)
          = mergePardonAll (mergePardon x y) ys from rfl,
      ih, mergePardon_pardons]
    simp [List.append_assoc]

/-- Every certificate the carrier or any peer carried
    is still carried at the end, so every pardon
    keeps propagating past the crowd. -/
theorem mem_mergePardonAll_pardons
    {x : PardonState} {peers : List PardonState}
    {p : RehabProposal}
    (hp : p ∈ x.pardons
      ∨ ∃ y ∈ peers, p ∈ y.pardons) :
    p ∈ (mergePardonAll x peers).pardons := by
  rw [mergePardonAll_pardons, List.mem_append]
  rcases hp with hp | ⟨y, hy, hp⟩
  · exact Or.inl hp
  · refine Or.inr ?_
    rw [List.mem_flatten]
    exact ⟨y.pardons,
      List.mem_map.mpr ⟨y, hy, rfl⟩, hp⟩

/-- Nobody is fabricated by the fold: every final
    culprit was named by the carrier or by some peer
    in the list. -/
theorem mergePardonAll_no_fabrication
    {x : PardonState} {peers : List PardonState}
    {w : Nat}
    (hw : w ∈ (mergePardonAll x peers).base.culprits) :
    w ∈ x.base.culprits
      ∨ ∃ y ∈ peers, w ∈ y.base.culprits := by
  induction peers generalizing x with
  | nil => exact Or.inl hw
  | cons y ys ih =>
    rcases ih hw with hw' | ⟨z, hz, hw'⟩
    · rcases mergePardon_no_fabrication hw' with
        hw'' | hw''
      · exact Or.inl hw''
      · exact Or.inr ⟨y, List.mem_cons_self, hw''⟩
    · exact Or.inr ⟨z, List.mem_cons_of_mem y hz, hw'⟩

/-- Headline: a unanimous pardon survives any number
    of completely stale peers. Each peer names
    exactly the pre-pardon culprits and carries no
    certificates (it missed the pardon entirely);
    after folding all of them in, in arrival order,
    the subject is still un-named and every other
    culprit is still named. Phase 102's one-peer
    result, for a crowd. -/
theorem pardon_survives_stale_peers
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true)
    {peers : List PardonState}
    (hstale : ∀ y ∈ peers, ∀ w,
      w ∈ y.base.culprits ↔ w ∈ st.culprits)
    (hnocert : ∀ y ∈ peers, y.pardons = []) :
    p.subject ∉ (mergePardonAll
        (stepPardon ⟨st, []⟩ p) peers).base.culprits
    ∧ ∀ a ∈ st.culprits, a ≠ p.subject →
        a ∈ (mergePardonAll
          (stepPardon ⟨st, []⟩ p) peers).base.culprits := by
  -- Invariant over the fold, stated for an arbitrary
  -- carrier `s` mid-stream: same roster, culprits
  -- only from the pre-pardon set, subject un-named,
  -- every other culprit named, certificate carried.
  have key : ∀ (s : PardonState)
      (ps : List PardonState),
      s.base.roster = st.roster →
      (∀ w ∈ s.base.culprits, w ∈ st.culprits) →
      p.subject ∉ s.base.culprits →
      (∀ a ∈ st.culprits, a ≠ p.subject →
        a ∈ s.base.culprits) →
      s.pardons = [p] →
      (∀ y ∈ ps, ∀ w,
        w ∈ y.base.culprits ↔ w ∈ st.culprits) →
      (∀ y ∈ ps, y.pardons = []) →
      p.subject ∉ (mergePardonAll s ps).base.culprits
      ∧ ∀ a ∈ st.culprits, a ≠ p.subject →
          a ∈ (mergePardonAll s ps).base.culprits := by
    intro s ps
    induction ps generalizing s with
    | nil =>
      intro _ _ hsubj hothers _ _ _
      exact ⟨hsubj, hothers⟩
    | cons y ys ih =>
      intro hroster hsub hsubj hothers hpardons
        hstale' hnocert'
      have hy_stale := hstale' y (List.mem_cons_self)
      have hy_cert := hnocert' y (List.mem_cons_self)
      -- The union with this stale peer has exactly
      -- the pre-pardon culprit membership.
      have hunion : ∀ w,
          w ∈ unionCulprits s.base.culprits
              y.base.culprits
            ↔ w ∈ st.culprits := by
        intro w
        rw [mem_unionCulprits]
        constructor
        · rintro (hw | hw)
          · exact hsub w hw
          · exact (hy_stale w).mp hw
        · exact fun hw => Or.inr ((hy_stale w).mpr hw)
      -- So the certificate re-validates at this step.
      have hcert : pardonCertOk s.base.roster
          (unionCulprits s.base.culprits
            y.base.culprits) p = true := by
        rw [hroster,
          pardonCertOk_eq_of_culprits_mem_eq hunion,
          ← rehabOk_eq_pardonCertOk]
        exact h
      have hsubj' : p.subject
          ∉ (mergePardon s y).base.culprits :=
        pardon_survives_merge
          (by rw [hpardons, hy_cert]; simp) hcert
      have hothers' : ∀ a ∈ st.culprits,
          a ≠ p.subject →
          a ∈ (mergePardon s y).base.culprits := by
        intro a ha hane
        apply mergePardon_keeps_unpardoned
          (Or.inr ((hy_stale a).mpr ha))
        intro q hq _hqok
        rw [hpardons, hy_cert] at hq
        simp at hq
        rw [hq]
        exact hane
      have hsub' : ∀ w ∈ (mergePardon s y).base.culprits,
          w ∈ st.culprits := by
        intro w hw
        rcases mergePardon_no_fabrication hw with
          hw' | hw'
        · exact hsub w hw'
        · exact (hy_stale w).mp hw'
      exact ih (s := mergePardon s y)
        (by rw [(mergePardon_preserves s y).1, hroster])
        hsub' hsubj' hothers'
        (by rw [mergePardon_pardons, hpardons, hy_cert];
            simp)
        (fun z hz => hstale' z (List.mem_cons_of_mem y hz))
        (fun z hz => hnocert' z (List.mem_cons_of_mem y hz))
  rw [stepPardon_of_ok h]
  exact key _ peers
    (stepRehab_preserves st p).1
    (stepRehab_culprits_subset st p)
    (rehab_subject_removed h)
    (fun a ha hane =>
      (rehab_removes_exactly_subject h a).mpr ⟨ha, hane⟩)
    rfl hstale hnocert

/-- Concrete instance: roster `[4, 5, 6, 7]`, culprits
    `[1, 2, 3]` (Phases 101-102's shape). A unanimous
    pardon of 1, then three completely stale peers
    in a row, still leaves culprits at `[2, 3]` —
    1 never resurrects — and the certificate is
    still carried at the end, checked by `decide`. -/
example :
    let st : UnifiedWitnessState :=
      ⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10], [1, 2, 3], 0⟩
    let carrier : PardonState :=
      stepPardon ⟨st, []⟩ ⟨1, [4, 5, 6, 7]⟩
    (mergePardonAll carrier
        [⟨st, []⟩, ⟨st, []⟩, ⟨st, []⟩]).base.culprits
      = [2, 3]
    ∧ (mergePardonAll carrier
        [⟨st, []⟩, ⟨st, []⟩, ⟨st, []⟩]).pardons
      = [⟨1, [4, 5, 6, 7]⟩] := by
  decide
