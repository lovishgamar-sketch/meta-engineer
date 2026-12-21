import EpidemicAllGate

/-! Phase 95: Order-independent, re-run-stable
epidemic relay.

Phase 94 proved that one carrier walking a peer
list twice converges everyone onto the total-union
winner. Two deployment questions were left open.
First, the carrier walks the peers in list order —
does the order it happens to visit them in change
who wins? Second, real gossip repeats: if the
whole epidemic relay runs again on its own result
(same batch re-delivered, a periodic anti-entropy
round), does it move anyone?

Phase 95 answers both. Headline one
(`epidemicAll_perm_carrier`): permuting the peer
list cannot change the outcome that matters — the
total union names the same people
(`totalNamed_perm`), so the total-union winner is
literally the same (`winner_total_perm`), and both
visit orders install the same roster, threshold,
adopted proposal and epoch on the carrier and on
every peer. Headline two
(`epidemicAll_stable_of_winner`): re-running
`epidemicAll` on its own result, with the same
batch, is a fixpoint of the deployment state —
carrier and every peer keep the roster, threshold,
adopted proposal and epoch the first run installed,
and still name exactly the original total union.
The winner re-judged on the second run is the same
proposal, because the second run's total union
names exactly who the first run's did
(`winner_total_epidemicAll`).

Honest scope: stability and order-independence are
proved for the installed state (roster, threshold,
adopted, epoch, culprit membership), not for the
local alarm counters or culprit-list order, which
generally differ between visit orders and rise on
re-runs — alarm idempotence is not claimed, as in
Phases 89-94. Both headlines need the Phase 94
hypotheses: a shared previous roster and epoch and
a winner under the total union. With no total-union
winner, permuting peers still cannot create one
(`winner_total_perm` covers `none` too), but the
first-walk rosters of Phase 94's no-winner case may
differ between visit orders, since the first walk
judges under partial unions; no cross-order
equality is claimed there. The schedule itself —
the carrier actually reaching every peer twice with
the same batch — remains a deployment assumption,
and equivocation is not modelled. Modelled ids as
in Phases 82/85-94 — signature binding, Sybil
resistance, gossip delivery and real-digest
collision resistance remain TCB/deployment items.
Certificate existence is not liveness.
-/

/-- The total union does not care about visit order:
    permuting the peer list names exactly the same
    people. -/
theorem totalNamed_perm
    {c : RosterForkState}
    {xs ys : List RosterForkState}
    (hperm : List.Perm xs ys) (a : Nat) :
    TotalNamed c xs a ↔ TotalNamed c ys a := by
  constructor
  · rintro (ha | ⟨y, hy, ha⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨y, hperm.subset hy, ha⟩
  · rintro (ha | ⟨y, hy, ha⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨y, hperm.symm.subset hy, ha⟩

/-- The total-union winner is visit-order
    independent: permuting the peer list gives
    literally the same winner, or the same absence
    of one. In particular no visit order can create
    a winner another order lacks. -/
theorem winner_total_perm
    {c : RosterForkState}
    {xs ys : List RosterForkState}
    {ps : List RecoveryProposal}
    (hperm : List.Perm xs ys) :
    winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps)
      = winnerList
          (validForkProposals
            (withCulprits c
              (mergeAllCulprits
                (c.base.culprits
                  :: ys.map fun z => z.base.culprits)))
            ps) :=
  winnerList_gossipResolveAll_eq_of_mem_eq rfl
    (fun a => by
      rw [mem_mergeAll_total, mem_mergeAll_total]
      exact totalNamed_perm hperm a)

/-- Headline one: the order in which the carrier
    visits the peers cannot change the installed
    state. Both orders install the same roster,
    threshold, adopted proposal and epoch on the
    carrier, and every peer in either order installs
    that same winner. Alarm counters and culprit
    list order may differ; they are not claimed. -/
theorem epidemicAll_perm_carrier
    {c : RosterForkState}
    {xs ys : List RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hperm : List.Perm xs ys)
    (hall : ∀ y ∈ xs, y.prevRoster = c.prevRoster
      ∧ y.epoch = c.epoch)
    (h : winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w) :
    (epidemicAll c xs ps).1.base.roster
        = (epidemicAll c ys ps).1.base.roster
    ∧ (epidemicAll c xs ps).1.base.threshold
        = (epidemicAll c ys ps).1.base.threshold
    ∧ (epidemicAll c xs ps).1.adopted
        = (epidemicAll c ys ps).1.adopted
    ∧ (epidemicAll c xs ps).1.epoch
        = (epidemicAll c ys ps).1.epoch
    ∧ (∀ z ∈ (epidemicAll c xs ps).2,
        z.base.roster = w.newRoster
        ∧ z.base.threshold = w.newThreshold
        ∧ z.adopted = some w
        ∧ z.epoch = c.epoch)
    ∧ ∀ z ∈ (epidemicAll c ys ps).2,
        z.base.roster = w.newRoster
        ∧ z.base.threshold = w.newThreshold
        ∧ z.adopted = some w
        ∧ z.epoch = c.epoch := by
  have hally : ∀ y ∈ ys, y.prevRoster = c.prevRoster
      ∧ y.epoch = c.epoch :=
    fun y hy => hall y (hperm.symm.subset hy)
  have hy : winnerList
      (validForkProposals
        (withCulprits c
          (mergeAllCulprits
            (c.base.culprits
              :: ys.map fun z => z.base.culprits)))
        ps) = some w := by
    rw [← winner_total_perm hperm]
    exact h
  have hx := epidemicAll_converges_of_winner hall h
  have hy' := epidemicAll_converges_of_winner hally hy
  exact ⟨hx.1.trans hy'.1.symm,
    hx.2.1.trans hy'.2.1.symm,
    hx.2.2.1.trans hy'.2.2.1.symm,
    hx.2.2.2.1.trans hy'.2.2.2.1.symm,
    hx.2.2.2.2, hy'.2.2.2.2⟩

/-- The epidemic relay's own result still shares the
    carrier's previous roster and epoch, peer by
    peer — the hypothesis a second run needs. -/
theorem epidemicAll_peers_shared
    {c : RosterForkState} {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    (hall : ∀ y ∈ xs, y.prevRoster = c.prevRoster
      ∧ y.epoch = c.epoch)
    {z : RosterForkState}
    (hz : z ∈ (epidemicAll c xs ps).2) :
    z.prevRoster = (epidemicAll c xs ps).1.prevRoster
    ∧ z.epoch = (epidemicAll c xs ps).1.epoch := by
  have hmidprev : (gossipResolveAll
        (relayForward c xs ps).1 [] ps).prevRoster
      = c.prevRoster :=
    (gossipResolveAll_prevRoster _ [] ps).trans
      (relayForward_carrier_prevRoster c xs ps)
  have hmidepoch : (gossipResolveAll
        (relayForward c xs ps).1 [] ps).epoch
      = c.epoch :=
    (gossipResolveAll_epoch _ [] ps).trans
      (relayForward_carrier_epoch c xs ps)
  have hcarrierprev : (epidemicAll c xs ps).1.prevRoster
      = c.prevRoster :=
    (relayForward_carrier_prevRoster _ _ ps).trans
      hmidprev
  have hcarrierepoch : (epidemicAll c xs ps).1.epoch
      = c.epoch :=
    (relayForward_carrier_epoch _ _ ps).trans
      hmidepoch
  have hzshared := relayForward_peers_shared
    (c := gossipResolveAll (relayForward c xs ps).1
      [] ps)
    (xs := (relayForward c xs ps).2)
    (fun y hy =>
      let hshared := relayForward_peers_shared hall hy
      ⟨hshared.1.trans hmidprev.symm,
        hshared.2.1.trans hmidepoch.symm⟩)
    hz
  exact ⟨hzshared.1.trans (hmidprev.trans
      hcarrierprev.symm),
    hzshared.2.1.trans (hmidepoch.trans
      hcarrierepoch.symm)⟩

/-- Re-judging the same batch against the epidemic
    relay's own result finds the same total-union
    winner: the second run's total union names
    exactly who the first run's did, so nothing the
    first run quarantined becomes eligible again. -/
theorem winner_total_epidemicAll
    {c : RosterForkState} {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (h : winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w) :
    winnerList
        (validForkProposals
          (withCulprits (epidemicAll c xs ps).1
            (mergeAllCulprits
              ((epidemicAll c xs ps).1.base.culprits
                :: (epidemicAll c xs ps).2.map
                    fun z => z.base.culprits)))
          ps) = some w := by
  have hcarrierprev : (epidemicAll c xs ps).1.prevRoster
      = c.prevRoster :=
    (relayForward_carrier_prevRoster _ _ ps).trans
      ((gossipResolveAll_prevRoster _ [] ps).trans
        (relayForward_carrier_prevRoster c xs ps))
  have hculprits := epidemicAll_culprits c xs ps
  rw [winnerList_gossipResolveAll_eq_of_mem_eq
    (u := (epidemicAll c xs ps).1) (x := c)
    (css := (epidemicAll c xs ps).2.map
      fun z => z.base.culprits)
    (css' := xs.map fun z => z.base.culprits)
    hcarrierprev (fun a => by
      rw [mem_mergeAll_total, mem_mergeAll_total]
      constructor
      · rintro (ha | ⟨z, hz, ha⟩)
        · exact (hculprits.1 a).mp ha
        · exact (hculprits.2 z hz a).mp ha
      · intro ha
        exact Or.inl ((hculprits.1 a).mpr ha))]
  exact h

/-- Headline two: re-running the whole epidemic
    relay on its own result, same batch, moves
    nobody. Carrier and every peer keep the roster,
    threshold, adopted proposal and epoch the first
    run installed, and still name exactly the
    original total union. Only local alarm counters
    may rise; alarm idempotence is not claimed. -/
theorem epidemicAll_stable_of_winner
    {c : RosterForkState} {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hall : ∀ y ∈ xs, y.prevRoster = c.prevRoster
      ∧ y.epoch = c.epoch)
    (h : winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w) :
    (epidemicAll (epidemicAll c xs ps).1
        (epidemicAll c xs ps).2 ps).1.base.roster
      = (epidemicAll c xs ps).1.base.roster
    ∧ (epidemicAll (epidemicAll c xs ps).1
        (epidemicAll c xs ps).2 ps).1.base.threshold
      = (epidemicAll c xs ps).1.base.threshold
    ∧ (epidemicAll (epidemicAll c xs ps).1
        (epidemicAll c xs ps).2 ps).1.adopted
      = (epidemicAll c xs ps).1.adopted
    ∧ (epidemicAll (epidemicAll c xs ps).1
        (epidemicAll c xs ps).2 ps).1.epoch
      = (epidemicAll c xs ps).1.epoch
    ∧ (∀ z ∈ (epidemicAll (epidemicAll c xs ps).1
          (epidemicAll c xs ps).2 ps).2,
        z.base.roster = w.newRoster
        ∧ z.base.threshold = w.newThreshold
        ∧ z.adopted = some w
        ∧ z.epoch = c.epoch)
    ∧ (∀ a,
        a ∈ (epidemicAll (epidemicAll c xs ps).1
            (epidemicAll c xs ps).2 ps).1.base.culprits
          ↔ TotalNamed c xs a)
    ∧ ∀ z ∈ (epidemicAll (epidemicAll c xs ps).1
          (epidemicAll c xs ps).2 ps).2, ∀ a,
        a ∈ z.base.culprits ↔ TotalNamed c xs a := by
  have hfirst := epidemicAll_converges_of_winner hall h
  have hsecond := epidemicAll_converges_of_winner
    (fun z hz => epidemicAll_peers_shared hall hz)
    (winner_total_epidemicAll h)
  have hcarrierepoch : (epidemicAll c xs ps).1.epoch
      = c.epoch := hfirst.2.2.2.1
  have hculprits2 := epidemicAll_culprits
    (epidemicAll c xs ps).1 (epidemicAll c xs ps).2 ps
  have hculprits1 := epidemicAll_culprits c xs ps
  refine ⟨hsecond.1.trans hfirst.1.symm,
    hsecond.2.1.trans hfirst.2.1.symm,
    hsecond.2.2.1.trans hfirst.2.2.1.symm,
    hsecond.2.2.2.1,
    fun z hz =>
      let hz' := hsecond.2.2.2.2 z hz
      ⟨hz'.1, hz'.2.1, hz'.2.2.1,
        hz'.2.2.2.trans hcarrierepoch⟩,
    fun a => (hculprits2.1 a).trans (by
      constructor
      · rintro (ha | ⟨z, hz, ha⟩)
        · exact (hculprits1.1 a).mp ha
        · exact (hculprits1.2 z hz a).mp ha
      · intro ha
        exact Or.inl ((hculprits1.1 a).mpr ha)),
    fun z hz a => (hculprits2.2 z hz a).trans (by
      constructor
      · rintro (ha | ⟨z', hz', ha⟩)
        · exact (hculprits1.1 a).mp ha
        · exact (hculprits1.2 z' hz' a).mp ha
      · intro ha
        exact Or.inl ((hculprits1.1 a).mpr ha))⟩

/-- Concrete instance, Phase 94's deployment visited
    in the opposite order and then re-run: carrier X
    named culprit 1, peers Y culprit 2 and Z culprit
    3, previous roster `[1, 2, 3, 4]`. Visiting Z
    before Y still installs `[4, 5, 6, 7]` on the
    carrier and both peers, and running the whole
    relay again on that result installs
    `[4, 5, 6, 7]` again — nobody moves. Checked by
    `decide`. -/
example :
    (epidemicAll
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        [⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [3],
            7⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩,
         ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2],
            5⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩]
        [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[4, 5, 6, 7], 3, [4]⟩]).1.base.roster
      = [4, 5, 6, 7]
    ∧ (epidemicAll
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        [⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [3],
            7⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩,
         ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2],
            5⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩]
        [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[4, 5, 6, 7], 3, [4]⟩]).2.map
        (fun z => z.base.roster)
      = [[4, 5, 6, 7], [4, 5, 6, 7]]
    ∧ (epidemicAll
        (epidemicAll
          ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
              2⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
          [⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2],
              5⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩,
           ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [3],
              7⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩]
          [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
           ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
           ⟨[4, 5, 6, 7], 3, [4]⟩]).1
        (epidemicAll
          ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
              2⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
          [⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2],
              5⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩,
           ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [3],
              7⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩]
          [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
           ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
           ⟨[4, 5, 6, 7], 3, [4]⟩]).2
        [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[4, 5, 6, 7], 3, [4]⟩]).1.base.roster
      = [4, 5, 6, 7]
    ∧ (epidemicAll
        (epidemicAll
          ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
              2⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
          [⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2],
              5⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩,
           ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [3],
              7⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩]
          [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
           ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
           ⟨[4, 5, 6, 7], 3, [4]⟩]).1
        (epidemicAll
          ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
              2⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
          [⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2],
              5⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩,
           ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [3],
              7⟩,
            1, [1, 2, 3, 4],
            some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩]
          [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
           ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
           ⟨[4, 5, 6, 7], 3, [4]⟩]).2
        [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[4, 5, 6, 7], 3, [4]⟩]).2.map
        (fun z => z.base.roster)
      = [[4, 5, 6, 7], [4, 5, 6, 7]] := by
  decide
