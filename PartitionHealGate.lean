import EpidemicRoundsGate

/-! Phase 97: Partition heal, departure, and carrier
handover.

Phases 93-96 converged one deployment: a carrier
relays culprit lists to every peer, repetition is
stable, and late joiners catch up. Real deployments
also split. A network partition can leave two sides
converged on *different* winners, because each side
judged the batch against only its own culprit union.
Peers also leave, and the carrier itself can die.

Headline one (`partitionHeal_converges`): if each
side of a partition is in the Phase 96 converged
bundle (possibly for different side winners), both
sides share the previous roster and epoch, and a
winner `w` exists under the grand union of both
sides' culprits, then one heal relay — side one's
carrier walking its own peers plus side two's
carrier and peers — lands the whole deployment in
the converged bundle for `w`: everyone installs
`w`, names exactly the grand union, and re-judging
finds `w` again. Neither side's local winner can
survive the heal unless it is the grand winner, and
nobody named by either side is un-named by healing.

Headline two (`epidemicAll_departure`): a peer whose
culprits are all already named by the remaining
deployment can leave without changing the winner;
the remaining deployment still converges on the
same winner, naming exactly the same union.
Headline three (`epidemicAll_carrier_handover`):
the carrier role is not special — any peer sharing
the previous roster and epoch can take over as
carrier, with the old carrier demoted to a peer,
and the deployment converges on literally the same
winner naming exactly the same union.

Honest scope: the heal relay actually reaching
every peer on both sides, the departing peer really
being redundant (sole namers are not covered — if
the leaver alone named somebody, departure can
change the union and nothing is claimed), and the
new carrier actually running the relay are
deployment assumptions, as in Phases 93-96. A grand
winner is assumed; healing may destroy both side
winners and produce none, and nothing is claimed
then. Stability covers installed state and culprit
membership, not alarm counters or culprit-list
order. Modelled ids as in Phases 82/85-96 —
signature binding, Sybil resistance, gossip
delivery and real-digest collision resistance
remain TCB/deployment items. Certificate existence
is not liveness.
-/

/-- One heal relay after a partition: side one's
    carrier walks its own peers, then side two's
    carrier and peers, with the same batch. -/
def partitionHeal
    (s t : RosterForkState × List RosterForkState)
    (ps : List RecoveryProposal) :
    RosterForkState × List RosterForkState :=
  epidemicAll s.1 (s.2 ++ t.1 :: t.2) ps

/-- The heal relay's total union is exactly the
    grand union: named by side one or by side two.
    Each side's converged bundle says its carrier
    and peers name exactly its own original union. -/
theorem totalNamed_partitionHeal
    {c₁ c₂ : RosterForkState}
    {xs ys : List RosterForkState}
    {ps : List RecoveryProposal}
    {w₁ w₂ : RecoveryProposal}
    {s t : RosterForkState × List RosterForkState}
    (hs : EpidemicConverged c₁ xs w₁ ps s)
    (ht : EpidemicConverged c₂ ys w₂ ps t)
    (a : Nat) :
    TotalNamed s.1 (s.2 ++ t.1 :: t.2) a
      ↔ TotalNamed c₁ xs a ∨ TotalNamed c₂ ys a := by
  constructor
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact Or.inl ((hs.2.2.2.2.2.2.2.1 a).mp ha)
    · rcases List.mem_append.mp hz with hz | hz
      · exact Or.inl
          ((hs.2.2.2.2.2.2.2.2.1 z hz a).mp ha)
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr
            ((ht.2.2.2.2.2.2.2.1 a).mp ha)
        · exact Or.inr
            ((ht.2.2.2.2.2.2.2.2.1 z hz a).mp ha)
  · rintro (ha | ha)
    · exact Or.inl ((hs.2.2.2.2.2.2.2.1 a).mpr ha)
    · exact Or.inr ⟨t.1,
        List.mem_append_right s.2 (List.mem_cons_self),
        (ht.2.2.2.2.2.2.2.1 a).mpr ha⟩

/-- The combined peer list of both original sides
    names exactly the grand union too. -/
theorem totalNamed_combined
    {c₁ c₂ : RosterForkState}
    {xs ys : List RosterForkState} {a : Nat} :
    TotalNamed c₁ (xs ++ c₂ :: ys) a
      ↔ TotalNamed c₁ xs a ∨ TotalNamed c₂ ys a := by
  constructor
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact Or.inl (Or.inl ha)
    · rcases List.mem_append.mp hz with hz | hz
      · exact Or.inl (Or.inr ⟨z, hz, ha⟩)
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr (Or.inl ha)
        · exact Or.inr (Or.inr ⟨z, hz, ha⟩)
  · rintro ((ha | ⟨z, hz, ha⟩) | (ha | ⟨z, hz, ha⟩))
    · exact Or.inl ha
    · exact Or.inr ⟨z, List.mem_append_left _ hz, ha⟩
    · exact Or.inr ⟨c₂,
        List.mem_append_right xs List.mem_cons_self, ha⟩
    · exact Or.inr ⟨z,
        List.mem_append_right xs
          (List.mem_cons_of_mem c₂ hz), ha⟩

/-- Headline one: partition heal. Each side is
    converged (the side winners `w₁`, `w₂` may
    differ), both sides share the previous roster
    and epoch, and `w` wins under the grand union.
    One heal relay lands everyone — both carriers
    and every peer — in the converged bundle for
    `w` over the combined deployment. -/
theorem partitionHeal_converges
    {c₁ c₂ : RosterForkState}
    {xs ys : List RosterForkState}
    {ps : List RecoveryProposal}
    {w₁ w₂ w : RecoveryProposal}
    {s t : RosterForkState × List RosterForkState}
    (hs : EpidemicConverged c₁ xs w₁ ps s)
    (ht : EpidemicConverged c₂ ys w₂ ps t)
    (hprev : c₂.prevRoster = c₁.prevRoster)
    (hepoch : c₂.epoch = c₁.epoch)
    (hgrand : winnerList
        (validForkProposals
          (withCulprits c₁
            (mergeAllCulprits
              (c₁.base.culprits
                :: (xs ++ c₂ :: ys).map
                    fun z => z.base.culprits)))
          ps) = some w) :
    EpidemicConverged c₁ (xs ++ c₂ :: ys) w ps
      (partitionHeal s t ps) := by
  have hlen : (s.2 ++ t.1 :: t.2).length
      = (xs ++ c₂ :: ys).length := by
    rw [List.length_append, List.length_append,
      hs.2.2.2.2.2.1, List.length_cons, List.length_cons,
      ht.2.2.2.2.2.1]
  have hall : ∀ z ∈ s.2 ++ t.1 :: t.2,
      z.prevRoster = s.1.prevRoster
        ∧ z.epoch = s.1.epoch := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · have hz' := hs.2.2.2.2.2.2.1 z hz
      exact ⟨hz'.2.2.2.2.trans hs.2.2.2.2.1.symm,
        hz'.2.2.2.1.trans hs.2.2.2.1.symm⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨ht.2.2.2.2.1.trans
            (hprev.trans hs.2.2.2.2.1.symm),
          ht.2.2.2.1.trans
            (hepoch.trans hs.2.2.2.1.symm)⟩
      · have hz' := ht.2.2.2.2.2.2.1 z hz
        exact ⟨hz'.2.2.2.2.trans
              (hprev.trans hs.2.2.2.2.1.symm),
          hz'.2.2.2.1.trans
            (hepoch.trans hs.2.2.2.1.symm)⟩
  have hwinner : winnerList
      (validForkProposals
        (withCulprits s.1
          (mergeAllCulprits
            (s.1.base.culprits
              :: (s.2 ++ t.1 :: t.2).map
                  fun z => z.base.culprits)))
        ps) = some w := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      hs.2.2.2.2.1
      (fun a => by
        rw [mem_mergeAll_total, mem_mergeAll_total,
          totalNamed_partitionHeal hs ht a,
          totalNamed_combined])]
    exact hgrand
  exact epidemicAll_converged_step
    hs.2.2.2.2.1 hs.2.2.2.1 hall hlen
    (fun a => (totalNamed_partitionHeal hs ht a).trans
      totalNamed_combined.symm)
    hwinner

/-- Healing overrides both side winners: after the
    heal relay the carrier and every peer adopt the
    grand winner `w`, whatever `w₁` and `w₂` were,
    and everyone names everyone either side named. -/
theorem partitionHeal_overrides
    {c₁ c₂ : RosterForkState}
    {xs ys : List RosterForkState}
    {ps : List RecoveryProposal}
    {w₁ w₂ w : RecoveryProposal}
    {s t : RosterForkState × List RosterForkState}
    (hs : EpidemicConverged c₁ xs w₁ ps s)
    (ht : EpidemicConverged c₂ ys w₂ ps t)
    (hprev : c₂.prevRoster = c₁.prevRoster)
    (hepoch : c₂.epoch = c₁.epoch)
    (hgrand : winnerList
        (validForkProposals
          (withCulprits c₁
            (mergeAllCulprits
              (c₁.base.culprits
                :: (xs ++ c₂ :: ys).map
                    fun z => z.base.culprits)))
          ps) = some w) :
    (partitionHeal s t ps).1.adopted = some w
    ∧ (∀ z ∈ (partitionHeal s t ps).2,
        z.adopted = some w
        ∧ z.base.roster = w.newRoster)
    ∧ (∀ a, TotalNamed c₁ xs a ∨ TotalNamed c₂ ys a →
        a ∈ (partitionHeal s t ps).1.base.culprits)
    ∧ ∀ z ∈ (partitionHeal s t ps).2, ∀ a,
        TotalNamed c₁ xs a ∨ TotalNamed c₂ ys a →
          a ∈ z.base.culprits := by
  have h := partitionHeal_converges hs ht hprev hepoch
    hgrand
  exact ⟨h.2.2.1,
    fun z hz =>
      let hz' := h.2.2.2.2.2.2.1 z hz
      ⟨hz'.2.2.1, hz'.1⟩,
    fun a ha => (h.2.2.2.2.2.2.2.1 a).mpr
      (totalNamed_combined.mpr ha),
    fun z hz a ha =>
      (h.2.2.2.2.2.2.2.2.1 z hz a).mpr
        (totalNamed_combined.mpr ha)⟩

/-- Headline two: departure of a redundant peer.
    If every culprit the leaver names is already
    named by the remaining deployment, leaving
    cannot change the winner, and the remaining
    deployment converges on the same winner naming
    exactly the same union. -/
theorem epidemicAll_departure
    {c y : RosterForkState}
    {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hall : ∀ z ∈ xs, z.prevRoster = c.prevRoster
      ∧ z.epoch = c.epoch)
    (hsub : ∀ a ∈ y.base.culprits, TotalNamed c xs a)
    (h : winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w) :
    winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: (y :: xs).map
                    fun z => z.base.culprits)))
          ps) = some w
    ∧ EpidemicConverged c xs w ps
        (epidemicAll c xs ps) := by
  refine ⟨?_, epidemicAll_converged_step rfl rfl hall
    rfl (fun _ => Iff.rfl) h⟩
  rw [winner_total_cons_of_subset hsub]
  exact h

/-- Swapping who is carrier does not change who is
    named: the union is a property of the set of
    participants, not of the relay role. -/
theorem totalNamed_swap_carrier
    {c y : RosterForkState}
    {xs : List RosterForkState} {a : Nat} :
    TotalNamed y (c :: xs) a
      ↔ TotalNamed c (y :: xs) a := by
  constructor
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact Or.inr ⟨y, List.mem_cons_self, ha⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl ha
      · exact Or.inr ⟨z, List.mem_cons_of_mem y hz, ha⟩
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact Or.inr ⟨c, List.mem_cons_self, ha⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl ha
      · exact Or.inr ⟨z, List.mem_cons_of_mem c hz, ha⟩

/-- Headline three: carrier handover. Any peer
    sharing the previous roster and epoch can take
    over as carrier, the old carrier demoted to a
    peer, and one relay converges the deployment on
    literally the same winner naming exactly the
    same union. The carrier is a role, not a
    trusted party. -/
theorem epidemicAll_carrier_handover
    {c y : RosterForkState}
    {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hall : ∀ z ∈ xs, z.prevRoster = c.prevRoster
      ∧ z.epoch = c.epoch)
    (hy : y.prevRoster = c.prevRoster
      ∧ y.epoch = c.epoch)
    (h : winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: (y :: xs).map
                    fun z => z.base.culprits)))
          ps) = some w) :
    EpidemicConverged c (y :: xs) w ps
      (epidemicAll y (c :: xs) ps) := by
  have hall' : ∀ z ∈ c :: xs,
      z.prevRoster = y.prevRoster
        ∧ z.epoch = y.epoch := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hy.1.symm, hy.2.symm⟩
    · have hz' := hall z hz
      exact ⟨hz'.1.trans hy.1.symm,
        hz'.2.trans hy.2.symm⟩
  have hwinner : winnerList
      (validForkProposals
        (withCulprits y
          (mergeAllCulprits
            (y.base.culprits
              :: (c :: xs).map
                  fun z => z.base.culprits)))
        ps) = some w := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq hy.1
      (fun a => by
        rw [mem_mergeAll_total, mem_mergeAll_total]
        exact totalNamed_swap_carrier)]
    exact h
  exact epidemicAll_converged_step hy.1 hy.2 hall' rfl
    (fun _ => totalNamed_swap_carrier) hwinner

/-- Concrete deployment: Phase 96's carrier and
    peers, previous roster `[1, 2, 3, 4]`, culprits
    1, 2 and 3, split as carrier+peer-Y on one side
    of a partition and peer-Z alone on the other. -/
def healExampleCarrier : RosterForkState :=
  roundsExampleCarrier

def healExamplePeerY : RosterForkState :=
  ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2], 5⟩,
    1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩

def healExamplePeerZ : RosterForkState :=
  ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [3], 7⟩,
    1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩

set_option maxRecDepth 16384 in
/-- Concrete instance: one heal relay between the
    two converged sides installs `[4, 5, 6, 7]` on
    the carrier and both peers (all three participants); a carrier
    handover to peer Y converges on the same roster;
    and the deployment without the redundant stale
    joiner still installs `[4, 5, 6, 7]`. Checked
    by `decide`. -/
example :
    (partitionHeal
        (epidemicRounds 1 healExampleCarrier
          [healExamplePeerY] roundsExampleBatch)
        (epidemicRounds 1 healExamplePeerZ []
          roundsExampleBatch)
        roundsExampleBatch).1.base.roster
      = [4, 5, 6, 7]
    ∧ (partitionHeal
        (epidemicRounds 1 healExampleCarrier
          [healExamplePeerY] roundsExampleBatch)
        (epidemicRounds 1 healExamplePeerZ []
          roundsExampleBatch)
        roundsExampleBatch).2.map
        (fun z => z.base.roster)
      = [[4, 5, 6, 7], [4, 5, 6, 7]]
    ∧ (epidemicAll healExamplePeerY
        [healExampleCarrier, healExamplePeerZ]
        roundsExampleBatch).1.base.roster
      = [4, 5, 6, 7]
    ∧ (epidemicAll healExampleCarrier
        [healExamplePeerY, healExamplePeerZ]
        roundsExampleBatch).2.map
        (fun z => z.base.roster)
      = [[4, 5, 6, 7], [4, 5, 6, 7]] := by
  decide
