import PartitionHealGate

/-! Phase 98: Epoch rollover — quarantine survives
the epoch boundary.

Phases 93-97 converged one deployment within one
epoch: relay, repetition, late joiners, partition
heal, departure, carrier handover. But a deployment
that has converged must eventually move on: the
installed roster becomes the previous roster of the
next epoch, the epoch counter advances, and a fresh
batch of competing proposals is judged against the
new previous roster. The danger at that boundary is
amnesia — if rolling over dropped the culprit list,
everyone quarantined in the old epoch could approve
or be seated again in the new one, and the whole
accountability chain of Phases 77-97 would reset
for free.

Headline one (`rollover_of_converged`): rolling a
converged deployment over advances every participant
to exactly the next epoch, makes the installed
winner's roster the shared previous roster, clears
the adopted proposal, and keeps every culprit list
verbatim — carrier and peers still name exactly the
original total union, nobody un-named.

Headline two (`epochRollover_converges`): a fresh
batch judged in the new epoch converges by the same
relay as before, landing in the Phase 96 converged
bundle for the new winner over the rolled-over
deployment. The relay machinery needs no new trust
at the boundary.

Headline three
(`epochRollover_named_approver_never_installed`,
`epochRollover_named_seated_never_installed`):
anyone named by anybody in the old epoch can
neither approve nor be seated by the new epoch's
winner. Quarantine is not per-epoch; it carries.

Honest scope: that every participant actually rolls
over (a peer left behind on the old epoch simply
does not share the new previous roster/epoch, and
the convergence hypotheses fail for it — nothing
here forces it to move), that the fresh batch
reaches everyone, and that a winner exists under
the carried union are deployment assumptions, as in
Phases 93-97. Rollover deliberately does not clear
culprits, so there is no rehabilitation path in
this phase; forgiving a culprit would need its own
gated rule and is not claimed. Stability covers
installed state and culprit membership, not alarm
counters or culprit-list order. Modelled ids as in
Phases 82/85-97 — signature binding, Sybil
resistance, gossip delivery and real-digest
collision resistance remain TCB/deployment items.
Certificate existence is not liveness.
-/

/-- Roll one state into the next epoch: the current
    roster becomes the previous roster, the epoch
    advances by one, the adopted proposal is cleared,
    and the base — roster, threshold, head, culprits,
    alarms — is kept verbatim. In particular the
    culprit list is *not* reset. -/
def advanceEpoch (x : RosterForkState) :
    RosterForkState :=
  ⟨x.base, x.epoch + 1, x.base.roster, none⟩

@[simp] theorem advanceEpoch_base
    (x : RosterForkState) :
    (advanceEpoch x).base = x.base :=
  rfl

@[simp] theorem advanceEpoch_epoch
    (x : RosterForkState) :
    (advanceEpoch x).epoch = x.epoch + 1 :=
  rfl

@[simp] theorem advanceEpoch_prevRoster
    (x : RosterForkState) :
    (advanceEpoch x).prevRoster = x.base.roster :=
  rfl

@[simp] theorem advanceEpoch_adopted
    (x : RosterForkState) :
    (advanceEpoch x).adopted = none :=
  rfl

/-- Roll a whole deployment (carrier plus peers)
    into the next epoch. -/
def rolloverDeployment
    (s : RosterForkState × List RosterForkState) :
    RosterForkState × List RosterForkState :=
  (advanceEpoch s.1, s.2.map advanceEpoch)

/-- Rollover names exactly who was named before:
    the total union is unchanged by the boundary,
    for any deployment, converged or not. -/
theorem totalNamed_rollover
    {s : RosterForkState × List RosterForkState}
    {a : Nat} :
    TotalNamed (rolloverDeployment s).1
        (rolloverDeployment s).2 a
      ↔ TotalNamed s.1 s.2 a := by
  constructor
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact Or.inl ha
    · rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      exact Or.inr ⟨y, hy, ha⟩
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨advanceEpoch z,
        List.mem_map.mpr ⟨z, hz, rfl⟩, ha⟩

/-- Headline one: rolling a converged deployment
    over lands everyone in the next epoch sharing
    the installed winner's roster as previous
    roster, adopted cleared, and still naming
    exactly the original total union. -/
theorem rollover_of_converged
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w : RecoveryProposal}
    {ps : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    (hs : EpidemicConverged c xs w ps s) :
    (rolloverDeployment s).1.prevRoster = w.newRoster
    ∧ (rolloverDeployment s).1.epoch = c.epoch + 1
    ∧ (rolloverDeployment s).1.adopted = none
    ∧ (rolloverDeployment s).1.base.roster
        = w.newRoster
    ∧ (rolloverDeployment s).2.length = xs.length
    ∧ (∀ z ∈ (rolloverDeployment s).2,
        z.prevRoster = w.newRoster
        ∧ z.epoch = c.epoch + 1
        ∧ z.adopted = none
        ∧ z.base.roster = w.newRoster)
    ∧ (∀ a, a ∈ (rolloverDeployment s).1.base.culprits
        ↔ TotalNamed c xs a)
    ∧ ∀ z ∈ (rolloverDeployment s).2, ∀ a,
        a ∈ z.base.culprits ↔ TotalNamed c xs a := by
  have hepoch : (rolloverDeployment s).1.epoch
      = c.epoch + 1 := by
    show s.1.epoch + 1 = c.epoch + 1
    rw [hs.2.2.2.1]
  have hlen : (rolloverDeployment s).2.length
      = xs.length := by
    show (s.2.map advanceEpoch).length = xs.length
    rw [List.length_map]
    exact hs.2.2.2.2.2.1
  refine ⟨hs.1, hepoch, rfl, hs.1, hlen, ?_,
    fun a => hs.2.2.2.2.2.2.2.1 a, ?_⟩
  · intro z hz
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
    have hy' := hs.2.2.2.2.2.2.1 y hy
    have hzepoch : (advanceEpoch y).epoch
        = c.epoch + 1 := by
      show y.epoch + 1 = c.epoch + 1
      rw [hy'.2.2.2.1]
    exact ⟨hy'.1, hzepoch, rfl, hy'.1⟩
  · intro z hz a
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact hs.2.2.2.2.2.2.2.2.1 y hy a

/-- Headline two: a fresh batch in the new epoch
    converges by the same relay. If `w₂` wins the
    new batch under the carried total union, one
    relay over the rolled-over deployment lands in
    the converged bundle for `w₂`. -/
theorem epochRollover_converges
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w w₂ : RecoveryProposal}
    {ps qs : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    (hs : EpidemicConverged c xs w ps s)
    (h : winnerList
        (validForkProposals
          (withCulprits (rolloverDeployment s).1
            (mergeAllCulprits
              ((rolloverDeployment s).1.base.culprits
                :: (rolloverDeployment s).2.map
                    fun z => z.base.culprits)))
          qs) = some w₂) :
    EpidemicConverged (rolloverDeployment s).1
      (rolloverDeployment s).2 w₂ qs
      (epidemicAll (rolloverDeployment s).1
        (rolloverDeployment s).2 qs) := by
  have hroll := rollover_of_converged hs
  have hall : ∀ z ∈ (rolloverDeployment s).2,
      z.prevRoster
        = (rolloverDeployment s).1.prevRoster
      ∧ z.epoch = (rolloverDeployment s).1.epoch := by
    intro z hz
    have hz' := hroll.2.2.2.2.2.1 z hz
    exact ⟨hz'.1.trans hroll.1.symm,
      hz'.2.1.trans hroll.2.1.symm⟩
  exact epidemicAll_converged_step rfl rfl hall rfl
    (fun _ => Iff.rfl) h

/-- The new epoch's converged bundle still names
    exactly the old epoch's total union: convergence
    in the new epoch un-names nobody from the old. -/
theorem epochRollover_converges_culprits
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w w₂ : RecoveryProposal}
    {ps qs : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    (hs : EpidemicConverged c xs w ps s)
    (h : winnerList
        (validForkProposals
          (withCulprits (rolloverDeployment s).1
            (mergeAllCulprits
              ((rolloverDeployment s).1.base.culprits
                :: (rolloverDeployment s).2.map
                    fun z => z.base.culprits)))
          qs) = some w₂) :
    (∀ a, a ∈ (epidemicAll (rolloverDeployment s).1
          (rolloverDeployment s).2 qs).1.base.culprits
        ↔ TotalNamed c xs a)
    ∧ ∀ z ∈ (epidemicAll (rolloverDeployment s).1
          (rolloverDeployment s).2 qs).2, ∀ a,
        a ∈ z.base.culprits ↔ TotalNamed c xs a := by
  have hconv := epochRollover_converges hs h
  have htotal : ∀ a,
      TotalNamed (rolloverDeployment s).1
          (rolloverDeployment s).2 a
        ↔ TotalNamed c xs a := by
    intro a
    rw [totalNamed_rollover]
    constructor
    · rintro (ha | ⟨z, hz, ha⟩)
      · exact (hs.2.2.2.2.2.2.2.1 a).mp ha
      · exact (hs.2.2.2.2.2.2.2.2.1 z hz a).mp ha
    · intro ha
      exact Or.inl ((hs.2.2.2.2.2.2.2.1 a).mpr ha)
  exact ⟨fun a =>
      (hconv.2.2.2.2.2.2.2.1 a).trans (htotal a),
    fun z hz a =>
      (hconv.2.2.2.2.2.2.2.2.1 z hz a).trans
        (htotal a)⟩

/-- Headline three, approver half: anyone named by
    anybody in the old epoch can never approve the
    new epoch's winner. The boundary is not an
    amnesty. -/
theorem epochRollover_named_approver_never_installed
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w w₂ p : RecoveryProposal}
    {ps qs : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    {a : Nat}
    (hs : EpidemicConverged c xs w ps s)
    (h : winnerList
        (validForkProposals
          (withCulprits (rolloverDeployment s).1
            (mergeAllCulprits
              ((rolloverDeployment s).1.base.culprits
                :: (rolloverDeployment s).2.map
                    fun z => z.base.culprits)))
          qs) = some w₂)
    (ha : a ∈ p.approvers)
    (hc : TotalNamed c xs a) :
    w₂ ≠ p := by
  apply epidemicAll_named_approver_never_installed
    h ha
  rw [totalNamed_rollover]
  exact Or.inl ((hs.2.2.2.2.2.2.2.1 a).mpr hc)

/-- Headline three, seated half: anyone named by
    anybody in the old epoch can never be seated by
    the new epoch's winner either. -/
theorem epochRollover_named_seated_never_installed
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w w₂ p : RecoveryProposal}
    {ps qs : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    {a : Nat}
    (hs : EpidemicConverged c xs w ps s)
    (h : winnerList
        (validForkProposals
          (withCulprits (rolloverDeployment s).1
            (mergeAllCulprits
              ((rolloverDeployment s).1.base.culprits
                :: (rolloverDeployment s).2.map
                    fun z => z.base.culprits)))
          qs) = some w₂)
    (ha : a ∈ p.newRoster)
    (hc : TotalNamed c xs a) :
    w₂ ≠ p := by
  apply epidemicAll_named_seated_never_installed
    h ha
  rw [totalNamed_rollover]
  exact Or.inl ((hs.2.2.2.2.2.2.2.1 a).mpr hc)

/-- Concrete fresh batch for the next epoch: previous
    roster `[4, 5, 6, 7]`, carried culprits
    `{1, 2, 3}`, so the active signers are exactly
    `[4, 5, 6, 7]`. The first proposal would seat
    culprit 1 and is invalid despite being
    lexicographically smallest; of the two valid
    proposals the canonical winner installs
    `[4, 5, 6, 8]`. -/
def rolloverExampleBatch : List RecoveryProposal :=
  [⟨[1, 5, 6, 7], 3, [4, 5, 6, 7]⟩,
    ⟨[5, 6, 7, 8], 3, [4, 5, 6, 7]⟩,
    ⟨[4, 5, 6, 8], 3, [4, 5, 6, 7]⟩]

set_option maxRecDepth 16384 in
/-- Concrete instance: Phase 97's deployment,
    converged on `[4, 5, 6, 7]` at epoch 1 naming
    culprits 1, 2 and 3, rolls over to epoch 2 with
    previous roster `[4, 5, 6, 7]` and culprits
    intact; one relay of the fresh batch then
    installs `[4, 5, 6, 8]` on the carrier and both
    peers at epoch 2 — culprit 1 is not seated.
    Checked by `decide`. -/
example :
    (rolloverDeployment
        (epidemicRounds 1 healExampleCarrier
          [healExamplePeerY, healExamplePeerZ]
          roundsExampleBatch)).1.epoch = 2
    ∧ (rolloverDeployment
        (epidemicRounds 1 healExampleCarrier
          [healExamplePeerY, healExamplePeerZ]
          roundsExampleBatch)).1.prevRoster
      = [4, 5, 6, 7]
    ∧ (epidemicAll
        (rolloverDeployment
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).1
        (rolloverDeployment
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).2
        rolloverExampleBatch).1.base.roster
      = [4, 5, 6, 8]
    ∧ (epidemicAll
        (rolloverDeployment
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).1
        (rolloverDeployment
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).2
        rolloverExampleBatch).2.map
        (fun z => z.base.roster)
      = [[4, 5, 6, 8], [4, 5, 6, 8]]
    ∧ (epidemicAll
        (rolloverDeployment
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).1
        (rolloverDeployment
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).2
        rolloverExampleBatch).1.epoch = 2 := by
  decide
