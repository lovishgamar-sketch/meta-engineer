import EpochRolloverGate

/-! Phase 99: Arbitrarily many epochs — no amnesty
by waiting.

Phase 98 crossed one epoch boundary: rolling a
converged deployment over kept every culprit list
verbatim, so anyone named in the old epoch could
neither approve nor be seated by the new epoch's
winner. That leaves the obvious evasion: wait
longer. If quarantine survived one rollover but
decayed over several — an epoch counter wrapping,
a previous-roster chain forgetting, an adopted
proposal resurfacing — a named culprit could simply
outwait the deployment and return.

This phase removes the "one". `advanceEpochN n`
rolls a state through `n` epoch boundaries and
`rolloverDeploymentN n` rolls a whole deployment.
Headline one (`rolloverN_of_converged`): for any
positive `n`, a converged deployment rolled through
`n` boundaries lands everyone at exactly epoch
`c.epoch + n`, sharing the installed winner's
roster as previous roster, adopted cleared, peer
count unchanged, and still naming exactly the
original total union. Headline two
(`multiEpoch_converges`): a fresh batch judged
after any positive number of rollovers converges by
the same relay into the Phase 96 bundle. Headline
three (`multiEpoch_named_approver_never_installed`,
`multiEpoch_named_seated_never_installed`): for
*every* `n`, including zero, anyone named by anybody
in the original deployment can neither approve nor
be seated by a winner judged after `n` rollovers.
Waiting is not a rehabilitation path; there is
still no forgiveness rule, gated or otherwise, in
this phase.

Honest scope: as in Phase 98, every participant
actually rolling over the same number of times,
the fresh batch reaching everyone, and a winner
existing under the carried union are deployment
assumptions; a peer that rolls a different number
of times does not share the epoch and is simply
not covered. Culprit lists are kept verbatim, so
this also proves no decay, but it does not prove
culprits *should* be kept forever — a gated
rehabilitation rule remains future work and is not
claimed. Modelled ids as in Phases 82/85-98 —
signature binding, Sybil resistance, gossip
delivery and real-digest collision resistance
remain TCB/deployment items. Certificate existence
is not liveness.
-/

/-- Roll one state through `n` epoch boundaries.
    Each step is Phase 98's `advanceEpoch`, so the
    base — roster, threshold, head, culprits,
    alarms — is never touched. -/
def advanceEpochN : Nat → RosterForkState →
    RosterForkState
  | 0, x => x
  | n + 1, x => advanceEpoch (advanceEpochN n x)

/-- The base survives any number of rollovers
    verbatim; in particular culprits never decay. -/
@[simp] theorem advanceEpochN_base
    (n : Nat) (x : RosterForkState) :
    (advanceEpochN n x).base = x.base := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- `n` rollovers advance the epoch by exactly
    `n` — no wrap, no skip, no drift. -/
@[simp] theorem advanceEpochN_epoch
    (n : Nat) (x : RosterForkState) :
    (advanceEpochN n x).epoch = x.epoch + n := by
  induction n with
  | zero => simp [advanceEpochN]
  | succ n ih =>
    show (advanceEpochN n x).epoch + 1
      = x.epoch + (n + 1)
    rw [ih]; omega

/-- After at least one rollover the adopted
    proposal is cleared and stays cleared: an old
    winner cannot resurface in a later epoch. -/
theorem advanceEpochN_adopted
    {n : Nat} (hn : 0 < n) (x : RosterForkState) :
    (advanceEpochN n x).adopted = none := by
  cases n with
  | zero => omega
  | succ n => rfl

/-- After at least one rollover the previous roster
    is the (unchanged) current roster: the
    previous-roster chain does not forget. -/
theorem advanceEpochN_prevRoster
    {n : Nat} (hn : 0 < n) (x : RosterForkState) :
    (advanceEpochN n x).prevRoster = x.base.roster := by
  cases n with
  | zero => omega
  | succ n =>
    show (advanceEpochN n x).base.roster
      = x.base.roster
    rw [advanceEpochN_base]

/-- Roll a whole deployment through `n` epoch
    boundaries. -/
def rolloverDeploymentN (n : Nat)
    (s : RosterForkState × List RosterForkState) :
    RosterForkState × List RosterForkState :=
  (advanceEpochN n s.1, s.2.map (advanceEpochN n))

/-- Any number of rollovers names exactly who was
    named before, for any deployment. -/
theorem totalNamed_rolloverN
    {n : Nat}
    {s : RosterForkState × List RosterForkState}
    {a : Nat} :
    TotalNamed (rolloverDeploymentN n s).1
        (rolloverDeploymentN n s).2 a
      ↔ TotalNamed s.1 s.2 a := by
  constructor
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact Or.inl (by simpa [rolloverDeploymentN] using ha)
    · rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      exact Or.inr ⟨y, hy, by simpa using ha⟩
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact Or.inl (by simpa [rolloverDeploymentN] using ha)
    · exact Or.inr ⟨advanceEpochN n z,
        List.mem_map.mpr ⟨z, hz, rfl⟩, by simpa using ha⟩

/-- Headline one: rolling a converged deployment
    through any positive number of boundaries lands
    everyone at epoch `c.epoch + n` sharing the
    installed winner's roster as previous roster,
    adopted cleared, still naming exactly the
    original total union. -/
theorem rolloverN_of_converged
    {n : Nat} (hn : 0 < n)
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w : RecoveryProposal}
    {ps : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    (hs : EpidemicConverged c xs w ps s) :
    (rolloverDeploymentN n s).1.prevRoster
        = w.newRoster
    ∧ (rolloverDeploymentN n s).1.epoch
        = c.epoch + n
    ∧ (rolloverDeploymentN n s).1.adopted = none
    ∧ (rolloverDeploymentN n s).1.base.roster
        = w.newRoster
    ∧ (rolloverDeploymentN n s).2.length = xs.length
    ∧ (∀ z ∈ (rolloverDeploymentN n s).2,
        z.prevRoster = w.newRoster
        ∧ z.epoch = c.epoch + n
        ∧ z.adopted = none
        ∧ z.base.roster = w.newRoster)
    ∧ (∀ a, a ∈ (rolloverDeploymentN n s).1.base.culprits
        ↔ TotalNamed c xs a)
    ∧ ∀ z ∈ (rolloverDeploymentN n s).2, ∀ a,
        a ∈ z.base.culprits ↔ TotalNamed c xs a := by
  have hprev : (rolloverDeploymentN n s).1.prevRoster
      = w.newRoster := by
    show (advanceEpochN n s.1).prevRoster = w.newRoster
    rw [advanceEpochN_prevRoster hn]
    exact hs.1
  have hepoch : (rolloverDeploymentN n s).1.epoch
      = c.epoch + n := by
    show (advanceEpochN n s.1).epoch = c.epoch + n
    rw [advanceEpochN_epoch, hs.2.2.2.1]
  have hlen : (rolloverDeploymentN n s).2.length
      = xs.length := by
    show (s.2.map (advanceEpochN n)).length
      = xs.length
    rw [List.length_map]
    exact hs.2.2.2.2.2.1
  refine ⟨hprev, hepoch, advanceEpochN_adopted hn s.1,
    by simpa [rolloverDeploymentN] using hs.1, hlen, ?_,
    fun a => by
      simpa [rolloverDeploymentN]
        using hs.2.2.2.2.2.2.2.1 a, ?_⟩
  · intro z hz
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
    have hy' := hs.2.2.2.2.2.2.1 y hy
    refine ⟨?_, ?_, advanceEpochN_adopted hn y,
      by simpa using hy'.1⟩
    · rw [advanceEpochN_prevRoster hn]
      exact hy'.1
    · show (advanceEpochN n y).epoch = c.epoch + n
      rw [advanceEpochN_epoch, hy'.2.2.2.1]
  · intro z hz a
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
    simpa using hs.2.2.2.2.2.2.2.2.1 y hy a

/-- Headline two: a fresh batch judged after any
    positive number of rollovers converges by the
    same relay, landing in the converged bundle for
    the new winner over the rolled deployment. -/
theorem multiEpoch_converges
    {n : Nat} (hn : 0 < n)
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w w₂ : RecoveryProposal}
    {ps qs : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    (hs : EpidemicConverged c xs w ps s)
    (h : winnerList
        (validForkProposals
          (withCulprits (rolloverDeploymentN n s).1
            (mergeAllCulprits
              ((rolloverDeploymentN n s).1.base.culprits
                :: (rolloverDeploymentN n s).2.map
                    fun z => z.base.culprits)))
          qs) = some w₂) :
    EpidemicConverged (rolloverDeploymentN n s).1
      (rolloverDeploymentN n s).2 w₂ qs
      (epidemicAll (rolloverDeploymentN n s).1
        (rolloverDeploymentN n s).2 qs) := by
  have hroll := rolloverN_of_converged hn hs
  have hall : ∀ z ∈ (rolloverDeploymentN n s).2,
      z.prevRoster
        = (rolloverDeploymentN n s).1.prevRoster
      ∧ z.epoch = (rolloverDeploymentN n s).1.epoch := by
    intro z hz
    have hz' := hroll.2.2.2.2.2.1 z hz
    exact ⟨hz'.1.trans hroll.1.symm,
      hz'.2.1.trans hroll.2.1.symm⟩
  exact epidemicAll_converged_step rfl rfl hall rfl
    (fun _ => Iff.rfl) h

/-- Headline three, approver half: for every `n`,
    anyone named by anybody in the original
    deployment can never approve a winner judged
    after `n` rollovers. Waiting does not help. -/
theorem multiEpoch_named_approver_never_installed
    {n : Nat}
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w w₂ p : RecoveryProposal}
    {ps qs : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    {a : Nat}
    (hs : EpidemicConverged c xs w ps s)
    (h : winnerList
        (validForkProposals
          (withCulprits (rolloverDeploymentN n s).1
            (mergeAllCulprits
              ((rolloverDeploymentN n s).1.base.culprits
                :: (rolloverDeploymentN n s).2.map
                    fun z => z.base.culprits)))
          qs) = some w₂)
    (ha : a ∈ p.approvers)
    (hc : TotalNamed c xs a) :
    w₂ ≠ p := by
  apply epidemicAll_named_approver_never_installed
    h ha
  rw [totalNamed_rolloverN]
  exact Or.inl ((hs.2.2.2.2.2.2.2.1 a).mpr hc)

/-- Headline three, seated half: nor can they be
    seated by such a winner, however many epochs
    pass first. -/
theorem multiEpoch_named_seated_never_installed
    {n : Nat}
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w w₂ p : RecoveryProposal}
    {ps qs : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    {a : Nat}
    (hs : EpidemicConverged c xs w ps s)
    (h : winnerList
        (validForkProposals
          (withCulprits (rolloverDeploymentN n s).1
            (mergeAllCulprits
              ((rolloverDeploymentN n s).1.base.culprits
                :: (rolloverDeploymentN n s).2.map
                    fun z => z.base.culprits)))
          qs) = some w₂)
    (ha : a ∈ p.newRoster)
    (hc : TotalNamed c xs a) :
    w₂ ≠ p := by
  apply epidemicAll_named_seated_never_installed
    h ha
  rw [totalNamed_rolloverN]
  exact Or.inl ((hs.2.2.2.2.2.2.2.1 a).mpr hc)

set_option maxRecDepth 16384 in
/-- Concrete instance: Phase 97's deployment,
    converged on `[4, 5, 6, 7]` at epoch 1 naming
    culprits 1, 2 and 3, rolled through three
    boundaries to epoch 4 with previous roster and
    culprits intact; one relay of Phase 98's fresh
    batch then still installs `[4, 5, 6, 8]` on the
    carrier and both peers — three epochs of
    waiting did not seat culprit 1. Checked by
    `decide`. -/
example :
    (rolloverDeploymentN 3
        (epidemicRounds 1 healExampleCarrier
          [healExamplePeerY, healExamplePeerZ]
          roundsExampleBatch)).1.epoch = 4
    ∧ (rolloverDeploymentN 3
        (epidemicRounds 1 healExampleCarrier
          [healExamplePeerY, healExamplePeerZ]
          roundsExampleBatch)).1.prevRoster
      = [4, 5, 6, 7]
    ∧ (epidemicAll
        (rolloverDeploymentN 3
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).1
        (rolloverDeploymentN 3
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).2
        rolloverExampleBatch).1.base.roster
      = [4, 5, 6, 8]
    ∧ (epidemicAll
        (rolloverDeploymentN 3
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).1
        (rolloverDeploymentN 3
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).2
        rolloverExampleBatch).2.map
        (fun z => z.base.roster)
      = [[4, 5, 6, 8], [4, 5, 6, 8]]
    ∧ (epidemicAll
        (rolloverDeploymentN 3
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).1
        (rolloverDeploymentN 3
          (epidemicRounds 1 healExampleCarrier
            [healExamplePeerY, healExamplePeerZ]
            roundsExampleBatch)).2
        rolloverExampleBatch).1.epoch = 4 := by
  decide
