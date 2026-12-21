import MultiEpochGate

/-! Phase 100: Epoch catch-up — a lagging peer
heals exactly, an ahead peer never rolls back.

Phases 98-99 rolled a converged deployment through
one, then arbitrarily many, epoch boundaries with
culprit lists intact — but both assumed every
participant rolled the *same* number of times. A
peer that was offline for some boundaries does not
share the deployment's epoch or previous roster, so
the convergence hypotheses simply fail for it; an
operator's only options were to exclude it or to
trust a hand-repaired state.

This phase removes that assumption for the lagging
direction. The missing algebra is composition:
rolling `m` boundaries and then `n` more is
*literally* rolling `m + n` (`advanceEpochN_add`),
so a peer that rolled `m ≤ n` boundaries and then
catches up to the deployment epoch lands in exactly
the state it would have had rolling all `n`
(`catchUpEpoch_advanceEpochN`) — same base, same
culprit list, same previous roster, adopted cleared.
Nothing is re-judged and nothing is forgiven:
catch-up is pure epoch arithmetic on an untouched
base. Headline (`lagging_peer_catches_up`,
`epochCatchUp_converges`): a lagging peer of a
converged deployment catches up into the rolled
deployment's bundle, and one relay of a fresh batch
over carrier + rolled peers + caught-up peer
converges, still naming exactly the original total
union, so anyone originally named can still neither
approve nor be seated
(`epochCatchUp_named_approver_never_installed`,
`epochCatchUp_named_seated_never_installed`).

The other direction is impossible, and proved so:
epochs only move forward
(`advanceEpochN_epoch_ge`), rolling zero boundaries
is the only way to stay put
(`advanceEpochN_eq_self_iff`), and `catchUpEpoch`
refuses to roll an ahead peer back — it is the
identity at or past the target
(`catchUpEpoch_of_ge`). A peer ahead of the
deployment cannot be repaired by catch-up; the
deployment must catch up to it. Catch-up is also
idempotent (`catchUpEpoch_idempotent`): running it
twice changes nothing the second time.

Honest scope: catch-up repairs epoch skew only for
a peer whose base is the converged base — a peer
that missed a *roster-changing* convergence (not
just rollovers) has a different base, and no epoch
arithmetic fixes that; it must rejoin through the
relay/partition-heal path of Phases 93-97. That the
lagging peer actually runs catch-up, the fresh batch
reaching everyone, and a winner existing under the
carried union remain deployment assumptions.
Culprits are kept verbatim, so still no gated
rehabilitation rule exists and none is claimed.
Modelled ids as in Phases 82/85-99 — signature
binding, Sybil resistance, gossip delivery and
real-digest collision resistance remain
TCB/deployment items. Certificate existence is not
liveness.
-/

/-- Composition of rollovers: rolling `m` boundaries
    and then `n` more is literally rolling `m + n`.
    This is the algebra Phases 98-99 were missing. -/
theorem advanceEpochN_add (m n : Nat)
    (x : RosterForkState) :
    advanceEpochN (m + n) x
      = advanceEpochN n (advanceEpochN m x) := by
  induction n with
  | zero => simp [advanceEpochN]
  | succ n ih =>
    have h : m + (n + 1) = (m + n) + 1 := by omega
    rw [h]
    show advanceEpoch (advanceEpochN (m + n) x)
      = advanceEpoch (advanceEpochN n
          (advanceEpochN m x))
    rw [ih]

/-- Rollovers commute: the order in which two
    batches of boundaries are applied is irrelevant. -/
theorem advanceEpochN_comm (m n : Nat)
    (x : RosterForkState) :
    advanceEpochN m (advanceEpochN n x)
      = advanceEpochN n (advanceEpochN m x) := by
  rw [← advanceEpochN_add, ← advanceEpochN_add,
    Nat.add_comm]

/-- Epochs only move forward: no rollover sequence
    brings a state to an earlier epoch. -/
theorem advanceEpochN_epoch_ge (n : Nat)
    (x : RosterForkState) :
    x.epoch ≤ (advanceEpochN n x).epoch := by
  rw [advanceEpochN_epoch]; omega

/-- Rolling zero boundaries is the only way to stay
    put: any positive rollover changes the state. -/
theorem advanceEpochN_eq_self_iff (n : Nat)
    (x : RosterForkState) :
    advanceEpochN n x = x ↔ n = 0 := by
  constructor
  · intro h
    have he := congrArg RosterForkState.epoch h
    rw [advanceEpochN_epoch] at he
    omega
  · intro h; rw [h]; rfl

/-- An ahead peer can never be rolled back to an
    earlier target epoch by any rollover sequence. -/
theorem advanceEpochN_epoch_ne_of_lt {n : Nat}
    {x : RosterForkState} {target : Nat}
    (h : target < x.epoch) :
    (advanceEpochN n x).epoch ≠ target := by
  have hge := advanceEpochN_epoch_ge n x
  omega

/-- Catch a state up to `target` epoch: roll exactly
    the missing boundaries. At or past the target this
    is the identity — catch-up never rolls back. The
    base (roster, threshold, head, culprits, alarms)
    is untouched either way. -/
def catchUpEpoch (target : Nat)
    (x : RosterForkState) : RosterForkState :=
  advanceEpochN (target - x.epoch) x

/-- Catch-up never touches the base; in particular
    the culprit list is kept verbatim. -/
@[simp] theorem catchUpEpoch_base (target : Nat)
    (x : RosterForkState) :
    (catchUpEpoch target x).base = x.base :=
  advanceEpochN_base _ x

/-- A lagging (or current) state lands exactly on
    the target epoch — no undershoot, no overshoot. -/
theorem catchUpEpoch_epoch_of_le {target : Nat}
    {x : RosterForkState} (h : x.epoch ≤ target) :
    (catchUpEpoch target x).epoch = target := by
  show (advanceEpochN (target - x.epoch) x).epoch
    = target
  rw [advanceEpochN_epoch]; omega

/-- Catch-up refuses to roll back: at or past the
    target it is the identity. An ahead peer must be
    caught up *to*, never repaired downwards. -/
theorem catchUpEpoch_of_ge {target : Nat}
    {x : RosterForkState} (h : target ≤ x.epoch) :
    catchUpEpoch target x = x := by
  show advanceEpochN (target - x.epoch) x = x
  have : target - x.epoch = 0 := by omega
  rw [this]; rfl

/-- Catch-up is idempotent: running it a second time
    to the same target changes nothing. -/
theorem catchUpEpoch_idempotent (target : Nat)
    (x : RosterForkState) :
    catchUpEpoch target (catchUpEpoch target x)
      = catchUpEpoch target x := by
  by_cases h : x.epoch ≤ target
  · apply catchUpEpoch_of_ge
    rw [catchUpEpoch_epoch_of_le h]
    exact Nat.le_refl target
  · have hge : target ≤ x.epoch := by omega
    rw [catchUpEpoch_of_ge hge,
      catchUpEpoch_of_ge hge]

/-- Headline algebra: a state that rolled `m ≤ n`
    boundaries and then catches up to epoch
    `x.epoch + n` is *literally* the state that
    rolled all `n` — catch-up reconstructs the
    never-lagging state exactly, not an approximation
    of it. -/
theorem catchUpEpoch_advanceEpochN {m n : Nat}
    (h : m ≤ n) (x : RosterForkState) :
    catchUpEpoch (x.epoch + n) (advanceEpochN m x)
      = advanceEpochN n x := by
  show advanceEpochN
      (x.epoch + n - (advanceEpochN m x).epoch)
      (advanceEpochN m x) = advanceEpochN n x
  rw [advanceEpochN_epoch]
  have hsub : x.epoch + n - (x.epoch + m) = n - m := by
    omega
  rw [hsub, ← advanceEpochN_add]
  have : m + (n - m) = n := by omega
  rw [this]

/-- Headline one: a lagging peer of a converged
    deployment — rolled `m ≤ n` of the deployment's
    `n` boundaries — catches up into exactly the
    rolled deployment's peer bundle: installed roster
    as previous roster, deployment epoch, adopted
    cleared, culprits still exactly the original
    total union. -/
theorem lagging_peer_catches_up
    {n m : Nat} (hn : 0 < n) (hm : m ≤ n)
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w : RecoveryProposal}
    {ps : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    {y : RosterForkState}
    (hs : EpidemicConverged c xs w ps s)
    (hy : y ∈ s.2) :
    catchUpEpoch (c.epoch + n) (advanceEpochN m y)
        = advanceEpochN n y
    ∧ (catchUpEpoch (c.epoch + n)
        (advanceEpochN m y)).prevRoster = w.newRoster
    ∧ (catchUpEpoch (c.epoch + n)
        (advanceEpochN m y)).epoch = c.epoch + n
    ∧ (catchUpEpoch (c.epoch + n)
        (advanceEpochN m y)).adopted = none
    ∧ (catchUpEpoch (c.epoch + n)
        (advanceEpochN m y)).base.roster = w.newRoster
    ∧ ∀ a, a ∈ (catchUpEpoch (c.epoch + n)
          (advanceEpochN m y)).base.culprits
        ↔ TotalNamed c xs a := by
  have hyepoch : y.epoch = c.epoch :=
    (hs.2.2.2.2.2.2.1 y hy).2.2.2.1
  have heq : catchUpEpoch (c.epoch + n)
        (advanceEpochN m y) = advanceEpochN n y := by
    rw [← hyepoch]
    exact catchUpEpoch_advanceEpochN hm y
  have hmem : advanceEpochN n y
      ∈ (rolloverDeploymentN n s).2 :=
    List.mem_map.mpr ⟨y, hy, rfl⟩
  have hroll := rolloverN_of_converged hn hs
  have hpeer := hroll.2.2.2.2.2.1 _ hmem
  refine ⟨heq, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [heq]
  · exact hpeer.1
  · exact hpeer.2.1
  · exact hpeer.2.2.1
  · exact hpeer.2.2.2
  · exact hroll.2.2.2.2.2.2.2 _ hmem

/-- The enlarged deployment — rolled carrier, rolled
    peers, plus one caught-up lagging peer — names
    exactly who the original deployment named.
    Catch-up introduces no new names and drops none. -/
theorem totalNamed_rolloverN_append_catchUp
    {n m : Nat} (hn : 0 < n) (hm : m ≤ n)
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w : RecoveryProposal}
    {ps : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    {y : RosterForkState}
    (hs : EpidemicConverged c xs w ps s)
    (hy : y ∈ s.2) (a : Nat) :
    TotalNamed (rolloverDeploymentN n s).1
        ((rolloverDeploymentN n s).2
          ++ [catchUpEpoch (c.epoch + n)
              (advanceEpochN m y)]) a
      ↔ TotalNamed c xs a := by
  have hroll := rolloverN_of_converged hn hs
  have hcatch := lagging_peer_catches_up hn hm hs hy
  constructor
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact (hroll.2.2.2.2.2.2.1 a).mp ha
    · rw [List.mem_append] at hz
      rcases hz with hz | hz
      · exact (hroll.2.2.2.2.2.2.2 z hz a).mp ha
      · rw [List.mem_singleton] at hz
        rw [hz] at ha
        exact (hcatch.2.2.2.2.2 a).mp ha
  · intro ha
    exact Or.inl ((hroll.2.2.2.2.2.2.1 a).mpr ha)

/-- Headline two: after catch-up, one relay of a
    fresh batch over carrier + rolled peers + the
    caught-up peer converges into the Phase 96
    bundle for the new winner. Epoch skew, once
    healed, needs no further trust. -/
theorem epochCatchUp_converges
    {n m : Nat} (hn : 0 < n) (hm : m ≤ n)
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w w₂ : RecoveryProposal}
    {ps qs : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    {y : RosterForkState}
    (hs : EpidemicConverged c xs w ps s)
    (hy : y ∈ s.2)
    (h : winnerList
        (validForkProposals
          (withCulprits (rolloverDeploymentN n s).1
            (mergeAllCulprits
              ((rolloverDeploymentN n s).1.base.culprits
                :: ((rolloverDeploymentN n s).2
                    ++ [catchUpEpoch (c.epoch + n)
                        (advanceEpochN m y)]).map
                    fun z => z.base.culprits)))
          qs) = some w₂) :
    EpidemicConverged (rolloverDeploymentN n s).1
      ((rolloverDeploymentN n s).2
        ++ [catchUpEpoch (c.epoch + n)
            (advanceEpochN m y)]) w₂ qs
      (epidemicAll (rolloverDeploymentN n s).1
        ((rolloverDeploymentN n s).2
          ++ [catchUpEpoch (c.epoch + n)
              (advanceEpochN m y)]) qs) := by
  have hroll := rolloverN_of_converged hn hs
  have hcatch := lagging_peer_catches_up hn hm hs hy
  have hall : ∀ z ∈ (rolloverDeploymentN n s).2
        ++ [catchUpEpoch (c.epoch + n)
            (advanceEpochN m y)],
      z.prevRoster
        = (rolloverDeploymentN n s).1.prevRoster
      ∧ z.epoch = (rolloverDeploymentN n s).1.epoch := by
    intro z hz
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · have hz' := hroll.2.2.2.2.2.1 z hz
      exact ⟨hz'.1.trans hroll.1.symm,
        hz'.2.1.trans hroll.2.1.symm⟩
    · rw [List.mem_singleton] at hz
      rw [hz]
      exact ⟨hcatch.2.1.trans hroll.1.symm,
        hcatch.2.2.1.trans hroll.2.1.symm⟩
  exact epidemicAll_converged_step rfl rfl hall rfl
    (fun _ => Iff.rfl) h

/-- Headline three, approver half: healing epoch
    skew is not an amnesty either — anyone named by
    anybody in the original deployment can never
    approve the post-catch-up winner. -/
theorem epochCatchUp_named_approver_never_installed
    {n m : Nat} (hn : 0 < n) (hm : m ≤ n)
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w w₂ p : RecoveryProposal}
    {ps qs : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    {y : RosterForkState}
    {a : Nat}
    (hs : EpidemicConverged c xs w ps s)
    (hy : y ∈ s.2)
    (h : winnerList
        (validForkProposals
          (withCulprits (rolloverDeploymentN n s).1
            (mergeAllCulprits
              ((rolloverDeploymentN n s).1.base.culprits
                :: ((rolloverDeploymentN n s).2
                    ++ [catchUpEpoch (c.epoch + n)
                        (advanceEpochN m y)]).map
                    fun z => z.base.culprits)))
          qs) = some w₂)
    (ha : a ∈ p.approvers)
    (hc : TotalNamed c xs a) :
    w₂ ≠ p := by
  apply epidemicAll_named_approver_never_installed
    h ha
  rw [totalNamed_rolloverN_append_catchUp hn hm hs hy]
  exact hc

/-- Headline three, seated half: nor can they be
    seated by the post-catch-up winner. -/
theorem epochCatchUp_named_seated_never_installed
    {n m : Nat} (hn : 0 < n) (hm : m ≤ n)
    {c : RosterForkState}
    {xs : List RosterForkState}
    {w w₂ p : RecoveryProposal}
    {ps qs : List RecoveryProposal}
    {s : RosterForkState × List RosterForkState}
    {y : RosterForkState}
    {a : Nat}
    (hs : EpidemicConverged c xs w ps s)
    (hy : y ∈ s.2)
    (h : winnerList
        (validForkProposals
          (withCulprits (rolloverDeploymentN n s).1
            (mergeAllCulprits
              ((rolloverDeploymentN n s).1.base.culprits
                :: ((rolloverDeploymentN n s).2
                    ++ [catchUpEpoch (c.epoch + n)
                        (advanceEpochN m y)]).map
                    fun z => z.base.culprits)))
          qs) = some w₂)
    (ha : a ∈ p.newRoster)
    (hc : TotalNamed c xs a) :
    w₂ ≠ p := by
  apply epidemicAll_named_seated_never_installed
    h ha
  rw [totalNamed_rolloverN_append_catchUp hn hm hs hy]
  exact hc

/-- Concrete converged deployment for the catch-up
    instance: Phase 97's, converged on `[4, 5, 6, 7]`
    at epoch 1 naming culprits 1, 2 and 3. -/
def catchUpExampleDeployment :
    RosterForkState × List RosterForkState :=
  epidemicRounds 1 healExampleCarrier
    [healExamplePeerY, healExamplePeerZ]
    roundsExampleBatch

/-- The lagging peer: the second converged peer,
    rolled only one of the deployment's three epoch
    boundaries, so it sits at epoch 2 while the
    deployment is at epoch 4. -/
def laggingExamplePeer : List RosterForkState :=
  match catchUpExampleDeployment.2 with
  | [_, z] => [advanceEpochN 1 z]
  | _ => []

/-- Carrier rolled all three boundaries; first peer
    rolled all three; second peer rolled one and then
    caught up to epoch 4. -/
def catchUpExamplePeers : List RosterForkState :=
  match catchUpExampleDeployment.2 with
  | [y, z] =>
    [advanceEpochN 3 y,
      catchUpEpoch 4 (advanceEpochN 1 z)]
  | _ => []

set_option maxRecDepth 16384 in
/-- Concrete instance: the lagging peer sits at epoch
    2, catch-up lands it at epoch 4 alongside the
    carrier and the fully-rolled peer, and one relay
    of Phase 98's fresh batch then installs
    `[4, 5, 6, 8]` on carrier and both peers at
    epoch 4 — skew healed, culprit 1 still not
    seated. Checked by `decide`. -/
example :
    laggingExamplePeer.map (fun z => z.epoch) = [2]
    ∧ (advanceEpochN 3 catchUpExampleDeployment.1).epoch
      = 4
    ∧ catchUpExamplePeers.map (fun z => z.epoch)
      = [4, 4]
    ∧ ((epidemicAll
        (advanceEpochN 3 catchUpExampleDeployment.1)
        catchUpExamplePeers
        rolloverExampleBatch).1.base.roster)
      = [4, 5, 6, 8]
    ∧ (epidemicAll
        (advanceEpochN 3 catchUpExampleDeployment.1)
        catchUpExamplePeers rolloverExampleBatch).2.map
        (fun z => z.base.roster)
      = [[4, 5, 6, 8], [4, 5, 6, 8]]
    ∧ (epidemicAll
        (advanceEpochN 3 catchUpExampleDeployment.1)
        catchUpExamplePeers rolloverExampleBatch).1.epoch
      = 4 := by
  decide
