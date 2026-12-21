import EpidemicStableGate

/-! Phase 96: Arbitrarily many epidemic rounds, and
late joiners.

Phase 95 proved one re-run of the epidemic relay is
a fixpoint and visit order does not matter. Real
anti-entropy gossip does not run once or twice: it
runs forever, and peers join a deployment that has
already converged. Phase 96 proves both.

Headline one (`epidemicRounds_succ_converged`):
after any positive number of full epidemic rounds,
the carrier and every peer still install exactly
the original total-union winner, keep the original
previous roster and epoch, name exactly the
original total union, and re-judging the same batch
still finds that same winner. So round 1000 is as
stable as round 2 (`epidemicRounds_stable`): no
number of repetitions can resurrect a quarantined
approver or drift the installed roster.

Headline two (`epidemicAll_late_joiner`): a peer
that joins after convergence, naming nobody the
deployment has not already named, cannot change
the winner, and one relay including it brings it
(and keeps everyone else) on the same installed
roster, naming exactly the original total union.
If the late joiner names somebody new, the union
only grows (`totalNamed_cons_mono` — joining never
un-names anyone); if a winner still exists under
the enlarged union, everyone converges on it and
everyone names both the old total and the joiner's
culprits (`epidemicAll_late_joiner_expanded`).

Honest scope: as in Phases 93-95, the schedule
itself — the carrier actually reaching every peer
twice per round, the same batch each round, the
late joiner actually being included in a relay —
is a deployment assumption, not proved here.
Stability covers the installed state and culprit
membership, not local alarm counters or
culprit-list order. A late joiner naming new
culprits may destroy the winner (validity is not
monotone in culprit growth); the expanded theorem
assumes a winner under the enlarged union and
claims nothing when there is none. Modelled ids as
in Phases 82/85-95 — signature binding, Sybil
resistance, gossip delivery and real-digest
collision resistance remain TCB/deployment items.
Certificate existence is not liveness.
-/

/-- The converged deployment state, as one bundle:
    carrier and every peer install `w`, keep the
    original previous roster and epoch, name
    exactly the original total union, the peer
    count is unchanged, and re-judging the same
    batch against this state finds `w` again. -/
def EpidemicConverged
    (c : RosterForkState)
    (xs : List RosterForkState)
    (w : RecoveryProposal)
    (ps : List RecoveryProposal)
    (s : RosterForkState × List RosterForkState) :
    Prop :=
  s.1.base.roster = w.newRoster
  ∧ s.1.base.threshold = w.newThreshold
  ∧ s.1.adopted = some w
  ∧ s.1.epoch = c.epoch
  ∧ s.1.prevRoster = c.prevRoster
  ∧ s.2.length = xs.length
  ∧ (∀ z ∈ s.2,
      z.base.roster = w.newRoster
      ∧ z.base.threshold = w.newThreshold
      ∧ z.adopted = some w
      ∧ z.epoch = c.epoch
      ∧ z.prevRoster = c.prevRoster)
  ∧ (∀ a, a ∈ s.1.base.culprits
      ↔ TotalNamed c xs a)
  ∧ (∀ z ∈ s.2, ∀ a,
      a ∈ z.base.culprits ↔ TotalNamed c xs a)
  ∧ winnerList
      (validForkProposals
        (withCulprits s.1
          (mergeAllCulprits
            (s.1.base.culprits
              :: s.2.map fun z => z.base.culprits)))
        ps) = some w

/-- One epidemic relay from any state that shares
    the original previous roster and epoch, names
    (in total) exactly the original total union,
    and whose total-union winner is `w`, lands in
    the converged bundle. This is the induction
    step for arbitrarily many rounds. -/
theorem epidemicAll_converged_step
    {c u : RosterForkState}
    {xs ys : List RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hprev : u.prevRoster = c.prevRoster)
    (hepoch : u.epoch = c.epoch)
    (hall : ∀ y ∈ ys, y.prevRoster = u.prevRoster
      ∧ y.epoch = u.epoch)
    (hlen : ys.length = xs.length)
    (hcul : ∀ a, TotalNamed u ys a
      ↔ TotalNamed c xs a)
    (h : winnerList
        (validForkProposals
          (withCulprits u
            (mergeAllCulprits
              (u.base.culprits
                :: ys.map fun z => z.base.culprits)))
          ps) = some w) :
    EpidemicConverged c xs w ps
      (epidemicAll u ys ps) := by
  have hconv := epidemicAll_converges_of_winner hall h
  have hculprits := epidemicAll_culprits u ys ps
  have hcarrierprev :
      (epidemicAll u ys ps).1.prevRoster
        = c.prevRoster :=
    ((relayForward_carrier_prevRoster _ _ ps).trans
      ((gossipResolveAll_prevRoster _ [] ps).trans
        (relayForward_carrier_prevRoster u ys ps))).trans
      hprev
  refine ⟨hconv.1, hconv.2.1, hconv.2.2.1,
    hconv.2.2.2.1.trans hepoch, hcarrierprev,
    (epidemicAll_peers_length u ys ps).trans hlen,
    fun z hz =>
      let hz' := hconv.2.2.2.2 z hz
      let hshared := epidemicAll_peers_shared hall hz
      ⟨hz'.1, hz'.2.1, hz'.2.2.1,
        hz'.2.2.2.trans hepoch,
        hshared.1.trans hcarrierprev⟩,
    fun a => (hculprits.1 a).trans (hcul a),
    fun z hz a =>
      (hculprits.2 z hz a).trans (hcul a),
    winner_total_epidemicAll h⟩

/-- `n` full epidemic rounds: each round the carrier
    walks the current peer list twice, same batch. -/
def epidemicRounds :
    Nat → RosterForkState → List RosterForkState
      → List RecoveryProposal
      → RosterForkState × List RosterForkState
  | 0, c, xs, _ => (c, xs)
  | n + 1, c, xs, ps =>
      let s := epidemicRounds n c xs ps
      epidemicAll s.1 s.2 ps

/-- Headline one: after any positive number of
    epidemic rounds the deployment is still in the
    converged bundle for the original winner —
    same roster, threshold, adopted proposal,
    epoch and previous roster everywhere, exactly
    the original total union named everywhere, and
    the same winner re-judged. Repetition cannot
    drift or resurrect. -/
theorem epidemicRounds_succ_converged
    {c : RosterForkState}
    {xs : List RosterForkState}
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
          ps) = some w)
    (n : Nat) :
    EpidemicConverged c xs w ps
      (epidemicRounds (n + 1) c xs ps) := by
  induction n with
  | zero =>
      exact epidemicAll_converged_step rfl rfl hall rfl
        (fun _ => Iff.rfl) h
  | succ n ih =>
      have hcul : ∀ a,
          TotalNamed (epidemicRounds (n + 1) c xs ps).1
              (epidemicRounds (n + 1) c xs ps).2 a
            ↔ TotalNamed c xs a := by
        intro a
        constructor
        · rintro (ha | ⟨z, hz, ha⟩)
          · exact (ih.2.2.2.2.2.2.2.1 a).mp ha
          · exact (ih.2.2.2.2.2.2.2.2.1 z hz a).mp ha
        · intro ha
          exact Or.inl
            ((ih.2.2.2.2.2.2.2.1 a).mpr ha)
      exact epidemicAll_converged_step
        ih.2.2.2.2.1 ih.2.2.2.1
        (fun z hz =>
          let hz' := ih.2.2.2.2.2.2.1 z hz
          ⟨hz'.2.2.2.2.trans ih.2.2.2.2.1.symm,
            hz'.2.2.2.1.trans ih.2.2.2.1.symm⟩)
        ih.2.2.2.2.2.1 hcul ih.2.2.2.2.2.2.2.2.2

/-- Any two positive round counts agree on the
    installed state: the carrier roster, threshold,
    adopted proposal and epoch after `m + 1` rounds
    equal those after `n + 1` rounds, and every peer
    in either run installs the same winner. -/
theorem epidemicRounds_stable
    {c : RosterForkState}
    {xs : List RosterForkState}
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
          ps) = some w)
    (m n : Nat) :
    (epidemicRounds (m + 1) c xs ps).1.base.roster
        = (epidemicRounds (n + 1) c xs ps).1.base.roster
    ∧ (epidemicRounds (m + 1) c xs ps).1.base.threshold
        = (epidemicRounds (n + 1) c xs ps).1.base.threshold
    ∧ (epidemicRounds (m + 1) c xs ps).1.adopted
        = (epidemicRounds (n + 1) c xs ps).1.adopted
    ∧ (epidemicRounds (m + 1) c xs ps).1.epoch
        = (epidemicRounds (n + 1) c xs ps).1.epoch
    ∧ (∀ z ∈ (epidemicRounds (m + 1) c xs ps).2,
        z.base.roster = w.newRoster
        ∧ z.adopted = some w)
    ∧ ∀ z ∈ (epidemicRounds (n + 1) c xs ps).2,
        z.base.roster = w.newRoster
        ∧ z.adopted = some w := by
  have hm := epidemicRounds_succ_converged hall h m
  have hn := epidemicRounds_succ_converged hall h n
  exact ⟨hm.1.trans hn.1.symm,
    hm.2.1.trans hn.2.1.symm,
    hm.2.2.1.trans hn.2.2.1.symm,
    hm.2.2.2.1.trans hn.2.2.2.1.symm,
    fun z hz =>
      let hz' := hm.2.2.2.2.2.2.1 z hz
      ⟨hz'.1, hz'.2.2.1⟩,
    fun z hz =>
      let hz' := hn.2.2.2.2.2.2.1 z hz
      ⟨hz'.1, hz'.2.2.1⟩⟩

/-- Adding a peer never un-names anyone: the total
    union only grows when a peer joins. -/
theorem totalNamed_cons_mono
    {c y : RosterForkState}
    {xs : List RosterForkState} {a : Nat}
    (ha : TotalNamed c xs a) :
    TotalNamed c (y :: xs) a := by
  rcases ha with ha | ⟨z, hz, ha⟩
  · exact Or.inl ha
  · exact Or.inr ⟨z, List.mem_cons_of_mem y hz, ha⟩

/-- A joiner naming only people already named does
    not change the total union at all. -/
theorem totalNamed_cons_of_subset
    {c y : RosterForkState}
    {xs : List RosterForkState}
    (hsub : ∀ a ∈ y.base.culprits, TotalNamed c xs a)
    (a : Nat) :
    TotalNamed c (y :: xs) a ↔ TotalNamed c xs a := by
  constructor
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact Or.inl ha
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hsub a ha
      · exact Or.inr ⟨z, hz, ha⟩
  · exact totalNamed_cons_mono

/-- Such a joiner cannot change the winner either:
    the total-union winner with the joiner included
    is literally the winner without it. -/
theorem winner_total_cons_of_subset
    {c y : RosterForkState}
    {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    (hsub : ∀ a ∈ y.base.culprits, TotalNamed c xs a) :
    winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: (y :: xs).map
                    fun z => z.base.culprits)))
          ps)
      = winnerList
          (validForkProposals
            (withCulprits c
              (mergeAllCulprits
                (c.base.culprits
                  :: xs.map fun z => z.base.culprits)))
            ps) :=
  winnerList_gossipResolveAll_eq_of_mem_eq rfl
    (fun a => by
      rw [mem_mergeAll_total, mem_mergeAll_total]
      exact totalNamed_cons_of_subset hsub a)

/-- Headline two: a late joiner that names nobody
    new catches up in one relay and moves nobody.
    Carrier and every peer (the joiner included)
    install the original winner and name exactly
    the original total union; the peer count grows
    by exactly one. -/
theorem epidemicAll_late_joiner
    {c y : RosterForkState}
    {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hall : ∀ z ∈ xs, z.prevRoster = c.prevRoster
      ∧ z.epoch = c.epoch)
    (hy : y.prevRoster = c.prevRoster
      ∧ y.epoch = c.epoch)
    (hsub : ∀ a ∈ y.base.culprits, TotalNamed c xs a)
    (h : winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w) :
    (epidemicAll c (y :: xs) ps).1.base.roster
        = w.newRoster
    ∧ (epidemicAll c (y :: xs) ps).1.base.threshold
        = w.newThreshold
    ∧ (epidemicAll c (y :: xs) ps).1.adopted = some w
    ∧ (epidemicAll c (y :: xs) ps).1.epoch = c.epoch
    ∧ (epidemicAll c (y :: xs) ps).2.length
        = xs.length + 1
    ∧ (∀ z ∈ (epidemicAll c (y :: xs) ps).2,
        z.base.roster = w.newRoster
        ∧ z.base.threshold = w.newThreshold
        ∧ z.adopted = some w
        ∧ z.epoch = c.epoch)
    ∧ (∀ a,
        a ∈ (epidemicAll c (y :: xs) ps).1.base.culprits
          ↔ TotalNamed c xs a)
    ∧ ∀ z ∈ (epidemicAll c (y :: xs) ps).2, ∀ a,
        a ∈ z.base.culprits ↔ TotalNamed c xs a := by
  have hall' : ∀ z ∈ y :: xs,
      z.prevRoster = c.prevRoster
        ∧ z.epoch = c.epoch := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hall z hz
  have h' : winnerList
      (validForkProposals
        (withCulprits c
          (mergeAllCulprits
            (c.base.culprits
              :: (y :: xs).map
                  fun z => z.base.culprits)))
        ps) = some w := by
    rw [winner_total_cons_of_subset hsub]
    exact h
  have hconv := epidemicAll_converges_of_winner hall' h'
  have hculprits := epidemicAll_culprits c (y :: xs) ps
  exact ⟨hconv.1, hconv.2.1, hconv.2.2.1,
    hconv.2.2.2.1,
    epidemicAll_peers_length c (y :: xs) ps,
    hconv.2.2.2.2,
    fun a => (hculprits.1 a).trans
      (totalNamed_cons_of_subset hsub a),
    fun z hz a => (hculprits.2 z hz a).trans
      (totalNamed_cons_of_subset hsub a)⟩

/-- A late joiner naming somebody new: if a winner
    still exists under the enlarged union, everyone
    converges on that winner, and everyone names
    the whole old total and everything the joiner
    named. Nothing is claimed when the enlarged
    union has no winner. -/
theorem epidemicAll_late_joiner_expanded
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
    (epidemicAll c (y :: xs) ps).1.base.roster
        = w.newRoster
    ∧ (∀ z ∈ (epidemicAll c (y :: xs) ps).2,
        z.base.roster = w.newRoster
        ∧ z.adopted = some w)
    ∧ (∀ a, TotalNamed c xs a →
        a ∈ (epidemicAll c (y :: xs) ps).1.base.culprits)
    ∧ (∀ a ∈ y.base.culprits,
        a ∈ (epidemicAll c (y :: xs) ps).1.base.culprits)
    ∧ ∀ z ∈ (epidemicAll c (y :: xs) ps).2,
        (∀ a, TotalNamed c xs a → a ∈ z.base.culprits)
        ∧ ∀ a ∈ y.base.culprits,
            a ∈ z.base.culprits := by
  have hall' : ∀ z ∈ y :: xs,
      z.prevRoster = c.prevRoster
        ∧ z.epoch = c.epoch := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hall z hz
  have hconv := epidemicAll_converges_of_winner hall' h
  have hculprits := epidemicAll_culprits c (y :: xs) ps
  have hyNamed : ∀ a ∈ y.base.culprits,
      TotalNamed c (y :: xs) a :=
    fun a ha => Or.inr ⟨y, List.mem_cons_self, ha⟩
  exact ⟨hconv.1,
    fun z hz =>
      let hz' := hconv.2.2.2.2 z hz
      ⟨hz'.1, hz'.2.2.1⟩,
    fun a ha => (hculprits.1 a).mpr
      (totalNamed_cons_mono ha),
    fun a ha => (hculprits.1 a).mpr (hyNamed a ha),
    fun z hz =>
      ⟨fun a ha => (hculprits.2 z hz a).mpr
          (totalNamed_cons_mono ha),
        fun a ha => (hculprits.2 z hz a).mpr
          (hyNamed a ha)⟩⟩

/-- Concrete deployment for the example below:
    Phase 94's carrier and peers, previous roster
    `[1, 2, 3, 4]`, culprits 1, 2 and 3. -/
def roundsExampleCarrier : RosterForkState :=
  ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1], 2⟩,
    1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩

def roundsExamplePeers : List RosterForkState :=
  [⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2], 5⟩,
      1, [1, 2, 3, 4],
      some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩,
    ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [3], 7⟩,
      1, [1, 2, 3, 4],
      some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩]

/-- A stale late joiner: still on the old roster,
    naming culprit 2, whom the deployment already
    names. -/
def roundsExampleJoiner : RosterForkState :=
  ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2], 9⟩,
    1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩

def roundsExampleBatch : List RecoveryProposal :=
  [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
    ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
    ⟨[4, 5, 6, 7], 3, [4]⟩]

set_option maxRecDepth 16384 in
/-- Concrete instance: five full rounds still install
    `[4, 5, 6, 7]` on carrier and both peers, and
    one relay including the stale late joiner brings
    all three peers onto `[4, 5, 6, 7]`. Checked by
    `decide`. -/
example :
    (epidemicRounds 5 roundsExampleCarrier
        roundsExamplePeers roundsExampleBatch).1.base.roster
      = [4, 5, 6, 7]
    ∧ (epidemicRounds 5 roundsExampleCarrier
        roundsExamplePeers roundsExampleBatch).2.map
        (fun z => z.base.roster)
      = [[4, 5, 6, 7], [4, 5, 6, 7]]
    ∧ (epidemicAll roundsExampleCarrier
        (roundsExampleJoiner :: roundsExamplePeers)
        roundsExampleBatch).1.base.roster
      = [4, 5, 6, 7]
    ∧ (epidemicAll roundsExampleCarrier
        (roundsExampleJoiner :: roundsExamplePeers)
        roundsExampleBatch).2.map
        (fun z => z.base.roster)
      = [[4, 5, 6, 7], [4, 5, 6, 7], [4, 5, 6, 7]] := by
  decide
