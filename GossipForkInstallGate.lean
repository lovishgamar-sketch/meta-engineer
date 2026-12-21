import ForkInstallGate

/-! Phase 90: Gossip fork-install gate — merge culprits
first, then resolve the batch.

Phase 89 resolved a batch of competing recovery
proposals against the *local* culprit list and left one
seam open by design: two peers holding different culprit
lists can judge the same batch differently. A proposal
whose approvers are exactly the active set under peer
X's culprits may seat or be approved by someone peer Y
has already named, so X installs it while Y refuses it
— the batch itself becomes a fork. Phase 86 avoided
this pairwise by merging culprits before re-judging
(Phase 81 ordering); Phase 90 does the same for the
Phase 89 batch.

`gossipResolveForkList x y ps` first replaces X's
culprit list with the union of X's and Y's
(`unionCulprits`, Phase 78), then runs the Phase 89
batch resolution. The key lemma is that the recovery
rule sees culprits only as a set:
`recoveryOk_eq_of_culprits_mem_eq` — same roster and
same culprit membership give the same verdict, whatever
the list order or duplicates. The two peers compute the
union in opposite orders, but membership is identical,
so both filter the batch to exactly the same valid
sub-batch (`validForkProposals_gossip_eq`) and install
exactly the same winner: same roster, threshold,
adopted proposal and epoch
(`gossipResolve_converges_of_winner`). A proposal
approved by, or seating, a culprit named by *either*
peer can never be installed
(`gossipResolve_peer_named_approver_never_installed`,
`gossipResolve_peer_named_seated_never_installed`),
nobody named by either peer is lost
(`mem_gossipResolve_culprits`), arrival order still
cannot change the outcome (`gossipResolve_perm`), and
gossiping with yourself is exactly Phase 89
(`gossipResolve_self`).

Honest scope: convergence needs a shared previous
roster and epoch and a batch that actually reaches both
peers with at least one proposal valid under the merged
culprits; with no valid proposal each peer keeps its own
roster and only the culprit union is adopted
(`gossipResolve_no_winner`) — this phase does not
invent agreement where no valid recovery exists. Heads
and alarm counters stay local and may differ. Merging
more culprits is not monotone in validity: the active
set shrinks, so a proposal can become valid under the
union that was invalid locally (its approvers are
exactly the smaller active set) — what is proved is
that both peers then judge it the same way, not that
validity only decreases. Approver and roster ids are
modelled ids as in Phases 82/85/86/87/88/89 — signature
binding, Sybil resistance, gossip delivery and
real-digest collision resistance remain TCB/deployment
items. Certificate existence is not liveness.
-/

/-- Replace a state's culprit list, keeping roster,
    threshold, head, alarms, epoch, previous roster and
    adopted proposal verbatim. -/
def withCulprits (x : RosterForkState)
    (cs : List Nat) : RosterForkState :=
  ⟨⟨x.base.roster, x.base.threshold, x.base.head, cs,
      x.base.alarms⟩,
    x.epoch, x.prevRoster, x.adopted⟩

@[simp] theorem withCulprits_roster
    (x : RosterForkState) (cs : List Nat) :
    (withCulprits x cs).base.roster = x.base.roster :=
  rfl

@[simp] theorem withCulprits_threshold
    (x : RosterForkState) (cs : List Nat) :
    (withCulprits x cs).base.threshold
      = x.base.threshold :=
  rfl

@[simp] theorem withCulprits_head
    (x : RosterForkState) (cs : List Nat) :
    (withCulprits x cs).base.head = x.base.head :=
  rfl

@[simp] theorem withCulprits_culprits
    (x : RosterForkState) (cs : List Nat) :
    (withCulprits x cs).base.culprits = cs :=
  rfl

@[simp] theorem withCulprits_alarms
    (x : RosterForkState) (cs : List Nat) :
    (withCulprits x cs).base.alarms = x.base.alarms :=
  rfl

@[simp] theorem withCulprits_epoch
    (x : RosterForkState) (cs : List Nat) :
    (withCulprits x cs).epoch = x.epoch :=
  rfl

@[simp] theorem withCulprits_prevRoster
    (x : RosterForkState) (cs : List Nat) :
    (withCulprits x cs).prevRoster = x.prevRoster :=
  rfl

@[simp] theorem withCulprits_adopted
    (x : RosterForkState) (cs : List Nat) :
    (withCulprits x cs).adopted = x.adopted :=
  rfl

/-- Replacing the culprit list with itself is the
    identity. -/
theorem withCulprits_self (x : RosterForkState) :
    withCulprits x x.base.culprits = x := by
  cases x with
  | mk base epoch prevRoster adopted =>
      cases base
      rfl

/-- Batch fork resolution after gossip: merge the peer's
    culprits into the local list first (Phase 81
    ordering), then run the Phase 89 batch resolution
    against the merged list. -/
def gossipResolveForkList (x y : RosterForkState)
    (ps : List RecoveryProposal) : RosterForkState :=
  resolveForkList
    (withCulprits x
      (unionCulprits x.base.culprits y.base.culprits))
    ps

/-- The active set sees culprits only as a set: same
    roster and same culprit membership give the same
    active list, whatever the order or duplicates. -/
theorem activeSigners_eq_of_culprits_mem_eq
    {roster c1 c2 : List Nat}
    (h : ∀ w, w ∈ c1 ↔ w ∈ c2) :
    activeSigners roster c1
      = activeSigners roster c2 := by
  unfold activeSigners honestSigners
  apply List.filter_congr
  intro w _
  simp [List.contains_eq_mem, h w]

/-- Key lemma: the Phase 82 recovery rule sees culprits
    only as a set. Same roster and same culprit
    membership give the same verdict on every proposal,
    so peers who merged the same culprits in different
    orders judge identically. -/
theorem recoveryOk_eq_of_culprits_mem_eq
    {st1 st2 : UnifiedWitnessState}
    {p : RecoveryProposal}
    (hr : st1.roster = st2.roster)
    (hc : ∀ w, w ∈ st1.culprits ↔ w ∈ st2.culprits) :
    recoveryOk st1 p = recoveryOk st2 p := by
  have hact : activeSigners st1.roster st1.culprits
      = activeSigners st2.roster st2.culprits := by
    rw [hr]
    exact activeSigners_eq_of_culprits_mem_eq hc
  have hcontains :
      (fun w => !(st1.culprits.contains w))
        = (fun w => !(st2.culprits.contains w)) :=
    funext fun w => by
      simp [List.contains_eq_mem, hc w]
  unfold recoveryOk
  rw [hact, hcontains]

/-- Both peers filter the batch to exactly the same
    valid sub-batch: the union is computed in opposite
    orders, but culprit membership — all the recovery
    rule sees — is identical. Needs only a shared
    previous roster. -/
theorem validForkProposals_gossip_eq
    {x y : RosterForkState}
    (hprev : x.prevRoster = y.prevRoster)
    (ps : List RecoveryProposal) :
    validForkProposals
        (withCulprits x
          (unionCulprits x.base.culprits
            y.base.culprits)) ps
      = validForkProposals
          (withCulprits y
            (unionCulprits y.base.culprits
              x.base.culprits)) ps := by
  unfold validForkProposals
  apply List.filter_congr
  intro p _
  apply recoveryOk_eq_of_culprits_mem_eq
  · simp [forkJudgeBase, hprev]
  · intro w
    simp [forkJudgeBase, mem_unionCulprits, or_comm]

/-- Headline: when the merged batch has a winner, both
    peers install exactly the same roster, threshold,
    adopted proposal and epoch, and their culprit lists
    name exactly the same people. Heads and alarm
    counters stay local. -/
theorem gossipResolve_converges_of_winner
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hprev : x.prevRoster = y.prevRoster)
    (hepoch : x.epoch = y.epoch)
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (unionCulprits x.base.culprits
              y.base.culprits)) ps) = some w) :
    (gossipResolveForkList x y ps).base.roster
        = (gossipResolveForkList y x ps).base.roster
      ∧ (gossipResolveForkList x y ps).base.threshold
          = (gossipResolveForkList y x ps).base.threshold
      ∧ (gossipResolveForkList x y ps).adopted
          = (gossipResolveForkList y x ps).adopted
      ∧ (gossipResolveForkList x y ps).epoch
          = (gossipResolveForkList y x ps).epoch
      ∧ ∀ a,
          a ∈ (gossipResolveForkList x y ps).base.culprits
            ↔ a ∈ (gossipResolveForkList y x
                ps).base.culprits := by
  have hv := validForkProposals_gossip_eq hprev ps
  have h' : winnerList
      (validForkProposals
        (withCulprits y
          (unionCulprits y.base.culprits
            x.base.culprits)) ps) = some w := by
    rw [← hv]
    exact h
  unfold gossipResolveForkList
  rw [resolveForkList_of_winner h,
    resolveForkList_of_winner h']
  refine ⟨rfl, rfl, rfl, hepoch, fun a => ?_⟩
  simp [mem_unionCulprits, or_comm]

/-- With no proposal valid under the merged culprits,
    neither peer moves its roster: each keeps its own
    state and adopts only the culprit union. Agreement
    is not invented where no valid recovery exists. -/
theorem gossipResolve_no_winner
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    (hprev : x.prevRoster = y.prevRoster)
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (unionCulprits x.base.culprits
              y.base.culprits)) ps) = none) :
    gossipResolveForkList x y ps
        = withCulprits x
            (unionCulprits x.base.culprits
              y.base.culprits)
      ∧ gossipResolveForkList y x ps
          = withCulprits y
              (unionCulprits y.base.culprits
                x.base.culprits) := by
  have hv := validForkProposals_gossip_eq hprev ps
  have h' : winnerList
      (validForkProposals
        (withCulprits y
          (unionCulprits y.base.culprits
            x.base.culprits)) ps) = none := by
    rw [← hv]
    exact h
  exact ⟨resolveForkList_of_no_winner h,
    resolveForkList_of_no_winner h'⟩

/-- The result's culprit list is exactly the union:
    nobody named by either peer is lost, nobody is
    invented, winner or not. -/
theorem gossipResolve_culprits
    (x y : RosterForkState)
    (ps : List RecoveryProposal) :
    (gossipResolveForkList x y ps).base.culprits
      = unionCulprits x.base.culprits
          y.base.culprits :=
  (resolveForkList_preserves _ _).2.2.2.1

/-- Membership form: after gossip resolution, a culprit
    is named exactly when either peer named them. -/
theorem mem_gossipResolve_culprits
    {x y : RosterForkState}
    {ps : List RecoveryProposal} {a : Nat} :
    a ∈ (gossipResolveForkList x y ps).base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits := by
  rw [gossipResolve_culprits]
  exact mem_unionCulprits

/-- No proposal invalid under the merged culprits is
    ever the installed winner, however canonically
    small its roster is. -/
theorem gossipResolve_invalid_never_installed
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (unionCulprits x.base.culprits
              y.base.culprits)) ps) = some w)
    (hp : ¬ recoveryOk
        (forkJudgeBase
          (withCulprits x
            (unionCulprits x.base.culprits
              y.base.culprits))) p = true) :
    w ≠ p :=
  resolveForkList_invalid_never_installed h hp

/-- A proposal approved by someone the *peer* has named
    can never be installed, even if it was valid against
    the local culprit list alone. This is the divergence
    Phase 89 left open, closed. -/
theorem gossipResolve_peer_named_approver_never_installed
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (unionCulprits x.base.culprits
              y.base.culprits)) ps) = some w)
    (ha : a ∈ p.approvers)
    (hc : a ∈ y.base.culprits) :
    w ≠ p := by
  apply gossipResolve_invalid_never_installed h
  intro hok
  have hact := recovery_approvers_active hok a ha
  rw [mem_activeSigners] at hact
  exact hact.2
    (mem_unionCulprits.mpr (Or.inr hc))

/-- A proposal seating someone the peer has named can
    never be installed either: the merged culprit list
    is what the new roster is checked against. -/
theorem gossipResolve_peer_named_seated_never_installed
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (unionCulprits x.base.culprits
              y.base.culprits)) ps) = some w)
    (ha : a ∈ p.newRoster)
    (hc : a ∈ y.base.culprits) :
    w ≠ p := by
  apply gossipResolve_invalid_never_installed h
  intro hok
  have hfree :=
    (recoveryOk_iff.mp hok).2.2.2.2.2.1 a ha
  exact hfree
    (mem_unionCulprits.mpr (Or.inr hc))

/-- Arrival order still cannot change the installed
    roster or threshold after the culprit merge. -/
theorem gossipResolve_perm
    {x y : RosterForkState}
    {ps ps' : List RecoveryProposal}
    (hperm : List.Perm ps ps') :
    (gossipResolveForkList x y ps).base.roster
        = (gossipResolveForkList x y ps').base.roster
      ∧ (gossipResolveForkList x y ps).base.threshold
          = (gossipResolveForkList x y
              ps').base.threshold :=
  resolveForkList_perm hperm

/-- The installed threshold is a feasible strict
    majority of the installed roster, as in Phase 89. -/
theorem gossipResolve_majority
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (unionCulprits x.base.culprits
              y.base.culprits)) ps) = some w) :
    (gossipResolveForkList x y ps).base.roster.length
        < 2 * (gossipResolveForkList x y
            ps).base.threshold
      ∧ (gossipResolveForkList x y ps).base.threshold
          ≤ (gossipResolveForkList x y
              ps).base.roster.length :=
  resolveForkList_majority h

/-- Gossiping with yourself is exactly the Phase 89
    batch resolution: the union with your own culprit
    list is your own list. -/
theorem gossipResolve_self
    (x : RosterForkState)
    (ps : List RecoveryProposal) :
    gossipResolveForkList x x ps
      = resolveForkList x ps := by
  simp [gossipResolveForkList, unionCulprits_self,
    withCulprits_self]

/-- Concrete instance: previous roster `[1, 2, 3, 4]`,
    epoch 1. Peer X has named culprit 1 only, peer Y
    culprit 2 only. The canonically smallest proposal
    (`[3, 4, 5, 6]`, approvers `[2, 3, 4]`) is valid
    against X's local list — X alone installs it, the
    Phase 89 divergence — but approver 2 is named by Y,
    so after the culprit merge both peers filter it out
    and install `[3, 4, 5, 7]` (approvers `[3, 4]`),
    culprit lists naming `{1, 2}` in opposite orders,
    alarms raised locally. Checked by `decide`. -/
example :
    resolveForkList
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩⟩
        [⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 8], 3, [3, 4]⟩]
      = ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            3⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩⟩
    ∧ gossipResolveForkList
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 8], 3, treeHeadOf [20, 10], [2],
            5⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 8], 3, [3, 4]⟩⟩
        [⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 8], 3, [3, 4]⟩]
      = ⟨⟨[3, 4, 5, 7], 3, treeHeadOf [20, 10], [1, 2],
            3⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 7], 3, [3, 4]⟩⟩
    ∧ gossipResolveForkList
        ⟨⟨[3, 4, 5, 8], 3, treeHeadOf [20, 10], [2],
            5⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 8], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩⟩
        [⟨[3, 4, 5, 8], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩]
      = ⟨⟨[3, 4, 5, 7], 3, treeHeadOf [20, 10], [2, 1],
            6⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 7], 3, [3, 4]⟩⟩ := by
  decide
