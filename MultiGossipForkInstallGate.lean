import GossipForkInstallGate

/-! Phase 91: Multi-peer gossip fork-install gate —
merge culprits from any number of peers, then resolve.

Phase 90 merged exactly one peer's culprit list before
resolving a batch of competing recovery proposals. A
real deployment gossips with many peers, in whatever
order their messages arrive, and each peer may have
heard from a different subset. Phase 91 generalises:
`gossipResolveAll x css ps` merges the local culprit
list with every list in `css` (`mergeAllCulprits`, a
fold of the Phase 78 union), then runs the Phase 89
batch resolution against the merged list.

Headline: `gossipResolveAll_converges_of_winner` — two
peers with a shared previous roster and epoch whose
merged culprit lists name the same people (in
particular, peers who heard from the same set of lists
in any order, `gossipResolveAll_perm_css`) install
exactly the same roster, threshold, adopted proposal
and epoch. Nobody named by anyone is lost
(`mem_gossipResolveAll_culprits`), a proposal approved
by or seating anyone named in any merged list can
never install
(`gossipResolveAll_named_approver_never_installed`,
`gossipResolveAll_named_seated_never_installed`),
batch arrival order still cannot change the outcome
(`gossipResolveAll_perm`), hearing from nobody is
exactly Phase 89 (`gossipResolveAll_nil`), and hearing
from one peer is exactly Phase 90
(`gossipResolveAll_singleton`).

Honest scope: convergence needs a shared previous
roster and epoch, a batch that reaches both peers, and
merged culprit lists naming the same people — a peer
who heard from fewer peers can still judge differently,
and with no proposal valid under the merged culprits
each peer keeps its own roster and adopts only the
union (`gossipResolveAll_no_winner`). Heads and alarm
counters stay local. Validity is not monotone in
culprit growth, as in Phase 90. Modelled ids as in
Phases 82/85/86/87/88/89/90 — signature binding,
Sybil resistance, gossip delivery and real-digest
collision resistance remain TCB/deployment items.
Certificate existence is not liveness.
-/

/-- Merge any number of culprit lists into one: fold
    the Phase 78 union over the list of lists. -/
def mergeAllCulprits : List (List Nat) → List Nat
  | [] => []
  | cs :: css => unionCulprits cs (mergeAllCulprits css)

/-- Membership in the merged list is membership in at
    least one source list: nobody is lost, nobody is
    invented, however many peers contributed. -/
theorem mem_mergeAllCulprits
    {css : List (List Nat)} {w : Nat} :
    w ∈ mergeAllCulprits css
      ↔ ∃ cs ∈ css, w ∈ cs := by
  induction css with
  | nil => simp [mergeAllCulprits]
  | cons cs css ih =>
      simp only [mergeAllCulprits, mem_unionCulprits, ih,
        List.mem_cons]
      constructor
      · rintro (h | ⟨ds, hds, hw⟩)
        · exact ⟨cs, Or.inl rfl, h⟩
        · exact ⟨ds, Or.inr hds, hw⟩
      · rintro ⟨ds, (rfl | hds), hw⟩
        · exact Or.inl hw
        · exact Or.inr ⟨ds, hds, hw⟩

/-- The order in which peers' culprit lists arrive
    cannot change who is named: permuting the list of
    lists preserves membership exactly. -/
theorem mem_mergeAllCulprits_perm
    {css css' : List (List Nat)}
    (hperm : List.Perm css css') (w : Nat) :
    w ∈ mergeAllCulprits css
      ↔ w ∈ mergeAllCulprits css' := by
  rw [mem_mergeAllCulprits, mem_mergeAllCulprits]
  constructor
  · rintro ⟨cs, hcs, hw⟩
    exact ⟨cs, hperm.mem_iff.mp hcs, hw⟩
  · rintro ⟨cs, hcs, hw⟩
    exact ⟨cs, hperm.mem_iff.mpr hcs, hw⟩

/-- Merging a single culprit list is that list. -/
theorem mergeAllCulprits_singleton (cs : List Nat) :
    mergeAllCulprits [cs] = cs := by
  simp [mergeAllCulprits, unionCulprits]

/-- Multi-peer gossip batch resolution: merge the local
    culprit list with every peer list in `css` first
    (Phase 81 ordering), then run the Phase 89 batch
    resolution against the merged list. -/
def gossipResolveAll (x : RosterForkState)
    (css : List (List Nat))
    (ps : List RecoveryProposal) : RosterForkState :=
  resolveForkList
    (withCulprits x
      (mergeAllCulprits (x.base.culprits :: css)))
    ps

/-- Two peers whose merged culprit lists name the same
    people filter the batch to exactly the same valid
    sub-batch. Needs only a shared previous roster. -/
theorem validForkProposals_all_eq
    {x y : RosterForkState}
    {css css' : List (List Nat)}
    (hprev : x.prevRoster = y.prevRoster)
    (hmem : ∀ w,
      w ∈ mergeAllCulprits (x.base.culprits :: css)
        ↔ w ∈ mergeAllCulprits
            (y.base.culprits :: css'))
    (ps : List RecoveryProposal) :
    validForkProposals
        (withCulprits x
          (mergeAllCulprits (x.base.culprits :: css))) ps
      = validForkProposals
          (withCulprits y
            (mergeAllCulprits
              (y.base.culprits :: css'))) ps := by
  unfold validForkProposals
  apply List.filter_congr
  intro p _
  apply recoveryOk_eq_of_culprits_mem_eq
  · simp [forkJudgeBase, hprev]
  · intro w
    simp [forkJudgeBase, hmem w]

/-- Headline: when the merged batch has a winner, two
    peers with a shared previous roster and epoch whose
    merged culprit lists name the same people install
    exactly the same roster, threshold, adopted
    proposal and epoch, and their culprit lists name
    exactly the same people. Heads and alarm counters
    stay local. -/
theorem gossipResolveAll_converges_of_winner
    {x y : RosterForkState}
    {css css' : List (List Nat)}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hprev : x.prevRoster = y.prevRoster)
    (hepoch : x.epoch = y.epoch)
    (hmem : ∀ a,
      a ∈ mergeAllCulprits (x.base.culprits :: css)
        ↔ a ∈ mergeAllCulprits
            (y.base.culprits :: css'))
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits :: css))) ps) = some w) :
    (gossipResolveAll x css ps).base.roster
        = (gossipResolveAll y css' ps).base.roster
      ∧ (gossipResolveAll x css ps).base.threshold
          = (gossipResolveAll y css' ps).base.threshold
      ∧ (gossipResolveAll x css ps).adopted
          = (gossipResolveAll y css' ps).adopted
      ∧ (gossipResolveAll x css ps).epoch
          = (gossipResolveAll y css' ps).epoch
      ∧ ∀ a,
          a ∈ (gossipResolveAll x css ps).base.culprits
            ↔ a ∈ (gossipResolveAll y css'
                ps).base.culprits := by
  have hv := validForkProposals_all_eq hprev hmem ps
  have h' : winnerList
      (validForkProposals
        (withCulprits y
          (mergeAllCulprits
            (y.base.culprits :: css'))) ps) = some w := by
    rw [← hv]
    exact h
  unfold gossipResolveAll
  rw [resolveForkList_of_winner h,
    resolveForkList_of_winner h']
  exact ⟨rfl, rfl, rfl, hepoch, hmem⟩

/-- Hearing from the same set of culprit lists in any
    order — including your own list arriving back from
    a peer — installs the same roster, threshold and
    adopted proposal. -/
theorem gossipResolveAll_perm_css
    {x y : RosterForkState}
    {css css' : List (List Nat)}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hprev : x.prevRoster = y.prevRoster)
    (hepoch : x.epoch = y.epoch)
    (hperm : List.Perm (x.base.culprits :: css)
      (y.base.culprits :: css'))
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits :: css))) ps) = some w) :
    (gossipResolveAll x css ps).base.roster
        = (gossipResolveAll y css' ps).base.roster
      ∧ (gossipResolveAll x css ps).base.threshold
          = (gossipResolveAll y css' ps).base.threshold
      ∧ (gossipResolveAll x css ps).adopted
          = (gossipResolveAll y css' ps).adopted
      ∧ (gossipResolveAll x css ps).epoch
          = (gossipResolveAll y css' ps).epoch
      ∧ ∀ a,
          a ∈ (gossipResolveAll x css ps).base.culprits
            ↔ a ∈ (gossipResolveAll y css'
                ps).base.culprits :=
  gossipResolveAll_converges_of_winner hprev hepoch
    (fun a => mem_mergeAllCulprits_perm hperm a) h

/-- With no proposal valid under the merged culprits,
    neither peer moves its roster: each keeps its own
    state and adopts only the merged culprit list.
    Agreement is not invented where no valid recovery
    exists. -/
theorem gossipResolveAll_no_winner
    {x y : RosterForkState}
    {css css' : List (List Nat)}
    {ps : List RecoveryProposal}
    (hprev : x.prevRoster = y.prevRoster)
    (hmem : ∀ a,
      a ∈ mergeAllCulprits (x.base.culprits :: css)
        ↔ a ∈ mergeAllCulprits
            (y.base.culprits :: css'))
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits :: css))) ps) = none) :
    gossipResolveAll x css ps
        = withCulprits x
            (mergeAllCulprits (x.base.culprits :: css))
      ∧ gossipResolveAll y css' ps
          = withCulprits y
              (mergeAllCulprits
                (y.base.culprits :: css')) := by
  have hv := validForkProposals_all_eq hprev hmem ps
  have h' : winnerList
      (validForkProposals
        (withCulprits y
          (mergeAllCulprits
            (y.base.culprits :: css'))) ps) = none := by
    rw [← hv]
    exact h
  exact ⟨resolveForkList_of_no_winner h,
    resolveForkList_of_no_winner h'⟩

/-- The result's culprit list is exactly the merge:
    nobody named by anyone is lost, nobody is invented,
    winner or not. -/
theorem gossipResolveAll_culprits
    (x : RosterForkState) (css : List (List Nat))
    (ps : List RecoveryProposal) :
    (gossipResolveAll x css ps).base.culprits
      = mergeAllCulprits (x.base.culprits :: css) :=
  (resolveForkList_preserves _ _).2.2.2.1

/-- Membership form: after multi-peer resolution, a
    culprit is named exactly when the local peer or
    some contributing peer named them. -/
theorem mem_gossipResolveAll_culprits
    {x : RosterForkState} {css : List (List Nat)}
    {ps : List RecoveryProposal} {a : Nat} :
    a ∈ (gossipResolveAll x css ps).base.culprits
      ↔ a ∈ x.base.culprits
        ∨ ∃ cs ∈ css, a ∈ cs := by
  rw [gossipResolveAll_culprits, mem_mergeAllCulprits]
  simp only [List.mem_cons]
  constructor
  · rintro ⟨cs, (rfl | hcs), ha⟩
    · exact Or.inl ha
    · exact Or.inr ⟨cs, hcs, ha⟩
  · rintro (ha | ⟨cs, hcs, ha⟩)
    · exact ⟨x.base.culprits, Or.inl rfl, ha⟩
    · exact ⟨cs, Or.inr hcs, ha⟩

/-- No proposal invalid under the merged culprits is
    ever the installed winner, however canonically
    small its roster is. -/
theorem gossipResolveAll_invalid_never_installed
    {x : RosterForkState} {css : List (List Nat)}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits :: css))) ps) = some w)
    (hp : ¬ recoveryOk
        (forkJudgeBase
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits :: css)))) p = true) :
    w ≠ p :=
  resolveForkList_invalid_never_installed h hp

/-- A proposal approved by someone named in *any*
    merged list can never be installed, even if it was
    valid against the local culprit list alone. -/
theorem gossipResolveAll_named_approver_never_installed
    {x : RosterForkState} {css : List (List Nat)}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat} {cs : List Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits :: css))) ps) = some w)
    (ha : a ∈ p.approvers)
    (hcs : cs ∈ css) (hc : a ∈ cs) :
    w ≠ p := by
  apply gossipResolveAll_invalid_never_installed h
  intro hok
  have hact := recovery_approvers_active hok a ha
  rw [mem_activeSigners] at hact
  exact hact.2
    (mem_mergeAllCulprits.mpr ⟨cs, List.mem_cons_of_mem _ hcs, hc⟩)

/-- A proposal seating someone named in any merged
    list can never be installed either: the merged
    culprit list is what the new roster is checked
    against. -/
theorem gossipResolveAll_named_seated_never_installed
    {x : RosterForkState} {css : List (List Nat)}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat} {cs : List Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits :: css))) ps) = some w)
    (ha : a ∈ p.newRoster)
    (hcs : cs ∈ css) (hc : a ∈ cs) :
    w ≠ p := by
  apply gossipResolveAll_invalid_never_installed h
  intro hok
  have hfree :=
    (recoveryOk_iff.mp hok).2.2.2.2.2.1 a ha
  exact hfree
    (mem_mergeAllCulprits.mpr ⟨cs, List.mem_cons_of_mem _ hcs, hc⟩)

/-- Batch arrival order still cannot change the
    installed roster or threshold after the merge. -/
theorem gossipResolveAll_perm
    {x : RosterForkState} {css : List (List Nat)}
    {ps ps' : List RecoveryProposal}
    (hperm : List.Perm ps ps') :
    (gossipResolveAll x css ps).base.roster
        = (gossipResolveAll x css ps').base.roster
      ∧ (gossipResolveAll x css ps).base.threshold
          = (gossipResolveAll x css ps').base.threshold :=
  resolveForkList_perm hperm

/-- The installed threshold is a feasible strict
    majority of the installed roster, as in Phase 89. -/
theorem gossipResolveAll_majority
    {x : RosterForkState} {css : List (List Nat)}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits :: css))) ps) = some w) :
    (gossipResolveAll x css ps).base.roster.length
        < 2 * (gossipResolveAll x css ps).base.threshold
      ∧ (gossipResolveAll x css ps).base.threshold
          ≤ (gossipResolveAll x css ps).base.roster.length :=
  resolveForkList_majority h

/-- Hearing from nobody is exactly the Phase 89 batch
    resolution: merging only your own list is your own
    list. -/
theorem gossipResolveAll_nil
    (x : RosterForkState)
    (ps : List RecoveryProposal) :
    gossipResolveAll x [] ps = resolveForkList x ps := by
  simp [gossipResolveAll, mergeAllCulprits_singleton,
    withCulprits_self]

/-- Hearing from exactly one peer is exactly the
    Phase 90 gossip resolution. -/
theorem gossipResolveAll_singleton
    (x y : RosterForkState)
    (ps : List RecoveryProposal) :
    gossipResolveAll x [y.base.culprits] ps
      = gossipResolveForkList x y ps := by
  simp [gossipResolveAll, gossipResolveForkList,
    mergeAllCulprits, unionCulprits]

/-- Concrete instance: previous roster `[1, 2, 3, 4]`,
    epoch 1. Peer X has named culprit 1 only and hears
    culprit lists `[2]` and `[3]` from two peers; peer
    Y has named culprit 3 only and hears `[1]` and
    `[2]`, in the opposite order. The canonically
    smallest proposal (`[3, 4, 5, 6]`, approvers
    `[2, 3, 4]`) is approved by named culprits, and
    `[3, 4, 5, 7]` (approvers `[3, 4]`) seats culprit
    3, so both peers filter both out and install
    `[4, 5, 6, 7]` (approver `[4]`, the only active
    signer left), culprit lists naming `{1, 2, 3}` in
    different orders, alarms raised locally. Checked
    by `decide`. -/
example :
    gossipResolveAll
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩⟩
        [[2], [3]]
        [⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[4, 5, 6, 7], 3, [4]⟩]
      = ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
            [1, 2, 3], 3⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [4]⟩⟩
    ∧ gossipResolveAll
        ⟨⟨[3, 4, 5, 7], 3, treeHeadOf [20, 10], [3],
            5⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 7], 3, [3, 4]⟩⟩
        [[2], [1]]
        [⟨[4, 5, 6, 7], 3, [4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩]
      = ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
            [3, 2, 1], 6⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [4]⟩⟩ := by
  decide
