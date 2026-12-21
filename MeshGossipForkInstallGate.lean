import MultiGossipForkInstallGate

/-! Phase 92: Exchange and mesh gossip fork-install
gate — remove the "heard from the same peers"
condition by construction.

Phase 91 proved convergence for peers whose merged
culprit lists already name the same people, and left
open that a peer who heard from fewer peers can still
judge differently. Phase 92 closes that seam for the
two deployment shapes that actually occur:

* `exchangePair x y ps` — two peers simultaneously
  swap culprit lists and resolve the same batch. The
  merged lists name the same people by construction
  (union is symmetric as a set), so with a shared
  previous roster and epoch both install the same
  roster, threshold, adopted proposal and epoch
  (`exchange_converges_of_winner`), with no assumption
  about what either peer had heard before.
* `meshResolve x xs ps` — every peer in `xs`
  receives every peer's culprit list (full mesh /
  broadcast) and resolves. Any two members with a
  shared previous roster and epoch converge
  (`mesh_converges_of_winner`).

Re-running the exchange on the result is stable:
roster, threshold, adopted proposal, epoch and the
culprit set do not move (`exchange_stable_of_winner`);
only the local alarm counter rises by one, as in
Phase 89 — alarm idempotence is not claimed. With no
proposal valid under the merged culprits, neither
peer moves its roster (`exchange_no_winner`):
agreement is not invented where no valid recovery
exists. A proposal approved by or seating anyone
named by either peer (exchange) or by any mesh member
can never install.

Honest scope: convergence still needs a shared
previous roster and epoch and the same batch reaching
both peers; the exchange/mesh delivery itself (both
messages actually arriving, no equivocating sender
giving different lists to different peers) is a
deployment step, not proved here. Heads and alarm
counters stay local. Validity is not monotone in
culprit growth, as in Phases 90/91. Modelled ids as
in Phases 82/85/86/87/88/89/90/91 — signature
binding, Sybil resistance, gossip delivery and
real-digest collision resistance remain
TCB/deployment items. Certificate existence is not
liveness.
-/

/-- Membership in a two-list merge is membership in
    either list. -/
theorem mem_mergeAllCulprits_pair
    {u v : List Nat} {a : Nat} :
    a ∈ mergeAllCulprits [u, v] ↔ a ∈ u ∨ a ∈ v := by
  rw [mem_mergeAllCulprits]
  constructor
  · rintro ⟨cs, hcs, ha⟩
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hcs
    rcases hcs with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr ha
  · rintro (ha | ha)
    · exact ⟨u, by simp, ha⟩
    · exact ⟨v, by simp, ha⟩

/-- Resolution never rewrites the previous roster,
    however many peer lists were merged. -/
theorem gossipResolveAll_prevRoster
    (x : RosterForkState) (css : List (List Nat))
    (ps : List RecoveryProposal) :
    (gossipResolveAll x css ps).prevRoster
      = x.prevRoster :=
  (resolveForkList_preserves _ _).2.1

/-- Resolution never rewrites the epoch. -/
theorem gossipResolveAll_epoch
    (x : RosterForkState) (css : List (List Nat))
    (ps : List RecoveryProposal) :
    (gossipResolveAll x css ps).epoch = x.epoch :=
  (resolveForkList_preserves _ _).1

/-- A proposal approved by anyone named in the merged
    culprit list can never be the installed winner,
    whoever contributed the name. -/
theorem gossipResolveAll_merged_named_approver_never_installed
    {x : RosterForkState} {css : List (List Nat)}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits :: css))) ps) = some w)
    (ha : a ∈ p.approvers)
    (hmem : a ∈ mergeAllCulprits
      (x.base.culprits :: css)) :
    w ≠ p := by
  apply gossipResolveAll_invalid_never_installed h
  intro hok
  have hact := recovery_approvers_active hok a ha
  rw [mem_activeSigners] at hact
  exact hact.2 hmem

/-- A proposal seating anyone named in the merged
    culprit list can never be the installed winner
    either. -/
theorem gossipResolveAll_merged_named_seated_never_installed
    {x : RosterForkState} {css : List (List Nat)}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits :: css))) ps) = some w)
    (ha : a ∈ p.newRoster)
    (hmem : a ∈ mergeAllCulprits
      (x.base.culprits :: css)) :
    w ≠ p := by
  apply gossipResolveAll_invalid_never_installed h
  intro hok
  have hfree :=
    (recoveryOk_iff.mp hok).2.2.2.2.2.1 a ha
  exact hfree hmem

/-- Bilateral exchange: both peers send each other
    their culprit list, merge, and resolve the same
    batch against the merged list. -/
def exchangePair (x y : RosterForkState)
    (ps : List RecoveryProposal) :
    RosterForkState × RosterForkState :=
  (gossipResolveAll x [y.base.culprits] ps,
   gossipResolveAll y [x.base.culprits] ps)

/-- One bilateral exchange is exactly the Phase 90
    gossip resolution run in both directions. -/
theorem exchangePair_eq_gossipResolveForkList
    (x y : RosterForkState)
    (ps : List RecoveryProposal) :
    exchangePair x y ps
      = (gossipResolveForkList x y ps,
         gossipResolveForkList y x ps) := by
  simp [exchangePair, gossipResolveAll_singleton]

/-- After an exchange, both peers name exactly the
    people named by either peer before it: nobody is
    lost, nobody is invented, winner or not. -/
theorem exchange_culprits
    (x y : RosterForkState)
    (ps : List RecoveryProposal) (a : Nat) :
    (a ∈ (exchangePair x y ps).1.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits)
    ∧ (a ∈ (exchangePair x y ps).2.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits) := by
  constructor
  · show a ∈ (gossipResolveAll x [y.base.culprits]
        ps).base.culprits ↔ _
    rw [gossipResolveAll_culprits,
      mem_mergeAllCulprits_pair]
  · show a ∈ (gossipResolveAll y [x.base.culprits]
        ps).base.culprits ↔ _
    rw [gossipResolveAll_culprits,
      mem_mergeAllCulprits_pair]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h

/-- Headline: one simultaneous exchange removes the
    Phase 91 "merged lists name the same people"
    hypothesis by construction. With a shared previous
    roster and epoch and a winner under the merged
    culprits, both peers install the same roster,
    threshold, adopted proposal and epoch, whatever
    either had heard before. Heads and alarm counters
    stay local. -/
theorem exchange_converges_of_winner
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hprev : x.prevRoster = y.prevRoster)
    (hepoch : x.epoch = y.epoch)
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits
                :: [y.base.culprits]))) ps)
        = some w) :
    (exchangePair x y ps).1.base.roster
        = (exchangePair x y ps).2.base.roster
      ∧ (exchangePair x y ps).1.base.threshold
          = (exchangePair x y ps).2.base.threshold
      ∧ (exchangePair x y ps).1.adopted
          = (exchangePair x y ps).2.adopted
      ∧ (exchangePair x y ps).1.epoch
          = (exchangePair x y ps).2.epoch
      ∧ ∀ a,
          a ∈ (exchangePair x y ps).1.base.culprits
            ↔ a ∈ ((exchangePair x y ps).2).base.culprits := by
  have hmem : ∀ a,
      a ∈ mergeAllCulprits
          (x.base.culprits :: [y.base.culprits])
        ↔ a ∈ mergeAllCulprits
            (y.base.culprits :: [x.base.culprits]) := by
    intro a
    rw [mem_mergeAllCulprits_pair,
      mem_mergeAllCulprits_pair]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr h1
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact Or.inr h1
      · exact Or.inl h1
  exact gossipResolveAll_converges_of_winner
    hprev hepoch hmem h

/-- With no proposal valid under the merged culprits,
    an exchange moves neither roster: each peer keeps
    its own state and adopts only the culprit union.
    Agreement is not invented where no valid recovery
    exists. -/
theorem exchange_no_winner
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    (hprev : x.prevRoster = y.prevRoster)
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits
                :: [y.base.culprits]))) ps)
        = none) :
    (exchangePair x y ps).1.base.roster
        = x.base.roster
      ∧ (exchangePair x y ps).2.base.roster
          = y.base.roster := by
  have hmem : ∀ a,
      a ∈ mergeAllCulprits
          (x.base.culprits :: [y.base.culprits])
        ↔ a ∈ mergeAllCulprits
            (y.base.culprits :: [x.base.culprits]) := by
    intro a
    rw [mem_mergeAllCulprits_pair,
      mem_mergeAllCulprits_pair]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr h1
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact Or.inr h1
      · exact Or.inl h1
  have hno := gossipResolveAll_no_winner hprev hmem h
  constructor
  · show (gossipResolveAll x [y.base.culprits]
        ps).base.roster = x.base.roster
    rw [hno.1]
    rfl
  · show (gossipResolveAll y [x.base.culprits]
        ps).base.roster = y.base.roster
    rw [hno.2]
    rfl

/-- A proposal approved by someone named by *either*
    peer can never be installed by an exchange, even
    if it was valid against one peer's local list
    alone. -/
theorem exchange_named_approver_never_installed
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits
                :: [y.base.culprits]))) ps)
        = some w)
    (ha : a ∈ p.approvers)
    (hc : a ∈ x.base.culprits ∨ a ∈ y.base.culprits) :
    w ≠ p :=
  gossipResolveAll_merged_named_approver_never_installed
    h ha (mem_mergeAllCulprits_pair.mpr hc)

/-- A proposal seating someone named by either peer
    can never be installed by an exchange either. -/
theorem exchange_named_seated_never_installed
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits
                :: [y.base.culprits]))) ps)
        = some w)
    (ha : a ∈ p.newRoster)
    (hc : a ∈ x.base.culprits ∨ a ∈ y.base.culprits) :
    w ≠ p :=
  gossipResolveAll_merged_named_seated_never_installed
    h ha (mem_mergeAllCulprits_pair.mpr hc)

/-- One side of a second exchange installs exactly
    what the first exchange installed: the merged
    culprit set is already the union, so the same
    winner is re-judged valid and re-installed. Only
    the local alarm counter rises, by exactly one. -/
theorem gossipResolveAll_exchange_stable
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits
                :: [y.base.culprits]))) ps)
        = some w) :
    (gossipResolveAll
        (gossipResolveAll x [y.base.culprits] ps)
        [(gossipResolveAll y [x.base.culprits]
          ps).base.culprits] ps).base.roster
      = (gossipResolveAll x [y.base.culprits]
          ps).base.roster
    ∧ (gossipResolveAll
        (gossipResolveAll x [y.base.culprits] ps)
        [(gossipResolveAll y [x.base.culprits]
          ps).base.culprits] ps).base.threshold
      = (gossipResolveAll x [y.base.culprits]
          ps).base.threshold
    ∧ (gossipResolveAll
        (gossipResolveAll x [y.base.culprits] ps)
        [(gossipResolveAll y [x.base.culprits]
          ps).base.culprits] ps).adopted
      = (gossipResolveAll x [y.base.culprits]
          ps).adopted
    ∧ (gossipResolveAll
        (gossipResolveAll x [y.base.culprits] ps)
        [(gossipResolveAll y [x.base.culprits]
          ps).base.culprits] ps).epoch
      = (gossipResolveAll x [y.base.culprits]
          ps).epoch
    ∧ (gossipResolveAll
        (gossipResolveAll x [y.base.culprits] ps)
        [(gossipResolveAll y [x.base.culprits]
          ps).base.culprits] ps).base.alarms
      = (gossipResolveAll x [y.base.culprits]
          ps).base.alarms + 1
    ∧ ∀ a,
        a ∈ (gossipResolveAll
            (gossipResolveAll x [y.base.culprits] ps)
            [(gossipResolveAll y [x.base.culprits]
              ps).base.culprits] ps).base.culprits
          ↔ a ∈ (gossipResolveAll x [y.base.culprits]
              ps).base.culprits := by
  have hx1mem : ∀ a, a ∈ (gossipResolveAll x [y.base.culprits] ps).base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits :=
    fun a => (exchange_culprits x y ps a).1
  have hy1mem : ∀ a, a ∈ (gossipResolveAll y [x.base.culprits] ps).base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits :=
    fun a => (exchange_culprits x y ps a).2
  have hmem : ∀ a,
      a ∈ mergeAllCulprits
          ((gossipResolveAll x [y.base.culprits] ps).base.culprits :: [(gossipResolveAll y [x.base.culprits] ps).base.culprits])
        ↔ a ∈ mergeAllCulprits
            (x.base.culprits :: [y.base.culprits]) := by
    intro a
    rw [mem_mergeAllCulprits_pair,
      mem_mergeAllCulprits_pair, hx1mem a, hy1mem a]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · exact h1
    · intro h1
      exact Or.inl h1
  have hv := validForkProposals_all_eq
    (x := (gossipResolveAll x [y.base.culprits] ps)) (y := x)
    (css := [(gossipResolveAll y [x.base.culprits] ps).base.culprits])
    (css' := [y.base.culprits])
    (gossipResolveAll_prevRoster x [y.base.culprits] ps)
    hmem ps
  have h2 : winnerList
      (validForkProposals
        (withCulprits (gossipResolveAll x [y.base.culprits] ps)
          (mergeAllCulprits
            ((gossipResolveAll x [y.base.culprits] ps).base.culprits :: [(gossipResolveAll y [x.base.culprits] ps).base.culprits])))
        ps) = some w := by
    rw [hv]
    exact h
  have hx1eq : (gossipResolveAll x [y.base.culprits] ps)
      = ⟨⟨w.newRoster, w.newThreshold, x.base.head,
            mergeAllCulprits
              (x.base.culprits :: [y.base.culprits]),
            x.base.alarms + 1⟩,
          x.epoch, x.prevRoster, some w⟩ :=
    resolveForkList_of_winner h
  have hx2eq : gossipResolveAll (gossipResolveAll x [y.base.culprits] ps) [(gossipResolveAll y [x.base.culprits] ps).base.culprits] ps
      = ⟨⟨w.newRoster, w.newThreshold, (gossipResolveAll x [y.base.culprits] ps).base.head,
            mergeAllCulprits
              ((gossipResolveAll x [y.base.culprits] ps).base.culprits :: [(gossipResolveAll y [x.base.culprits] ps).base.culprits]),
            (gossipResolveAll x [y.base.culprits] ps).base.alarms + 1⟩,
          (gossipResolveAll x [y.base.culprits] ps).epoch, (gossipResolveAll x [y.base.culprits] ps).prevRoster, some w⟩ :=
    resolveForkList_of_winner h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx2eq, hx1eq]
  · rw [hx2eq, hx1eq]
  · rw [hx2eq, hx1eq]
  · rw [hx2eq, hx1eq]
  · rw [hx2eq]
  · intro a
    rw [gossipResolveAll_culprits (gossipResolveAll x [y.base.culprits] ps) [(gossipResolveAll y [x.base.culprits] ps).base.culprits] ps,
      mem_mergeAllCulprits_pair, hx1mem a, hy1mem a]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · exact h1
    · intro h1
      exact Or.inl h1

/-- Re-running the whole exchange on its own result
    is stable on both sides: same roster, threshold,
    adopted proposal and epoch; only the local alarm
    counters rise. The exchange is a fixpoint of the
    deployment state that matters, not of the alarm
    counter. -/
theorem exchange_stable_of_winner
    {x y : RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hprev : x.prevRoster = y.prevRoster)
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits
                :: [y.base.culprits]))) ps)
        = some w) :
    (exchangePair (exchangePair x y ps).1
        (exchangePair x y ps).2 ps).1.base.roster
      = (exchangePair x y ps).1.base.roster
    ∧ (exchangePair (exchangePair x y ps).1
        (exchangePair x y ps).2 ps).2.base.roster
      = (exchangePair x y ps).2.base.roster
    ∧ (exchangePair (exchangePair x y ps).1
        (exchangePair x y ps).2 ps).1.adopted
      = (exchangePair x y ps).1.adopted
    ∧ (exchangePair (exchangePair x y ps).1
        (exchangePair x y ps).2 ps).2.adopted
      = (exchangePair x y ps).2.adopted := by
  have hmem : ∀ a,
      a ∈ mergeAllCulprits
          (y.base.culprits :: [x.base.culprits])
        ↔ a ∈ mergeAllCulprits
            (x.base.culprits :: [y.base.culprits]) := by
    intro a
    rw [mem_mergeAllCulprits_pair,
      mem_mergeAllCulprits_pair]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr h1
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact Or.inr h1
      · exact Or.inl h1
  have hv := validForkProposals_all_eq
    (x := y) (y := x)
    (css := [x.base.culprits])
    (css' := [y.base.culprits])
    hprev.symm hmem ps
  have hy : winnerList
      (validForkProposals
        (withCulprits y
          (mergeAllCulprits
            (y.base.culprits :: [x.base.culprits])))
        ps) = some w := by
    rw [hv]
    exact h
  have hstableX := gossipResolveAll_exchange_stable h
  have hstableY := gossipResolveAll_exchange_stable hy
  exact ⟨hstableX.1, hstableY.1, hstableX.2.2.1,
    hstableY.2.2.1⟩

/-- Full-mesh resolution: peer `x` receives the
    culprit list of every peer in `xs` (including,
    harmlessly, its own), merges, and resolves. -/
def meshResolve (x : RosterForkState)
    (xs : List RosterForkState)
    (ps : List RecoveryProposal) : RosterForkState :=
  gossipResolveAll x
    (xs.map fun z => z.base.culprits) ps

/-- A mesh member's merged list names exactly the
    people named by some member of the mesh. -/
theorem mem_meshResolve_merged
    {x : RosterForkState} {xs : List RosterForkState}
    (hx : x ∈ xs) (a : Nat) :
    a ∈ mergeAllCulprits
        (x.base.culprits
          :: xs.map fun z => z.base.culprits)
      ↔ ∃ z ∈ xs, a ∈ z.base.culprits := by
  rw [mem_mergeAllCulprits]
  constructor
  · rintro ⟨cs, hcs, ha⟩
    simp only [List.mem_cons] at hcs
    rcases hcs with rfl | hcs
    · exact ⟨x, hx, ha⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hcs
      exact ⟨z, hz, ha⟩
  · rintro ⟨z, hz, ha⟩
    exact ⟨z.base.culprits,
      List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨z, hz, rfl⟩), ha⟩

/-- Headline: in a full mesh, any two members with a
    shared previous roster and epoch install the same
    roster, threshold, adopted proposal and epoch —
    the Phase 91 same-merged-set hypothesis holds by
    construction, however many peers there are and
    whatever order the lists arrived in. -/
theorem mesh_converges_of_winner
    {x y : RosterForkState}
    {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hx : x ∈ xs) (hy : y ∈ xs)
    (hprev : x.prevRoster = y.prevRoster)
    (hepoch : x.epoch = y.epoch)
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w) :
    (meshResolve x xs ps).base.roster
        = (meshResolve y xs ps).base.roster
      ∧ (meshResolve x xs ps).base.threshold
          = (meshResolve y xs ps).base.threshold
      ∧ (meshResolve x xs ps).adopted
          = (meshResolve y xs ps).adopted
      ∧ (meshResolve x xs ps).epoch
          = (meshResolve y xs ps).epoch
      ∧ ∀ a,
          a ∈ (meshResolve x xs ps).base.culprits
            ↔ a ∈ (meshResolve y xs ps).base.culprits :=
  gossipResolveAll_converges_of_winner hprev hepoch
    (fun a => (mem_meshResolve_merged hx a).trans
      (mem_meshResolve_merged hy a).symm) h

/-- A proposal approved by someone named by any mesh
    member can never be installed by a mesh member,
    even if the name arrived from a peer the member
    had never heard from before the mesh round. -/
theorem mesh_named_approver_never_installed
    {x z : RosterForkState}
    {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w)
    (ha : a ∈ p.approvers)
    (hz : z ∈ xs) (hc : a ∈ z.base.culprits) :
    w ≠ p :=
  gossipResolveAll_merged_named_approver_never_installed
    h ha (mem_mergeAllCulprits.mpr
      ⟨z.base.culprits,
        List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨z, hz, rfl⟩), hc⟩)

/-- A proposal seating someone named by any mesh
    member can never be installed either. -/
theorem mesh_named_seated_never_installed
    {x z : RosterForkState}
    {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              (x.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w)
    (ha : a ∈ p.newRoster)
    (hz : z ∈ xs) (hc : a ∈ z.base.culprits) :
    w ≠ p :=
  gossipResolveAll_merged_named_seated_never_installed
    h ha (mem_mergeAllCulprits.mpr
      ⟨z.base.culprits,
        List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨z, hz, rfl⟩), hc⟩)

/-- An empty mesh is exactly the Phase 89 batch
    resolution: hearing from nobody changes nothing
    about the judgement. -/
theorem meshResolve_nil
    (x : RosterForkState)
    (ps : List RecoveryProposal) :
    meshResolve x [] ps = resolveForkList x ps :=
  gossipResolveAll_nil x ps

/-- Concrete instance: previous roster `[1, 2, 3, 4]`,
    epoch 1. X has named culprit 1 only, Y culprit 2
    only. The canonically smallest proposal
    (`[3, 4, 5, 6]`, approvers `[2, 3, 4]`) is valid
    for X alone — X alone installs it — but it is
    approved by Y's culprit 2, so after one exchange
    both peers filter it out and install
    `[4, 5, 6, 7]` (approvers `[3, 4]`, the active
    signers left), culprit lists `[1, 2]` and
    `[2, 1]`. A second exchange re-installs the same
    roster and adopted proposal on both sides; only
    the alarm counters rise (3 → 4 and 6 → 7).
    Checked by `decide`. -/
example :
    gossipResolveAll
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩⟩
        []
        [⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩,
         ⟨[4, 5, 6, 7], 3, [3, 4]⟩]
      = ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            3⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩⟩
    ∧ exchangePair
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2],
            5⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩⟩
        [⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩,
         ⟨[4, 5, 6, 7], 3, [3, 4]⟩]
      = (⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
            [1, 2], 3⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [3, 4]⟩⟩,
         ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
            [2, 1], 6⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [3, 4]⟩⟩)
    ∧ exchangePair
        ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10], [1, 2],
            3⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [3, 4]⟩⟩
        ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10], [2, 1],
            6⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [3, 4]⟩⟩
        [⟨[3, 4, 5, 6], 3, [2, 3, 4]⟩,
         ⟨[4, 5, 6, 7], 3, [3, 4]⟩]
      = (⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
            [1, 2], 4⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [3, 4]⟩⟩,
         ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
            [2, 1], 7⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [3, 4]⟩⟩) := by
  decide
