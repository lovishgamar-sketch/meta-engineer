import MeshGossipForkInstallGate

/-! Phase 93: Epidemic (relay) gossip fork-install
gate — convergence without a full mesh.

Phase 92 converged two peers by a simultaneous
exchange, and any number of peers by a full mesh in
which every member receives every culprit list. A
real gossip network is usually neither: peers talk
pairwise, in sequence, and a culprit list reaches a
peer it never directly contacted by being relayed
through intermediaries. Phase 93 proves the smallest
such schedule, for three peers `x`, `y`, `z` where
`x` and `z` never exchange directly:

* step 1: `x` and `y` exchange (`exchangePair x y`);
* step 2: the updated `y` exchanges with `z`, so `y`
  carries the `x ∪ y` culprits to `z`;
* step 3: the updated `x` exchanges with the updated
  `y`, so `y` carries the total union back to `x`.

`epidemic3 x y z ps` is exactly that sequential
schedule. After it, every peer names exactly the
people named by any of the three
(`epidemic3_culprits`), winner or not. With a shared
previous roster and epoch and a winner under the
*total* union of all three culprit lists, all three
final peers install the same roster, threshold,
adopted proposal and epoch, and their culprit lists
name the same people
(`epidemic3_converges_of_winner`) — including `x`
and `z`, who never talked. Note the intermediate
states honestly: at step 1 `x` and `y` judge under
`x ∪ y` alone and may install a different roster;
step 3 re-resolves the same batch under the total
union, and it is that re-resolution that converges.
With no proposal valid under the total union, the
final rosters are exactly the step-1 rosters of `x`
and `y` and `z`'s own roster
(`epidemic3_no_winner`) — not necessarily the
original rosters of `x` and `y`, because step 1 may
already have moved them under `x ∪ y`; agreement is
not invented where no valid recovery exists under
the total union. A proposal approved by or seating
anyone named by any of the three peers — even `z`,
whom `x` never met — can never be the total-union
winner (`epidemic3_named_approver_never_installed`,
`epidemic3_named_seated_never_installed`).

Honest scope: the schedule itself — the three
exchanges actually happening, in that order, each
delivering the sender's current culprit list and the
same batch `ps` — is a deployment assumption, not
proved here. Equivocation (a peer sending different
culprit lists to different peers, or changing its
list between steps other than by these exchanges)
is not modelled or proved impossible. Convergence
still needs a shared previous roster and epoch.
Heads and alarm counters stay local and generally
differ (the relay `y` resolves three times, `x`
twice, `z` once). Validity is not monotone in
culprit growth, as in Phases 90/91/92: a proposal
can win step 1 and lose under the total union, and
the final winner need not have been valid at step 1.
Modelled ids as in Phases 82/85/86/87/88/89/90/91/92
— signature binding, Sybil resistance, gossip
delivery and real-digest collision resistance remain
TCB/deployment items. Certificate existence is not
liveness.
-/

/-- Membership in a three-list merge is membership in
    one of the three lists. -/
theorem mem_mergeAllCulprits_triple
    {u v w : List Nat} {a : Nat} :
    a ∈ mergeAllCulprits [u, v, w]
      ↔ a ∈ u ∨ a ∈ v ∨ a ∈ w := by
  rw [mem_mergeAllCulprits]
  constructor
  · rintro ⟨cs, hcs, ha⟩
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hcs
    rcases hcs with rfl | rfl | rfl
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)
  · rintro (ha | ha | ha)
    · exact ⟨u, by simp, ha⟩
    · exact ⟨v, by simp, ha⟩
    · exact ⟨w, by simp, ha⟩

/-- Propositional collapse: a pair union already
    contained in the total union adds nothing. -/
theorem or_pair_or_total {p q r : Prop} :
    (p ∨ q) ∨ (p ∨ q ∨ r) ↔ p ∨ q ∨ r := by
  constructor
  · rintro ((h | h) | (h | (h | h)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | (h | h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- Propositional collapse, total union first. -/
theorem or_total_or_pair {p q r : Prop} :
    (p ∨ q ∨ r) ∨ (p ∨ q) ↔ p ∨ q ∨ r := by
  constructor
  · rintro ((h | (h | h)) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro (h | (h | h))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))

/-- The winner of a gossip resolution depends only on
    the previous roster and on who the merged culprit
    list names: two resolutions with the same previous
    roster whose merged lists name the same people
    have the same winner (or the same absence of
    one). -/
theorem winnerList_gossipResolveAll_eq_of_mem_eq
    {u x : RosterForkState}
    {css css' : List (List Nat)}
    {ps : List RecoveryProposal}
    (hprev : u.prevRoster = x.prevRoster)
    (hmem : ∀ a,
      a ∈ mergeAllCulprits (u.base.culprits :: css)
        ↔ a ∈ mergeAllCulprits
            (x.base.culprits :: css')) :
    winnerList
        (validForkProposals
          (withCulprits u
            (mergeAllCulprits
              (u.base.culprits :: css))) ps)
      = winnerList
          (validForkProposals
            (withCulprits x
              (mergeAllCulprits
                (x.base.culprits :: css'))) ps) := by
  rw [validForkProposals_all_eq hprev hmem ps]

/-- A gossip resolution with a winner installs exactly
    that winner's roster and threshold, adopts that
    winner, and keeps its own epoch. -/
theorem gossipResolveAll_installs_of_winner
    {u : RosterForkState} {css : List (List Nat)}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (h : winnerList
        (validForkProposals
          (withCulprits u
            (mergeAllCulprits
              (u.base.culprits :: css))) ps)
        = some w) :
    (gossipResolveAll u css ps).base.roster
        = w.newRoster
      ∧ (gossipResolveAll u css ps).base.threshold
          = w.newThreshold
      ∧ (gossipResolveAll u css ps).adopted = some w
      ∧ (gossipResolveAll u css ps).epoch = u.epoch := by
  have heq := resolveForkList_of_winner h
  unfold gossipResolveAll
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Epidemic relay schedule for three peers: `x` and
    `y` exchange; the updated `y` exchanges with `z`
    (carrying the `x ∪ y` culprits to `z`); the
    updated `x` exchanges with the updated `y`
    (carrying the total union back to `x`). `x` and
    `z` never exchange directly. The result is the
    final `(x, y, z)` states, in that order. -/
def epidemic3 (x y z : RosterForkState)
    (ps : List RecoveryProposal) :
    RosterForkState × RosterForkState
      × RosterForkState :=
  let x1 := (exchangePair x y ps).1
  let y1 := (exchangePair x y ps).2
  let y2 := (exchangePair y1 z ps).1
  let z1 := (exchangePair y1 z ps).2
  let x2 := (exchangePair x1 y2 ps).1
  let y3 := (exchangePair x1 y2 ps).2
  (x2, y3, z1)

/-- The relay schedule unfolded into its three
    exchanges, with no intermediate names. -/
theorem epidemic3_eq (x y z : RosterForkState)
    (ps : List RecoveryProposal) :
    epidemic3 x y z ps
      = ((exchangePair (exchangePair x y ps).1
            (exchangePair (exchangePair x y ps).2
              z ps).1 ps).1,
         (exchangePair (exchangePair x y ps).1
            (exchangePair (exchangePair x y ps).2
              z ps).1 ps).2,
         (exchangePair (exchangePair x y ps).2
            z ps).2) :=
  rfl

/-- After the relay, every peer names exactly the
    people named by any of the three peers before it:
    nobody is lost, nobody is invented, winner or
    not — including `z`'s culprits reaching `x`,
    whom `z` never met, via `y`. -/
theorem epidemic3_culprits
    (x y z : RosterForkState)
    (ps : List RecoveryProposal) (a : Nat) :
    (a ∈ (epidemic3 x y z ps).1.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits
        ∨ a ∈ z.base.culprits)
    ∧ (a ∈ (epidemic3 x y z ps).2.1.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits
        ∨ a ∈ z.base.culprits)
    ∧ (a ∈ (epidemic3 x y z ps).2.2.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits
        ∨ a ∈ z.base.culprits) := by
  rw [epidemic3_eq]
  dsimp only
  let x1 : RosterForkState := (exchangePair x y ps).1
  let y1 : RosterForkState := (exchangePair x y ps).2
  let y2 : RosterForkState := (exchangePair y1 z ps).1
  let z1 : RosterForkState := (exchangePair y1 z ps).2
  let x2 : RosterForkState := (exchangePair x1 y2 ps).1
  let y3 : RosterForkState := (exchangePair x1 y2 ps).2
  have hx1mem : a ∈ x1.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits :=
    (exchange_culprits x y ps a).1
  have hy1mem : a ∈ y1.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits :=
    (exchange_culprits x y ps a).2
  have hy2mem : a ∈ y2.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits
        ∨ a ∈ z.base.culprits := by
    have hraw := (exchange_culprits y1 z ps a).1
    rw [hy1mem] at hraw
    exact hraw.trans or_assoc
  have hz1mem : a ∈ z1.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits
        ∨ a ∈ z.base.culprits := by
    have hraw := (exchange_culprits y1 z ps a).2
    rw [hy1mem] at hraw
    exact hraw.trans or_assoc
  have hx2mem : a ∈ x2.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits
        ∨ a ∈ z.base.culprits := by
    have hraw := (exchange_culprits x1 y2 ps a).1
    rw [hx1mem, hy2mem] at hraw
    exact hraw.trans or_pair_or_total
  have hy3mem : a ∈ y3.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits
        ∨ a ∈ z.base.culprits := by
    have hraw := (exchange_culprits x1 y2 ps a).2
    rw [hx1mem, hy2mem] at hraw
    exact hraw.trans or_pair_or_total
  exact ⟨hx2mem, hy3mem, hz1mem⟩

/-- Headline: epidemic relay convergence without a
    full mesh. With a shared previous roster and epoch
    and a winner `w` under the total union of all
    three culprit lists, all three final peers install
    the same roster, threshold, adopted proposal and
    epoch, and their culprit lists name the same
    people pairwise — including `x` and `z`, who never
    exchanged directly. Step 1 may have installed a
    different roster on `x` and `y` under `x ∪ y`
    alone; step 3 re-resolves the same batch under the
    total union, and that re-resolution is what
    converges. Heads and alarm counters stay local. -/
theorem epidemic3_converges_of_winner
    {x y z : RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hprevxy : x.prevRoster = y.prevRoster)
    (hprevxz : x.prevRoster = z.prevRoster)
    (hepochxy : x.epoch = y.epoch)
    (hepochxz : x.epoch = z.epoch)
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              [x.base.culprits, y.base.culprits,
                z.base.culprits])) ps)
        = some w) :
    (epidemic3 x y z ps).1.base.roster
        = (epidemic3 x y z ps).2.1.base.roster
      ∧ (epidemic3 x y z ps).2.1.base.roster
          = (epidemic3 x y z ps).2.2.base.roster
      ∧ (epidemic3 x y z ps).1.base.threshold
          = (epidemic3 x y z ps).2.1.base.threshold
      ∧ (epidemic3 x y z ps).2.1.base.threshold
          = (epidemic3 x y z ps).2.2.base.threshold
      ∧ (epidemic3 x y z ps).1.adopted
          = (epidemic3 x y z ps).2.1.adopted
      ∧ (epidemic3 x y z ps).2.1.adopted
          = (epidemic3 x y z ps).2.2.adopted
      ∧ (epidemic3 x y z ps).1.epoch
          = (epidemic3 x y z ps).2.1.epoch
      ∧ (epidemic3 x y z ps).2.1.epoch
          = (epidemic3 x y z ps).2.2.epoch
      ∧ ∀ a,
          (a ∈ (epidemic3 x y z ps).1.base.culprits
            ↔ a ∈ (epidemic3 x y z ps).2.1.base.culprits)
          ∧ (a ∈ (epidemic3 x y z ps).2.1.base.culprits
            ↔ a ∈ (epidemic3 x y z ps).2.2.base.culprits)
          ∧ (a ∈ (epidemic3 x y z ps).1.base.culprits
            ↔ a ∈ (epidemic3 x y z ps).2.2.base.culprits) := by
  rw [epidemic3_eq]
  dsimp only
  let x1 : RosterForkState := (exchangePair x y ps).1
  let y1 : RosterForkState := (exchangePair x y ps).2
  let y2 : RosterForkState := (exchangePair y1 z ps).1
  let z1 : RosterForkState := (exchangePair y1 z ps).2
  let x2 : RosterForkState := (exchangePair x1 y2 ps).1
  let y3 : RosterForkState := (exchangePair x1 y2 ps).2
  have hx1mem : ∀ a, a ∈ x1.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits :=
    fun a => (exchange_culprits x y ps a).1
  have hy1mem : ∀ a, a ∈ y1.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits :=
    fun a => (exchange_culprits x y ps a).2
  have hy2mem : ∀ a, a ∈ y2.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits
        ∨ a ∈ z.base.culprits := by
    intro a
    have hraw := (exchange_culprits y1 z ps a).1
    rw [hy1mem a] at hraw
    exact hraw.trans or_assoc
  have hx1prev : x1.prevRoster = x.prevRoster :=
    gossipResolveAll_prevRoster x [y.base.culprits] ps
  have hy1prev : y1.prevRoster = y.prevRoster :=
    gossipResolveAll_prevRoster y [x.base.culprits] ps
  have hy2prev : y2.prevRoster = y.prevRoster :=
    (gossipResolveAll_prevRoster y1 [z.base.culprits]
      ps).trans hy1prev
  have hx1epoch : x1.epoch = x.epoch :=
    gossipResolveAll_epoch x [y.base.culprits] ps
  have hy1epoch : y1.epoch = y.epoch :=
    gossipResolveAll_epoch y [x.base.culprits] ps
  have hy2epoch : y2.epoch = y.epoch :=
    (gossipResolveAll_epoch y1 [z.base.culprits]
      ps).trans hy1epoch
  -- Step 3, `x` side: `x1` merged with `y2`'s list
  -- names exactly the total union, so the total-union
  -- winner is the step-3 winner.
  have hx2winner : winnerList
      (validForkProposals
        (withCulprits x1
          (mergeAllCulprits
            (x1.base.culprits
              :: [y2.base.culprits]))) ps)
      = some w := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      (u := x1) (x := x)
      (css := [y2.base.culprits])
      (css' := [y.base.culprits, z.base.culprits])
      hx1prev (fun a => by
        rw [mem_mergeAllCulprits_pair,
          mem_mergeAllCulprits_triple, hx1mem a,
          hy2mem a]
        exact or_pair_or_total)]
    exact h
  -- Step 3, `y` side: same total union.
  have hy3winner : winnerList
      (validForkProposals
        (withCulprits y2
          (mergeAllCulprits
            (y2.base.culprits
              :: [x1.base.culprits]))) ps)
      = some w := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      (u := y2) (x := x)
      (css := [x1.base.culprits])
      (css' := [y.base.culprits, z.base.culprits])
      (hy2prev.trans hprevxy.symm) (fun a => by
        rw [mem_mergeAllCulprits_pair,
          mem_mergeAllCulprits_triple, hy2mem a,
          hx1mem a]
        exact or_total_or_pair)]
    exact h
  -- Step 2, `z` side: `z` merged with `y1`'s relayed
  -- list already names the total union.
  have hz1winner : winnerList
      (validForkProposals
        (withCulprits z
          (mergeAllCulprits
            (z.base.culprits
              :: [y1.base.culprits]))) ps)
      = some w := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      (u := z) (x := x)
      (css := [y1.base.culprits])
      (css' := [y.base.culprits, z.base.culprits])
      hprevxz.symm (fun a => by
        rw [mem_mergeAllCulprits_pair,
          mem_mergeAllCulprits_triple, hy1mem a]
        exact or_comm.trans or_assoc)]
    exact h
  have hx2inst : x2.base.roster = w.newRoster
      ∧ x2.base.threshold = w.newThreshold
      ∧ x2.adopted = some w
      ∧ x2.epoch = x1.epoch :=
    gossipResolveAll_installs_of_winner hx2winner
  have hy3inst : y3.base.roster = w.newRoster
      ∧ y3.base.threshold = w.newThreshold
      ∧ y3.adopted = some w
      ∧ y3.epoch = y2.epoch :=
    gossipResolveAll_installs_of_winner hy3winner
  have hz1inst : z1.base.roster = w.newRoster
      ∧ z1.base.threshold = w.newThreshold
      ∧ z1.adopted = some w
      ∧ z1.epoch = z.epoch :=
    gossipResolveAll_installs_of_winner hz1winner
  refine ⟨hx2inst.1.trans hy3inst.1.symm,
    hy3inst.1.trans hz1inst.1.symm,
    hx2inst.2.1.trans hy3inst.2.1.symm,
    hy3inst.2.1.trans hz1inst.2.1.symm,
    hx2inst.2.2.1.trans hy3inst.2.2.1.symm,
    hy3inst.2.2.1.trans hz1inst.2.2.1.symm,
    ?_, ?_, fun a => ?_⟩
  · rw [hx2inst.2.2.2, hx1epoch, hy3inst.2.2.2,
      hy2epoch]
    exact hepochxy
  · rw [hy3inst.2.2.2, hy2epoch, hz1inst.2.2.2]
    exact hepochxy.symm.trans hepochxz
  · have hc := epidemic3_culprits x y z ps a
    exact ⟨hc.1.trans hc.2.1.symm,
      hc.2.1.trans hc.2.2.symm,
      hc.1.trans hc.2.2.symm⟩

/-- With no proposal valid under the total union, the
    relay invents no agreement: `x`'s final roster is
    its step-1 roster, `y`'s final roster is its
    step-1 roster, and `z` keeps its own roster. The
    step-1 rosters are stated as such, not as the
    original rosters, because step 1 judges under
    `x ∪ y` alone and may already have moved `x` and
    `y` before the total union is known. -/
theorem epidemic3_no_winner
    {x y z : RosterForkState}
    {ps : List RecoveryProposal}
    (hprevxy : x.prevRoster = y.prevRoster)
    (hprevxz : x.prevRoster = z.prevRoster)
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              [x.base.culprits, y.base.culprits,
                z.base.culprits])) ps)
        = none) :
    (epidemic3 x y z ps).1.base.roster
        = (exchangePair x y ps).1.base.roster
      ∧ (epidemic3 x y z ps).2.1.base.roster
          = (exchangePair x y ps).2.base.roster
      ∧ (epidemic3 x y z ps).2.2.base.roster
          = z.base.roster := by
  rw [epidemic3_eq]
  dsimp only
  let x1 : RosterForkState := (exchangePair x y ps).1
  let y1 : RosterForkState := (exchangePair x y ps).2
  let y2 : RosterForkState := (exchangePair y1 z ps).1
  let z1 : RosterForkState := (exchangePair y1 z ps).2
  let x2 : RosterForkState := (exchangePair x1 y2 ps).1
  let y3 : RosterForkState := (exchangePair x1 y2 ps).2
  have hx1mem : ∀ a, a ∈ x1.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits :=
    fun a => (exchange_culprits x y ps a).1
  have hy1mem : ∀ a, a ∈ y1.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits :=
    fun a => (exchange_culprits x y ps a).2
  have hy2mem : ∀ a, a ∈ y2.base.culprits
      ↔ a ∈ x.base.culprits ∨ a ∈ y.base.culprits
        ∨ a ∈ z.base.culprits := by
    intro a
    have hraw := (exchange_culprits y1 z ps a).1
    rw [hy1mem a] at hraw
    exact hraw.trans or_assoc
  have hx1prev : x1.prevRoster = x.prevRoster :=
    gossipResolveAll_prevRoster x [y.base.culprits] ps
  have hy1prev : y1.prevRoster = y.prevRoster :=
    gossipResolveAll_prevRoster y [x.base.culprits] ps
  have hy2prev : y2.prevRoster = y.prevRoster :=
    (gossipResolveAll_prevRoster y1 [z.base.culprits]
      ps).trans hy1prev
  -- Step 2 has no winner either: `y1` merged with `z`
  -- already names the total union.
  have hstep2none : winnerList
      (validForkProposals
        (withCulprits y1
          (mergeAllCulprits
            (y1.base.culprits
              :: [z.base.culprits]))) ps)
      = none := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      (u := y1) (x := x)
      (css := [z.base.culprits])
      (css' := [y.base.culprits, z.base.culprits])
      (hy1prev.trans hprevxy.symm) (fun a => by
        rw [mem_mergeAllCulprits_pair,
          mem_mergeAllCulprits_triple, hy1mem a]
        exact or_assoc)]
    exact h
  -- Step 3 has no winner either: `x1` merged with
  -- `y2` names the total union.
  have hstep3none : winnerList
      (validForkProposals
        (withCulprits x1
          (mergeAllCulprits
            (x1.base.culprits
              :: [y2.base.culprits]))) ps)
      = none := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      (u := x1) (x := x)
      (css := [y2.base.culprits])
      (css' := [y.base.culprits, z.base.culprits])
      hx1prev (fun a => by
        rw [mem_mergeAllCulprits_pair,
          mem_mergeAllCulprits_triple, hx1mem a,
          hy2mem a]
        exact or_pair_or_total)]
    exact h
  have hstep2 : y2.base.roster = y1.base.roster
      ∧ z1.base.roster = z.base.roster :=
    exchange_no_winner
      (hy1prev.trans (hprevxy.symm.trans hprevxz))
      hstep2none
  have hstep3 : x2.base.roster = x1.base.roster
      ∧ y3.base.roster = y2.base.roster :=
    exchange_no_winner
      (hx1prev.trans (hprevxy.trans hy2prev.symm))
      hstep3none
  exact ⟨hstep3.1, hstep3.2.trans hstep2.1, hstep2.2⟩

/-- A proposal approved by anyone named by any of the
    three peers can never be the total-union winner
    the relay installs — even if the name is `z`'s and
    the proposal was valid for `x` and `y` at step 1,
    before `z`'s culprits reached `x` via `y`. -/
theorem epidemic3_named_approver_never_installed
    {x y z : RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              [x.base.culprits, y.base.culprits,
                z.base.culprits])) ps)
        = some w)
    (ha : a ∈ p.approvers)
    (hc : a ∈ x.base.culprits ∨ a ∈ y.base.culprits
      ∨ a ∈ z.base.culprits) :
    w ≠ p :=
  gossipResolveAll_merged_named_approver_never_installed
    h ha (mem_mergeAllCulprits_triple.mpr hc)

/-- A proposal seating anyone named by any of the
    three peers can never be the total-union winner
    either. -/
theorem epidemic3_named_seated_never_installed
    {x y z : RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits x
            (mergeAllCulprits
              [x.base.culprits, y.base.culprits,
                z.base.culprits])) ps)
        = some w)
    (ha : a ∈ p.newRoster)
    (hc : a ∈ x.base.culprits ∨ a ∈ y.base.culprits
      ∨ a ∈ z.base.culprits) :
    w ≠ p :=
  gossipResolveAll_merged_named_seated_never_installed
    h ha (mem_mergeAllCulprits_triple.mpr hc)

/-- Concrete instance: previous roster `[1, 2, 3, 4]`,
    epoch 1. X has named culprit 1 only, Y culprit 2
    only, Z culprit 3 only; all start on roster
    `[3, 4, 5, 6]`. The two smallest proposals
    (`[3, 4, 5, 6]` and `[3, 4, 5, 7]`, approvers
    `[3, 4]`) are valid under `x ∪ y = {1, 2}` (active
    signers `[3, 4]`), so step 1 installs
    `[3, 4, 5, 6]` on both X and Y — but both seat
    and are approved by Z's culprit 3, so they lose
    under the total union `{1, 2, 3}`, where the only
    active signer is 4. The relay carries 3 to X via
    Y: all three peers end on `[4, 5, 6, 7]`
    (approver `[4]`), culprit lists `[1, 2, 3]`,
    `[2, 1, 3]` and `[3, 2, 1]`, alarms 4, 8 and 8
    (Y resolves at every step, X twice, Z once). X
    and Z end on the same roster despite never
    exchanging directly. Checked by `decide`. -/
example :
    exchangePair
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2],
            5⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[4, 5, 6, 7], 3, [4]⟩]
      = (⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10],
            [1, 2], 3⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩,
         ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10],
            [2, 1], 6⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩)
    ∧ epidemic3
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [2],
            5⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [3],
            7⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[4, 5, 6, 7], 3, [4]⟩]
      = (⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
            [1, 2, 3], 4⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [4]⟩⟩,
         ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
            [2, 1, 3], 8⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [4]⟩⟩,
         ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
            [3, 2, 1], 8⟩,
          1, [1, 2, 3, 4],
          some ⟨[4, 5, 6, 7], 3, [4]⟩⟩) := by
  decide
