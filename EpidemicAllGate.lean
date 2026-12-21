import EpidemicGossipGate

/-! Phase 94: Epidemic relay for any number of
peers — generalising Phase 93's three-peer relay.

Phase 93 proved the smallest relay schedule, for
three peers where two of them never exchange
directly. Phase 94 removes the "three": a carrier
peer `c` walks a list `xs` of peers, exchanging
with each in turn (`relayForward`), so by the end
of the walk the carrier names exactly the people
named by `c` or by any peer in `xs`
(`relayForward_carrier_culprits`) — culprits reach
the carrier through intermediaries, no full mesh.
The carrier then re-resolves the batch against the
total list it collected and walks the (updated)
peer list a second time, exchanging with each peer
again (`epidemicAll`). In the second walk the
carrier already names the total union and every
peer names a subset of it, so every exchange in
that walk judges under the total union.

Headline (`epidemicAll_converges_of_winner`): with
a shared previous roster and epoch across the
carrier and every peer, and a winner `w` under the
total union of all culprit lists, the final carrier
and every final peer install the same roster,
threshold, adopted proposal and epoch, and name
exactly the total union — however many peers there
are, and although most pairs never exchanged
directly. Culprit totality holds winner or not
(`epidemicAll_culprits`): nobody named by anyone
is lost, nobody is invented. With no proposal
valid under the total union, the second walk moves
no roster (`epidemicAll_no_winner`): the final
carrier roster is its first-walk roster and each
final peer roster is its first-walk roster,
pointwise — agreement is not invented where no
valid recovery exists under the total union. A
proposal approved by or seating anyone named by
the carrier or by any peer can never be the
total-union winner
(`epidemicAll_named_approver_never_installed`,
`epidemicAll_named_seated_never_installed`), even
if it won an early first-walk exchange before the
total union was known.

Honest scope: the schedule itself — the carrier
actually exchanging with every peer twice, in list
order, each exchange delivering both current
culprit lists and the same batch `ps` — is a
deployment assumption, not proved here. A peer the
carrier never reaches keeps its own judgement.
Equivocation (a peer sending different culprit
lists to different peers, or changing its list
between walks other than by these exchanges) is
not modelled or proved impossible. Convergence
still needs a shared previous roster and epoch.
Heads and alarm counters stay local and generally
differ (the carrier resolves once per exchange
plus once between walks; early peers resolve
twice, late peers also twice but under different
partial unions in the first walk). First-walk
intermediate states judge under partial unions
and may install a different roster; it is the
second walk, under the total union, that
converges. Validity is not monotone in culprit
growth, as in Phases 90/91/92/93. Modelled ids as
in Phases 82/85/86/87/88/89/90/91/92/93 —
signature binding, Sybil resistance, gossip
delivery and real-digest collision resistance
remain TCB/deployment items. Certificate existence
is not liveness.
-/

/-- `a` is named by the carrier or by some peer in
    the list: membership in the total union. -/
def TotalNamed (c : RosterForkState)
    (xs : List RosterForkState) (a : Nat) : Prop :=
  a ∈ c.base.culprits
    ∨ ∃ y ∈ xs, a ∈ y.base.culprits

/-- The total union as a merged culprit list names
    exactly the total union. -/
theorem mem_mergeAll_total
    {c : RosterForkState} {xs : List RosterForkState}
    {a : Nat} :
    a ∈ mergeAllCulprits
        (c.base.culprits
          :: xs.map fun z => z.base.culprits)
      ↔ TotalNamed c xs a := by
  rw [mem_mergeAllCulprits]
  constructor
  · rintro ⟨cs, hcs, ha⟩
    simp only [List.mem_cons] at hcs
    rcases hcs with rfl | hcs
    · exact Or.inl ha
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hcs
      exact Or.inr ⟨z, hz, ha⟩
  · rintro (ha | ⟨z, hz, ha⟩)
    · exact ⟨c.base.culprits, List.mem_cons_self, ha⟩
    · exact ⟨z.base.culprits,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, hz, rfl⟩), ha⟩

/-- One relay walk: the carrier exchanges with each
    peer in list order, carrying the growing culprit
    union to the next peer. Returns the final carrier
    and the updated peers, in the original order. -/
def relayForward : RosterForkState
    → List RosterForkState
    → List RecoveryProposal
    → RosterForkState × List RosterForkState
  | c, [], _ => (c, [])
  | c, y :: ys, ps =>
      ((relayForward (exchangePair c y ps).1 ys ps).1,
       (exchangePair c y ps).2
         :: (relayForward (exchangePair c y ps).1
              ys ps).2)

/-- The carrier's previous roster never moves during
    a relay walk. -/
theorem relayForward_carrier_prevRoster
    (c : RosterForkState) (xs : List RosterForkState)
    (ps : List RecoveryProposal) :
    (relayForward c xs ps).1.prevRoster
      = c.prevRoster := by
  induction xs generalizing c with
  | nil => rfl
  | cons y ys ih =>
    show (relayForward (exchangePair c y ps).1
        ys ps).1.prevRoster = c.prevRoster
    rw [ih]
    exact gossipResolveAll_prevRoster c
      [y.base.culprits] ps

/-- The carrier's epoch never moves during a relay
    walk. -/
theorem relayForward_carrier_epoch
    (c : RosterForkState) (xs : List RosterForkState)
    (ps : List RecoveryProposal) :
    (relayForward c xs ps).1.epoch = c.epoch := by
  induction xs generalizing c with
  | nil => rfl
  | cons y ys ih =>
    show (relayForward (exchangePair c y ps).1
        ys ps).1.epoch = c.epoch
    rw [ih]
    exact gossipResolveAll_epoch c
      [y.base.culprits] ps

/-- After one relay walk the carrier names exactly
    the total union: culprits from peers the carrier
    met late, and from peers it met early, are all
    carried to the end of the walk. Nobody is lost,
    nobody is invented. -/
theorem relayForward_carrier_culprits
    (c : RosterForkState) (xs : List RosterForkState)
    (ps : List RecoveryProposal) (a : Nat) :
    a ∈ (relayForward c xs ps).1.base.culprits
      ↔ TotalNamed c xs a := by
  induction xs generalizing c with
  | nil =>
    constructor
    · intro ha
      exact Or.inl ha
    · rintro (ha | ⟨y, hy, -⟩)
      · exact ha
      · simp at hy
  | cons y ys ih =>
    show a ∈ (relayForward (exchangePair c y ps).1
        ys ps).1.base.culprits ↔ _
    rw [ih]
    constructor
    · rintro (ha | ⟨z, hz, ha⟩)
      · have hmem := (exchange_culprits c y ps a).1
        rw [hmem] at ha
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr ⟨y, List.mem_cons_self, ha⟩
      · exact Or.inr
          ⟨z, List.mem_cons_of_mem y hz, ha⟩
    · rintro (ha | ⟨z, hz, ha⟩)
      · exact Or.inl
          ((exchange_culprits c y ps a).1.mpr (Or.inl ha))
      · simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Or.inl
            ((exchange_culprits c z ps a).1.mpr
              (Or.inr ha))
        · exact Or.inr ⟨z, hz, ha⟩

/-- Every peer after one relay walk keeps the
    previous roster and epoch of some peer before
    the walk (itself, in fact), and names only
    people in the total union. -/
theorem relayForward_peers_info
    (c : RosterForkState) (xs : List RosterForkState)
    (ps : List RecoveryProposal)
    {z : RosterForkState}
    (hz : z ∈ (relayForward c xs ps).2) :
    (∃ y ∈ xs, z.prevRoster = y.prevRoster
      ∧ z.epoch = y.epoch)
    ∧ ∀ a ∈ z.base.culprits, TotalNamed c xs a := by
  induction xs generalizing c with
  | nil => simp [relayForward] at hz
  | cons y ys ih =>
    have hz' : z = (exchangePair c y ps).2
        ∨ z ∈ (relayForward (exchangePair c y ps).1
            ys ps).2 := by
      simpa [relayForward] using hz
    rcases hz' with rfl | hz'
    · refine ⟨⟨y, List.mem_cons_self, ?_, ?_⟩,
        ?_⟩
      · exact gossipResolveAll_prevRoster y
          [c.base.culprits] ps
      · exact gossipResolveAll_epoch y
          [c.base.culprits] ps
      · intro a ha
        have hmem := (exchange_culprits c y ps a).2
        rw [hmem] at ha
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr
            ⟨y, List.mem_cons_self, ha⟩
    · obtain ⟨⟨w, hw, hprev, hepoch⟩, hsub⟩ :=
        ih _ hz'
      refine ⟨⟨w, List.mem_cons_of_mem y hw,
        hprev, hepoch⟩, ?_⟩
      intro a ha
      rcases hsub a ha with ha | ⟨w', hw', ha⟩
      · have hmem := (exchange_culprits c y ps a).1
        rw [hmem] at ha
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr
            ⟨y, List.mem_cons_self, ha⟩
      · exact Or.inr
          ⟨w', List.mem_cons_of_mem y hw', ha⟩

/-- A relay walk returns exactly as many peers as it
    was given, in order. -/
theorem relayForward_peers_length
    (c : RosterForkState) (xs : List RosterForkState)
    (ps : List RecoveryProposal) :
    (relayForward c xs ps).2.length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons y ys ih =>
    show ((exchangePair c y ps).2
        :: (relayForward (exchangePair c y ps).1
            ys ps).2).length = (y :: ys).length
    simp [ih]

/-- An exchange in which one side already names the
    total union and the other names a subset of it
    judges under the total union on both sides: with
    a total-union winner, both sides install it and
    both end naming exactly the total union. This is
    every exchange of the second relay walk. -/
theorem exchangePair_installs_of_total
    {c0 x y : RosterForkState}
    {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (hprevx : x.prevRoster = c0.prevRoster)
    (hepochx : x.epoch = c0.epoch)
    (hxtotal : ∀ a, a ∈ x.base.culprits
      ↔ TotalNamed c0 xs a)
    (hprevy : y.prevRoster = c0.prevRoster)
    (hepochy : y.epoch = c0.epoch)
    (hysub : ∀ a ∈ y.base.culprits,
      TotalNamed c0 xs a)
    (h : winnerList
        (validForkProposals
          (withCulprits c0
            (mergeAllCulprits
              (c0.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w) :
    (exchangePair x y ps).1.base.roster = w.newRoster
    ∧ (exchangePair x y ps).1.base.threshold
        = w.newThreshold
    ∧ (exchangePair x y ps).1.adopted = some w
    ∧ (exchangePair x y ps).1.epoch = c0.epoch
    ∧ (∀ a, a ∈ (exchangePair x y ps).1.base.culprits
        ↔ TotalNamed c0 xs a)
    ∧ (exchangePair x y ps).2.base.roster
        = w.newRoster
    ∧ (exchangePair x y ps).2.base.threshold
        = w.newThreshold
    ∧ (exchangePair x y ps).2.adopted = some w
    ∧ (exchangePair x y ps).2.epoch = c0.epoch
    ∧ ∀ a, a ∈ (exchangePair x y ps).2.base.culprits
        ↔ TotalNamed c0 xs a := by
  have hxwinner : winnerList
      (validForkProposals
        (withCulprits x
          (mergeAllCulprits
            (x.base.culprits
              :: [y.base.culprits]))) ps)
      = some w := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      (u := x) (x := c0)
      (css := [y.base.culprits])
      (css' := xs.map fun z => z.base.culprits)
      hprevx (fun a => by
        rw [mem_mergeAllCulprits_pair,
          mem_mergeAll_total, hxtotal a]
        constructor
        · rintro (ha | ha)
          · exact ha
          · exact hysub a ha
        · intro ha
          exact Or.inl ha)]
    exact h
  have hywinner : winnerList
      (validForkProposals
        (withCulprits y
          (mergeAllCulprits
            (y.base.culprits
              :: [x.base.culprits]))) ps)
      = some w := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      (u := y) (x := c0)
      (css := [x.base.culprits])
      (css' := xs.map fun z => z.base.culprits)
      hprevy (fun a => by
        rw [mem_mergeAllCulprits_pair,
          mem_mergeAll_total, hxtotal a]
        constructor
        · rintro (ha | ha)
          · exact hysub a ha
          · exact ha
        · intro ha
          exact Or.inr ha)]
    exact h
  have hxinst := gossipResolveAll_installs_of_winner
    hxwinner
  have hyinst := gossipResolveAll_installs_of_winner
    hywinner
  have hculp : ∀ a,
      a ∈ (exchangePair x y ps).1.base.culprits
        ↔ TotalNamed c0 xs a := by
    intro a
    rw [(exchange_culprits x y ps a).1, hxtotal a]
    constructor
    · rintro (ha | ha)
      · exact ha
      · exact hysub a ha
    · intro ha
      exact Or.inl ha
  refine ⟨hxinst.1, hxinst.2.1, hxinst.2.2.1,
    hxinst.2.2.2.trans hepochx, hculp,
    hyinst.1, hyinst.2.1, hyinst.2.2.1,
    hyinst.2.2.2.trans hepochy, fun a => ?_⟩
  rw [(exchange_culprits x y ps a).2, hxtotal a]
  constructor
  · rintro (ha | ha)
    · exact ha
    · exact hysub a ha
  · intro ha
    exact Or.inl ha

/-- The same exchange with no total-union winner
    moves neither roster, but both sides still end
    naming exactly the total union. -/
theorem exchangePair_no_winner_of_total
    {c0 x y : RosterForkState}
    {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    (hprevx : x.prevRoster = c0.prevRoster)
    (hxtotal : ∀ a, a ∈ x.base.culprits
      ↔ TotalNamed c0 xs a)
    (hprevy : y.prevRoster = c0.prevRoster)
    (hysub : ∀ a ∈ y.base.culprits,
      TotalNamed c0 xs a)
    (h : winnerList
        (validForkProposals
          (withCulprits c0
            (mergeAllCulprits
              (c0.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = none) :
    (exchangePair x y ps).1.base.roster
        = x.base.roster
    ∧ (exchangePair x y ps).2.base.roster
        = y.base.roster
    ∧ (∀ a, a ∈ (exchangePair x y ps).1.base.culprits
        ↔ TotalNamed c0 xs a)
    ∧ ∀ a, a ∈ (exchangePair x y ps).2.base.culprits
        ↔ TotalNamed c0 xs a := by
  have hxnone : winnerList
      (validForkProposals
        (withCulprits x
          (mergeAllCulprits
            (x.base.culprits
              :: [y.base.culprits]))) ps)
      = none := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      (u := x) (x := c0)
      (css := [y.base.culprits])
      (css' := xs.map fun z => z.base.culprits)
      hprevx (fun a => by
        rw [mem_mergeAllCulprits_pair,
          mem_mergeAll_total, hxtotal a]
        constructor
        · rintro (ha | ha)
          · exact ha
          · exact hysub a ha
        · intro ha
          exact Or.inl ha)]
    exact h
  have hrosters := exchange_no_winner
    (hprevx.trans hprevy.symm) hxnone
  refine ⟨hrosters.1, hrosters.2, fun a => ?_,
    fun a => ?_⟩
  · rw [(exchange_culprits x y ps a).1, hxtotal a]
    constructor
    · rintro (ha | ha)
      · exact ha
      · exact hysub a ha
    · intro ha
      exact Or.inl ha
  · rw [(exchange_culprits x y ps a).2, hxtotal a]
    constructor
    · rintro (ha | ha)
      · exact ha
      · exact hysub a ha
    · intro ha
      exact Or.inl ha

/-- Culprit totality of a relay walk whose carrier
    already names the total union and whose peers
    name subsets of it: carrier and every peer end
    naming exactly the total union, winner or not. -/
theorem relayForward_culprits_of_total
    {c0 : RosterForkState} {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {c : RosterForkState} {ys : List RosterForkState}
    (hctotal : ∀ a, a ∈ c.base.culprits
      ↔ TotalNamed c0 xs a)
    (hysub : ∀ y ∈ ys, ∀ a ∈ y.base.culprits,
      TotalNamed c0 xs a) :
    (∀ a, a ∈ (relayForward c ys ps).1.base.culprits
      ↔ TotalNamed c0 xs a)
    ∧ ∀ z ∈ (relayForward c ys ps).2, ∀ a,
        a ∈ z.base.culprits ↔ TotalNamed c0 xs a := by
  induction ys generalizing c with
  | nil =>
    refine ⟨hctotal, ?_⟩
    intro z hz
    simp [relayForward] at hz
  | cons y ys ih =>
    have hytotal : ∀ a,
        a ∈ (exchangePair c y ps).1.base.culprits
          ↔ TotalNamed c0 xs a := by
      intro a
      rw [(exchange_culprits c y ps a).1, hctotal a]
      constructor
      · rintro (ha | ha)
        · exact ha
        · exact hysub y (List.mem_cons_self) a ha
      · intro ha
        exact Or.inl ha
    obtain ⟨hcarrier, hpeers⟩ := ih hytotal
      (fun z hz => hysub z (List.mem_cons_of_mem y hz))
    refine ⟨hcarrier, ?_⟩
    intro z hz a
    have hz' : z = (exchangePair c y ps).2
        ∨ z ∈ (relayForward (exchangePair c y ps).1
            ys ps).2 := by
      simpa [relayForward] using hz
    rcases hz' with rfl | hz'
    · rw [(exchange_culprits c y ps a).2, hctotal a]
      constructor
      · rintro (ha | ha)
        · exact ha
        · exact hysub y (List.mem_cons_self) a ha
      · intro ha
        exact Or.inl ha
    · exact hpeers z hz' a

/-- A relay walk whose carrier already names the
    total union, has already installed the
    total-union winner, and whose peers share the
    previous roster and epoch and name subsets of
    the total union: the final carrier and every
    final peer install that same winner. -/
theorem relayForward_installs_of_total
    {c0 : RosterForkState} {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (h : winnerList
        (validForkProposals
          (withCulprits c0
            (mergeAllCulprits
              (c0.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w)
    {c : RosterForkState} {ys : List RosterForkState}
    (hprevc : c.prevRoster = c0.prevRoster)
    (hepochc : c.epoch = c0.epoch)
    (hctotal : ∀ a, a ∈ c.base.culprits
      ↔ TotalNamed c0 xs a)
    (hcinst : c.base.roster = w.newRoster
      ∧ c.base.threshold = w.newThreshold
      ∧ c.adopted = some w)
    (hys : ∀ y ∈ ys, y.prevRoster = c0.prevRoster
      ∧ y.epoch = c0.epoch
      ∧ ∀ a ∈ y.base.culprits, TotalNamed c0 xs a) :
    (relayForward c ys ps).1.base.roster
        = w.newRoster
    ∧ (relayForward c ys ps).1.base.threshold
        = w.newThreshold
    ∧ (relayForward c ys ps).1.adopted = some w
    ∧ (relayForward c ys ps).1.epoch = c0.epoch
    ∧ ∀ z ∈ (relayForward c ys ps).2,
        z.base.roster = w.newRoster
        ∧ z.base.threshold = w.newThreshold
        ∧ z.adopted = some w
        ∧ z.epoch = c0.epoch := by
  induction ys generalizing c with
  | nil =>
    refine ⟨hcinst.1, hcinst.2.1, hcinst.2.2,
      hepochc, ?_⟩
    intro z hz
    simp [relayForward] at hz
  | cons y ys ih =>
    obtain ⟨hprevy, hepochy, hysub⟩ :=
      hys y List.mem_cons_self
    have hex := exchangePair_installs_of_total
      hprevc hepochc hctotal hprevy hepochy hysub h
    have hprev' : (exchangePair c y ps).1.prevRoster
        = c0.prevRoster :=
      (gossipResolveAll_prevRoster c
        [y.base.culprits] ps).trans hprevc
    obtain ⟨h1, h2, h3, h4, hpeers⟩ := ih hprev'
      hex.2.2.2.1 hex.2.2.2.2.1
      ⟨hex.1, hex.2.1, hex.2.2.1⟩
      (fun z hz => hys z (List.mem_cons_of_mem y hz))
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro z hz
    have hz' : z = (exchangePair c y ps).2
        ∨ z ∈ (relayForward (exchangePair c y ps).1
            ys ps).2 := by
      simpa [relayForward] using hz
    rcases hz' with rfl | hz'
    · exact ⟨hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1,
        hex.2.2.2.2.2.2.2.1,
        hex.2.2.2.2.2.2.2.2.1⟩
    · exact hpeers z hz'

/-- Pointwise roster equality between two peer
    lists of the same length, in order. -/
inductive RosterEqList :
    List RosterForkState → List RosterForkState
      → Prop where
  | nil : RosterEqList [] []
  | cons {z y : RosterForkState}
      {zs ys : List RosterForkState} :
      z.base.roster = y.base.roster
      → RosterEqList zs ys
      → RosterEqList (z :: zs) (y :: ys)

/-- The same walk with no total-union winner moves
    no roster: the final carrier roster is the
    starting carrier roster and each final peer
    roster is the corresponding starting peer
    roster, pointwise. -/
theorem relayForward_no_winner_of_total
    {c0 : RosterForkState} {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    (h : winnerList
        (validForkProposals
          (withCulprits c0
            (mergeAllCulprits
              (c0.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = none)
    {c : RosterForkState} {ys : List RosterForkState}
    (hprevc : c.prevRoster = c0.prevRoster)
    (hctotal : ∀ a, a ∈ c.base.culprits
      ↔ TotalNamed c0 xs a)
    (hys : ∀ y ∈ ys, y.prevRoster = c0.prevRoster
      ∧ ∀ a ∈ y.base.culprits, TotalNamed c0 xs a) :
    (relayForward c ys ps).1.base.roster
        = c.base.roster
    ∧ RosterEqList (relayForward c ys ps).2 ys := by
  induction ys generalizing c with
  | nil => exact ⟨rfl, RosterEqList.nil⟩
  | cons y ys ih =>
    obtain ⟨hprevy, hysub⟩ := hys y List.mem_cons_self
    have hex := exchangePair_no_winner_of_total
      hprevc hctotal hprevy hysub h
    have hprev' : (exchangePair c y ps).1.prevRoster
        = c0.prevRoster :=
      (gossipResolveAll_prevRoster c
        [y.base.culprits] ps).trans hprevc
    obtain ⟨hcarrier, hpeers⟩ := ih hprev'
      hex.2.2.1
      (fun z hz => hys z (List.mem_cons_of_mem y hz))
    exact ⟨hcarrier.trans hex.1,
      RosterEqList.cons hex.2.1 hpeers⟩

/-- Epidemic relay for any number of peers: the
    carrier walks the peer list exchanging with each
    peer, re-resolves the batch against the total
    culprit list it collected, then walks the updated
    peer list a second time so every peer judges
    under the total union. Most pairs of peers never
    exchange directly. -/
def epidemicAll (c : RosterForkState)
    (xs : List RosterForkState)
    (ps : List RecoveryProposal) :
    RosterForkState × List RosterForkState :=
  relayForward
    (gossipResolveAll (relayForward c xs ps).1 [] ps)
    (relayForward c xs ps).2 ps

/-- The re-resolving carrier between the two walks
    names exactly the total union. -/
theorem epidemicAll_carrier_total
    (c : RosterForkState) (xs : List RosterForkState)
    (ps : List RecoveryProposal) (a : Nat) :
    a ∈ (gossipResolveAll (relayForward c xs ps).1
        [] ps).base.culprits
      ↔ TotalNamed c xs a := by
  rw [mem_gossipResolveAll_culprits]
  simp only [List.not_mem_nil, false_and, exists_false,
    or_false]
  exact relayForward_carrier_culprits c xs ps a

/-- First-walk peers of a carrier whose peers all
    share its previous roster and epoch themselves
    share that previous roster and epoch, and name
    only people in the total union. -/
theorem relayForward_peers_shared
    {c : RosterForkState} {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    (hall : ∀ y ∈ xs, y.prevRoster = c.prevRoster
      ∧ y.epoch = c.epoch)
    {z : RosterForkState}
    (hz : z ∈ (relayForward c xs ps).2) :
    z.prevRoster = c.prevRoster
    ∧ z.epoch = c.epoch
    ∧ ∀ a ∈ z.base.culprits, TotalNamed c xs a := by
  obtain ⟨⟨y, hy, hprev, hepoch⟩, hsub⟩ :=
    relayForward_peers_info c xs ps hz
  obtain ⟨hprevy, hepochy⟩ := hall y hy
  exact ⟨hprev.trans hprevy, hepoch.trans hepochy,
    hsub⟩

/-- The epidemic relay returns exactly as many peers
    as it was given. -/
theorem epidemicAll_peers_length
    (c : RosterForkState) (xs : List RosterForkState)
    (ps : List RecoveryProposal) :
    (epidemicAll c xs ps).2.length = xs.length := by
  unfold epidemicAll
  rw [relayForward_peers_length,
    relayForward_peers_length]

/-- Culprit totality, winner or not: after the
    epidemic relay the carrier and every peer name
    exactly the people named by the carrier or by
    any peer before it. Nobody is lost, nobody is
    invented, however many peers there are. -/
theorem epidemicAll_culprits
    (c : RosterForkState) (xs : List RosterForkState)
    (ps : List RecoveryProposal) :
    (∀ a, a ∈ (epidemicAll c xs ps).1.base.culprits
      ↔ TotalNamed c xs a)
    ∧ ∀ z ∈ (epidemicAll c xs ps).2, ∀ a,
        a ∈ z.base.culprits ↔ TotalNamed c xs a :=
  relayForward_culprits_of_total
    (epidemicAll_carrier_total c xs ps)
    (fun _z hz =>
      (relayForward_peers_info c xs ps hz).2)

/-- Headline: epidemic relay convergence for any
    number of peers, without a full mesh. With a
    shared previous roster and epoch across the
    carrier and every peer, and a winner `w` under
    the total union of all culprit lists, the final
    carrier and every final peer install the same
    roster, threshold, adopted proposal and epoch,
    and name exactly the total union. First-walk
    intermediate states judge under partial unions
    and may install a different roster; the second
    walk, under the total union, is what converges.
    Heads and alarm counters stay local. -/
theorem epidemicAll_converges_of_winner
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
    (epidemicAll c xs ps).1.base.roster = w.newRoster
    ∧ (epidemicAll c xs ps).1.base.threshold
        = w.newThreshold
    ∧ (epidemicAll c xs ps).1.adopted = some w
    ∧ (epidemicAll c xs ps).1.epoch = c.epoch
    ∧ ∀ z ∈ (epidemicAll c xs ps).2,
        z.base.roster = w.newRoster
        ∧ z.base.threshold = w.newThreshold
        ∧ z.adopted = some w
        ∧ z.epoch = c.epoch := by
  have hc1prev : (relayForward c xs ps).1.prevRoster
      = c.prevRoster :=
    relayForward_carrier_prevRoster c xs ps
  have hc1epoch : (relayForward c xs ps).1.epoch
      = c.epoch :=
    relayForward_carrier_epoch c xs ps
  have hwinner : winnerList
      (validForkProposals
        (withCulprits (relayForward c xs ps).1
          (mergeAllCulprits
            ((relayForward c xs ps).1.base.culprits
              :: []))) ps)
      = some w := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      (u := (relayForward c xs ps).1) (x := c)
      (css := [])
      (css' := xs.map fun z => z.base.culprits)
      hc1prev (fun a => by
        rw [mem_mergeAll_total]
        constructor
        · intro ha
          rw [mem_mergeAllCulprits] at ha
          obtain ⟨cs, hcs, ha⟩ := ha
          simp only [List.mem_cons, List.not_mem_nil,
            or_false] at hcs
          subst hcs
          exact (relayForward_carrier_culprits
            c xs ps a).mp ha
        · intro ha
          rw [mem_mergeAllCulprits]
          exact ⟨(relayForward c xs ps).1.base.culprits,
            by simp,
            (relayForward_carrier_culprits
              c xs ps a).mpr ha⟩)]
    exact h
  have hinst := gossipResolveAll_installs_of_winner
    hwinner
  have hprev2 : (gossipResolveAll
        (relayForward c xs ps).1 [] ps).prevRoster
      = c.prevRoster :=
    (gossipResolveAll_prevRoster _ [] ps).trans hc1prev
  have hepoch2 : (gossipResolveAll
        (relayForward c xs ps).1 [] ps).epoch
      = c.epoch :=
    hinst.2.2.2.trans hc1epoch
  exact relayForward_installs_of_total h hprev2
    hepoch2 (epidemicAll_carrier_total c xs ps)
    ⟨hinst.1, hinst.2.1, hinst.2.2.1⟩
    (fun z hz => relayForward_peers_shared hall hz)

/-- With no proposal valid under the total union,
    the epidemic relay invents no agreement: the
    final carrier roster is its first-walk roster
    and each final peer roster is its first-walk
    roster, pointwise. The first-walk rosters are
    stated as such, not as the original rosters,
    because the first walk judges under partial
    unions and may already have moved peers. -/
theorem epidemicAll_no_winner
    {c : RosterForkState} {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    (hall : ∀ y ∈ xs, y.prevRoster = c.prevRoster
      ∧ y.epoch = c.epoch)
    (h : winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = none) :
    (epidemicAll c xs ps).1.base.roster
        = (relayForward c xs ps).1.base.roster
    ∧ RosterEqList (epidemicAll c xs ps).2
        (relayForward c xs ps).2 := by
  have hc1prev : (relayForward c xs ps).1.prevRoster
      = c.prevRoster :=
    relayForward_carrier_prevRoster c xs ps
  have hnone : winnerList
      (validForkProposals
        (withCulprits (relayForward c xs ps).1
          (mergeAllCulprits
            ((relayForward c xs ps).1.base.culprits
              :: []))) ps)
      = none := by
    rw [winnerList_gossipResolveAll_eq_of_mem_eq
      (u := (relayForward c xs ps).1) (x := c)
      (css := [])
      (css' := xs.map fun z => z.base.culprits)
      hc1prev (fun a => by
        rw [mem_mergeAll_total]
        constructor
        · intro ha
          rw [mem_mergeAllCulprits] at ha
          obtain ⟨cs, hcs, ha⟩ := ha
          simp only [List.mem_cons, List.not_mem_nil,
            or_false] at hcs
          subst hcs
          exact (relayForward_carrier_culprits
            c xs ps a).mp ha
        · intro ha
          rw [mem_mergeAllCulprits]
          exact ⟨(relayForward c xs ps).1.base.culprits,
            by simp,
            (relayForward_carrier_culprits
              c xs ps a).mpr ha⟩)]
    exact h
  have hcarrier2 : (gossipResolveAll
        (relayForward c xs ps).1 [] ps).base.roster
      = (relayForward c xs ps).1.base.roster := by
    have heq := (gossipResolveAll_no_winner
      (x := (relayForward c xs ps).1)
      (y := (relayForward c xs ps).1)
      (css := []) (css' := [])
      rfl (fun _ => Iff.rfl) hnone).1
    rw [heq]
    exact withCulprits_roster _ _
  have hprev2 : (gossipResolveAll
        (relayForward c xs ps).1 [] ps).prevRoster
      = c.prevRoster :=
    (gossipResolveAll_prevRoster _ [] ps).trans hc1prev
  obtain ⟨hcarrier, hpeers⟩ :=
    relayForward_no_winner_of_total h hprev2
      (epidemicAll_carrier_total c xs ps)
      (fun z hz =>
        let hshared :=
          relayForward_peers_shared hall hz
        ⟨hshared.1, hshared.2.2⟩)
  exact ⟨hcarrier.trans hcarrier2, hpeers⟩

/-- A proposal approved by anyone named by the
    carrier or by any peer can never be the
    total-union winner the relay installs — even if
    it won an early first-walk exchange before that
    name reached the carrier. -/
theorem epidemicAll_named_approver_never_installed
    {c : RosterForkState} {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w)
    (ha : a ∈ p.approvers)
    (hc : TotalNamed c xs a) :
    w ≠ p :=
  gossipResolveAll_merged_named_approver_never_installed
    h ha (mem_mergeAll_total.mpr hc)

/-- A proposal seating anyone named by the carrier
    or by any peer can never be the total-union
    winner either. -/
theorem epidemicAll_named_seated_never_installed
    {c : RosterForkState} {xs : List RosterForkState}
    {ps : List RecoveryProposal}
    {w p : RecoveryProposal} {a : Nat}
    (h : winnerList
        (validForkProposals
          (withCulprits c
            (mergeAllCulprits
              (c.base.culprits
                :: xs.map fun z => z.base.culprits)))
          ps) = some w)
    (ha : a ∈ p.newRoster)
    (hc : TotalNamed c xs a) :
    w ≠ p :=
  gossipResolveAll_merged_named_seated_never_installed
    h ha (mem_mergeAll_total.mpr hc)

/-- Concrete instance: previous roster `[1, 2, 3, 4]`,
    epoch 1. Carrier X has named culprit 1 only,
    peer Y culprit 2 only, peer Z culprit 3 only; all
    start on roster `[3, 4, 5, 6]`. In the first
    walk X exchanges with Y under `{1, 2}` and Y
    installs `[3, 4, 5, 6]` (approvers `[3, 4]`, the
    active signers), then X exchanges with Z under
    the total union `{1, 2, 3}` and Z installs
    `[4, 5, 6, 7]` (approver `[4]`, the only active
    signer left) — so after one walk the peers
    disagree, Y still on the stale roster. The
    second walk carries Z's culprit 3 back to Y,
    whom Z never met: carrier and both peers end on
    `[4, 5, 6, 7]`, adopting the same proposal.
    Checked by `decide`. -/
example :
    (relayForward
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
         ⟨[4, 5, 6, 7], 3, [4]⟩]).2.map
        (fun z => z.base.roster)
      = [[3, 4, 5, 6], [4, 5, 6, 7]]
    ∧ (epidemicAll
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
         ⟨[4, 5, 6, 7], 3, [4]⟩]).1.base.roster
      = [4, 5, 6, 7]
    ∧ (epidemicAll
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
         ⟨[4, 5, 6, 7], 3, [4]⟩]).2.map
        (fun z => z.base.roster)
      = [[4, 5, 6, 7], [4, 5, 6, 7]]
    ∧ (epidemicAll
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
         ⟨[4, 5, 6, 7], 3, [4]⟩]).2.map
        (fun z => z.adopted)
      = [some ⟨[4, 5, 6, 7], 3, [4]⟩,
         some ⟨[4, 5, 6, 7], 3, [4]⟩] := by
  decide
