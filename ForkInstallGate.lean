import ForkListGate

/-! Phase 89: Fork-install gate — batch fork resolution
at the state level.

Phase 88 proved that any list of competing recovery
proposals has one canonical winner (`winnerList`),
independent of arrival order, but it was a
proposal-level statement: nothing installed that winner
into a `RosterForkState`, and nothing re-judged the
proposals before picking. Phase 89 closes that gap for
a batch that has reached one peer.

`resolveForkList x ps` first filters `ps` to the
proposals that pass the Phase 82 recovery rule against
the shared previous roster with the local culprit list
(`validForkProposals`), then installs the Phase 88
canonical winner of the survivors: roster, threshold
and adopted proposal become the winner's, the alarm
counter rises by one so the fork stays visible, and
epoch, previous roster, head and culprits are kept
verbatim. An invalid proposal — culprit-approved,
culprit-seated, minority-threshold, non-unanimous —
can neither win nor block the batch: it is filtered
out before the winner is chosen
(`resolveForkList_invalid_never_installed`), and a
batch with no valid proposal at all is a total no-op
(`resolveForkList_all_invalid`). Arrival order cannot
change the installed roster or threshold
(`resolveForkList_perm`), the installed winner is
canonically minimal among the *valid* proposals
(`resolveForkList_minimal`), and its threshold is a
feasible strict majority of its roster
(`resolveForkList_majority`).

Honest scope: the batch is judged against the local
culprit list and the local previous roster. Merging
culprits learned from peers first (Phase 81 ordering,
as `mergeFork` does pairwise) and delivering the batch
to every peer remain deployment steps; a peer that
never receives the batch keeps its roster. Approver and
roster ids are modelled ids as in Phases 82/85/86/87/88
— signature binding, Sybil resistance of new roster
ids, gossip delivery and real-digest collision
resistance remain TCB/deployment items. Re-running the
same batch keeps the installed roster but raises the
alarm again: the fork is still being reported, and
this phase does not claim idempotence of the alarm
counter. Certificate existence is not liveness.
-/

/-- The base a batch of competing proposals is
    re-judged against: the shared previous roster with
    the local culprit list. Only roster and culprits
    matter to `recoveryOk`. -/
def forkJudgeBase (x : RosterForkState) :
    UnifiedWitnessState :=
  ⟨x.prevRoster, 0, x.base.head, x.base.culprits,
    x.base.alarms⟩

/-- The proposals in a batch that pass the Phase 82
    recovery rule against the judge base. Invalid
    proposals are removed before any winner is chosen,
    so they can neither win nor veto the batch. -/
def validForkProposals (x : RosterForkState)
    (ps : List RecoveryProposal) :
    List RecoveryProposal :=
  ps.filter (fun p => recoveryOk (forkJudgeBase x) p)

/-- Batch fork resolution: install the canonical winner
    of the valid proposals, alarm raised; no valid
    proposal, no change at all. -/
def resolveForkList (x : RosterForkState)
    (ps : List RecoveryProposal) : RosterForkState :=
  match winnerList (validForkProposals x ps) with
  | none => x
  | some w =>
      ⟨⟨w.newRoster, w.newThreshold, x.base.head,
          x.base.culprits, x.base.alarms + 1⟩,
        x.epoch, x.prevRoster, some w⟩

/-- Membership in the valid sub-batch is exactly
    membership plus passing the recovery rule. -/
theorem mem_validForkProposals
    {x : RosterForkState} {ps : List RecoveryProposal}
    {p : RecoveryProposal} :
    p ∈ validForkProposals x ps
      ↔ p ∈ ps ∧ recoveryOk (forkJudgeBase x) p = true := by
  simp [validForkProposals]

/-- With a winner, resolution installs exactly that
    winner's roster, threshold and proposal. -/
theorem resolveForkList_of_winner
    {x : RosterForkState} {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (h : winnerList (validForkProposals x ps)
      = some w) :
    resolveForkList x ps
      = ⟨⟨w.newRoster, w.newThreshold, x.base.head,
            x.base.culprits, x.base.alarms + 1⟩,
          x.epoch, x.prevRoster, some w⟩ := by
  simp [resolveForkList, h]

/-- With no valid proposal, resolution is the identity. -/
theorem resolveForkList_of_no_winner
    {x : RosterForkState} {ps : List RecoveryProposal}
    (h : winnerList (validForkProposals x ps)
      = none) :
    resolveForkList x ps = x := by
  simp [resolveForkList, h]

/-- An empty batch changes nothing. -/
theorem resolveForkList_empty (x : RosterForkState) :
    resolveForkList x [] = x :=
  resolveForkList_of_no_winner rfl

/-- A batch in which every proposal is invalid —
    culprit-approved, minority, non-unanimous, whatever
    the reason — is a total no-op. Invalid work cannot
    move the roster even by arriving in a batch. -/
theorem resolveForkList_all_invalid
    {x : RosterForkState} {ps : List RecoveryProposal}
    (h : ∀ p ∈ ps,
      ¬ recoveryOk (forkJudgeBase x) p = true) :
    resolveForkList x ps = x := by
  apply resolveForkList_of_no_winner
  rw [winnerList_eq_none_iff]
  exact List.filter_eq_nil_iff.mpr h

/-- The installed winner really was in the batch and
    really passed the recovery rule: the gate invents
    no roster and installs no invalid proposal. -/
theorem resolveForkList_winner_valid
    {x : RosterForkState} {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (h : winnerList (validForkProposals x ps)
      = some w) :
    w ∈ ps ∧ recoveryOk (forkJudgeBase x) w = true :=
  mem_validForkProposals.mp (winnerList_mem h)

/-- No invalid proposal is ever the installed winner,
    however canonically small its roster is. A
    culprit-approved proposal with the smallest roster
    in the batch still loses to every valid one,
    because it never reaches the winner fold. -/
theorem resolveForkList_invalid_never_installed
    {x : RosterForkState} {ps : List RecoveryProposal}
    {w p : RecoveryProposal}
    (h : winnerList (validForkProposals x ps)
      = some w)
    (hp : ¬ recoveryOk (forkJudgeBase x) p = true) :
    w ≠ p := by
  intro hwp
  exact hp (hwp ▸ (resolveForkList_winner_valid h).2)

/-- The installed winner is canonically minimal among
    the valid proposals: no valid competitor is below
    it. (An invalid competitor may be canonically
    smaller; that is exactly the point of filtering
    first.) -/
theorem resolveForkList_minimal
    {x : RosterForkState} {ps : List RecoveryProposal}
    {w p : RecoveryProposal}
    (h : winnerList (validForkProposals x ps)
      = some w)
    (hp : p ∈ ps)
    (hok : recoveryOk (forkJudgeBase x) p = true) :
    ¬ keyLt p w = true :=
  not_keyLt_winnerList
    (mem_validForkProposals.mpr ⟨hp, hok⟩) h

/-- Resolution never rewrites history or the epoch:
    epoch, previous roster, head and culprits are kept
    verbatim, and the alarm counter either stays (no
    valid proposal) or rises by exactly one. -/
theorem resolveForkList_preserves
    (x : RosterForkState)
    (ps : List RecoveryProposal) :
    (resolveForkList x ps).epoch = x.epoch
      ∧ (resolveForkList x ps).prevRoster
          = x.prevRoster
      ∧ (resolveForkList x ps).base.head = x.base.head
      ∧ (resolveForkList x ps).base.culprits
          = x.base.culprits
      ∧ ((resolveForkList x ps).base.alarms
            = x.base.alarms
          ∨ (resolveForkList x ps).base.alarms
            = x.base.alarms + 1) := by
  cases h : winnerList (validForkProposals x ps) with
  | none =>
      rw [resolveForkList_of_no_winner h]
      exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | some w =>
      rw [resolveForkList_of_winner h]
      exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩

/-- The installed threshold is a feasible strict
    majority of the installed roster: batch resolution
    cannot weaken the quorum rule to a minority, even
    if a minority proposal was canonically smallest. -/
theorem resolveForkList_majority
    {x : RosterForkState} {ps : List RecoveryProposal}
    {w : RecoveryProposal}
    (h : winnerList (validForkProposals x ps)
      = some w) :
    (resolveForkList x ps).base.roster.length
        < 2 * (resolveForkList x ps).base.threshold
      ∧ (resolveForkList x ps).base.threshold
          ≤ (resolveForkList x ps).base.roster.length := by
  have hok := (resolveForkList_winner_valid h).2
  rw [resolveForkList_of_winner h]
  exact ⟨recovery_majority_threshold hok,
    recovery_threshold_le_roster hok⟩

/-- Headline: arrival order cannot change the outcome.
    Permuting the batch — any gossip order, any number
    of peers — installs the same roster and threshold.
    No distinctness hypothesis is needed: a tie on
    roster/threshold may adopt either tied proposal,
    but installs the same roster/threshold, and an
    all-invalid batch stays inert in every order. -/
theorem resolveForkList_perm
    {x : RosterForkState}
    {ps ps' : List RecoveryProposal}
    (hperm : List.Perm ps ps') :
    (resolveForkList x ps).base.roster
        = (resolveForkList x ps').base.roster
      ∧ (resolveForkList x ps).base.threshold
          = (resolveForkList x ps').base.threshold := by
  have hfperm : List.Perm (validForkProposals x ps)
      (validForkProposals x ps') :=
    hperm.filter _
  cases h : winnerList (validForkProposals x ps) with
  | none =>
      have h' : winnerList (validForkProposals x ps')
          = none := by
        rw [winnerList_eq_none_iff] at h ⊢
        cases hb : validForkProposals x ps' with
        | nil => rfl
        | cons q qs =>
            exfalso
            have hlen := hfperm.length_eq
            rw [h, hb] at hlen
            simp at hlen
      rw [resolveForkList_of_no_winner h,
        resolveForkList_of_no_winner h']
      exact ⟨rfl, rfl⟩
  | some w =>
      cases h' : winnerList (validForkProposals x ps')
          with
      | none =>
          exfalso
          rw [winnerList_eq_none_iff] at h'
          have hlen := hfperm.length_eq
          rw [h'] at hlen
          cases ha : validForkProposals x ps with
          | nil =>
              rw [ha, winnerList_nil] at h
              cases h
          | cons q qs => rw [ha] at hlen; simp at hlen
      | some w' =>
          have hkey := winnerList_perm_keyEq hfperm h h'
          rw [resolveForkList_of_winner h,
            resolveForkList_of_winner h']
          exact ⟨hkey.1, hkey.2⟩

/-- A single valid proposal installs itself. -/
theorem resolveForkList_singleton_valid
    {x : RosterForkState} {p : RecoveryProposal}
    (hok : recoveryOk (forkJudgeBase x) p = true) :
    resolveForkList x [p]
      = ⟨⟨p.newRoster, p.newThreshold, x.base.head,
            x.base.culprits, x.base.alarms + 1⟩,
          x.epoch, x.prevRoster, some p⟩ := by
  apply resolveForkList_of_winner
  have hv : validForkProposals x [p] = [p] := by
    simp [validForkProposals, hok]
  rw [hv]
  exact winnerList_singleton p

/-- A single invalid proposal is inert, exactly as in
    the pairwise Phase 86 merge. -/
theorem resolveForkList_singleton_invalid
    {x : RosterForkState} {p : RecoveryProposal}
    (hok : ¬ recoveryOk (forkJudgeBase x) p = true) :
    resolveForkList x [p] = x :=
  resolveForkList_all_invalid (by
    intro q hq
    simp at hq
    rw [hq]
    exact hok)

/-- Concrete instance: previous roster `[1, 2, 3, 4]`,
    culprits `[1, 2]`, so the active approvers are
    `[3, 4]`. The canonically smallest proposal
    (`[3, 4, 5, 6]`) is approved by culprit 1 and is
    filtered out; of the valid `[3, 4, 5, 7]` and
    `[3, 4, 5, 8]` (threshold 3, approvers `[3, 4]`),
    `[3, 4, 5, 7]` installs, in either arrival order,
    alarm raised, epoch and culprits kept. Checked by
    `decide`. -/
example :
    resolveForkList
        ⟨⟨[3, 4, 5, 8], 3, treeHeadOf [20, 10], [1, 2],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 8], 3, [3, 4]⟩⟩
        [⟨[3, 4, 5, 6], 3, [1, 3, 4]⟩,
         ⟨[3, 4, 5, 8], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩]
      = ⟨⟨[3, 4, 5, 7], 3, treeHeadOf [20, 10], [1, 2],
            3⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 7], 3, [3, 4]⟩⟩
    ∧ resolveForkList
        ⟨⟨[3, 4, 5, 8], 3, treeHeadOf [20, 10], [1, 2],
            2⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 8], 3, [3, 4]⟩⟩
        [⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 6], 3, [1, 3, 4]⟩,
         ⟨[3, 4, 5, 8], 3, [3, 4]⟩]
      = ⟨⟨[3, 4, 5, 7], 3, treeHeadOf [20, 10], [1, 2],
            3⟩,
          1, [1, 2, 3, 4],
          some ⟨[3, 4, 5, 7], 3, [3, 4]⟩⟩ := by
  decide
