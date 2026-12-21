import MultiForkGate

/-! Phase 88: Fork-list gate — an arbitrary finite
same-epoch roster fork has one canonical winner,
whatever order the proposals arrive in.

Phase 87 proved order-independence for three peers and
said honestly that more than three were covered only
insofar as they reduce to genuine sequential merges.
Phase 88 removes the number three at the proposal
level: `winnerList` folds the Phase 86/87 pairwise
winner (`winner2`, exactly what a genuine `mergeFork`
installs) over any list of competing recovery
proposals. The winner is always one of the proposals
(`winnerList_mem`) and no proposal in the list is
canonically below it (`not_keyLt_winnerList`) — it is
the canonical minimum of the whole list, for any list
length. The key step is `not_keyLt_winner2_of_not_keyLt_right`:
anything that does not beat the right candidate cannot
beat the pairwise winner either, because the winner is
canonically at most the right candidate.

Headline: `winnerList_perm_keyEq` — permuting the list
(any gossip arrival order) cannot change the winning
roster or threshold. No distinctness hypothesis is
needed for that: if two proposals tie on roster and
threshold but differ in approvers, either may be
returned, but the installed roster/threshold is the
same. Under pairwise canonical distinctness the winner
proposal itself is unique (`winnerList_perm_eq_of_distinct`),
and on three distinct proposals the list winner is
exactly Phase 87's `winner3` (`winnerList_three`).

Honest scope: this is the proposal-level winner over a
list that reaches the gate. It does not by itself prove
that a deployment of more than three peers, each
merging state sequentially, stays genuine at every step
— a merge that stops being genuine because gossip named
a new culprit is inert by Phase 86, which is the safe
outcome, not convergence. Approver/roster ids are
modelled ids as in Phases 82/85/86/87: signature
binding, Sybil resistance of new roster ids, gossip
delivery and real-digest collision resistance remain
TCB/deployment items. Certificate existence is not
liveness.
-/

/-- Two proposals install the same roster and threshold
    (they may still differ in approvers). -/
def KeyEq (p q : RecoveryProposal) : Prop :=
  p.newRoster = q.newRoster
    ∧ p.newThreshold = q.newThreshold

/-- Key equality is symmetric. -/
theorem KeyEq.symm {p q : RecoveryProposal}
    (h : KeyEq p q) : KeyEq q p :=
  ⟨h.1.symm, h.2.symm⟩

/-- Key equality is transitive. -/
theorem KeyEq.trans {p q r : RecoveryProposal}
    (h₁ : KeyEq p q) (h₂ : KeyEq q r) : KeyEq p r :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Canonically equal proposals are ordered the same
    way against any third proposal, on the left. -/
theorem keyLt_of_keyEq_left {p q r : RecoveryProposal}
    (h : KeyEq p q) (hlt : keyLt p r = true) :
    keyLt q r = true := by
  obtain ⟨hr, ht⟩ := h
  simp only [keyLt, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hlt ⊢
  rcases hlt with hlt | ⟨hlt, hthr⟩
  · exact Or.inl (by rw [← hr]; exact hlt)
  · exact Or.inr ⟨by rw [← hr]; exact hlt,
      by rw [← ht]; exact hthr⟩

/-- Anything that does not beat the right candidate
    cannot beat the pairwise winner: the winner is
    canonically at most the right candidate. -/
theorem not_keyLt_winner2_of_not_keyLt_right
    {p a u : RecoveryProposal}
    (hu : ¬ keyLt p u = true) :
    ¬ keyLt p (winner2 a u) = true := by
  intro h
  rcases winner2_mem a u with hw | hw
  · rw [hw] at h
    rcases keyLt_trichotomy p u with h1 | h1 | h1
    · exact hu h1
    · have hua : keyLt u a = true :=
        keyLt_of_keyEq_left h1 h
      have hw2 : winner2 a u = u := by
        simp [winner2, hua]
      rw [hw] at hw2
      rw [hw2] at h
      exact hu h
    · have hua : keyLt u a = true := keyLt_trans h1 h
      have hw2 : winner2 a u = u := by
        simp [winner2, hua]
      rw [hw] at hw2
      rw [hw2] at h
      exact hu h
  · rw [hw] at h
    exact hu h

/-- The canonical winner of a whole list of competing
    proposals: fold the pairwise Phase 86/87 winner.
    `none` exactly for the empty list. -/
def winnerList : List RecoveryProposal →
    Option RecoveryProposal
  | [] => none
  | p :: ps =>
      match winnerList ps with
      | none => some p
      | some w => some (winner2 p w)

theorem winnerList_nil :
    winnerList [] = none := rfl

theorem winnerList_singleton (p : RecoveryProposal) :
    winnerList [p] = some p := rfl

theorem winnerList_cons_some {p w : RecoveryProposal}
    {ps : List RecoveryProposal}
    (h : winnerList ps = some w) :
    winnerList (p :: ps) = some (winner2 p w) := by
  simp [winnerList, h]

theorem winnerList_cons_none {p : RecoveryProposal}
    {ps : List RecoveryProposal}
    (h : winnerList ps = none) :
    winnerList (p :: ps) = some p := by
  simp [winnerList, h]

/-- No winner exactly when there are no proposals. -/
theorem winnerList_eq_none_iff
    {l : List RecoveryProposal} :
    winnerList l = none ↔ l = [] := by
  induction l with
  | nil => simp [winnerList]
  | cons p ps ih =>
      cases h : winnerList ps with
      | none =>
          rw [winnerList_cons_none h]
          simp
      | some w =>
          rw [winnerList_cons_some h]
          simp

/-- A nonempty fork always has a canonical winner. -/
theorem winnerList_some_of_ne_nil
    {l : List RecoveryProposal} (hl : l ≠ []) :
    ∃ w, winnerList l = some w := by
  cases h : winnerList l with
  | none =>
      exact absurd (winnerList_eq_none_iff.mp h) hl
  | some w => exact ⟨w, rfl⟩

/-- The list winner is one of the proposals: the gate
    invents no roster. -/
theorem winnerList_mem {l : List RecoveryProposal}
    {w : RecoveryProposal}
    (h : winnerList l = some w) : w ∈ l := by
  induction l generalizing w with
  | nil => simp [winnerList] at h
  | cons p ps ih =>
      cases hps : winnerList ps with
      | none =>
          rw [winnerList_cons_none hps] at h
          simp at h
          simp [h]
      | some u =>
          rw [winnerList_cons_some hps] at h
          simp at h
          rcases winner2_mem p u with hw | hw
          · simp [← h, hw]
          · have hu : u ∈ ps := ih hps
            simp [← h, hw, hu]

/-- No proposal in the list is canonically below the
    list winner: it is the canonical minimum of the
    whole list, at any length. -/
theorem not_keyLt_winnerList {l : List RecoveryProposal}
    {p w : RecoveryProposal}
    (hp : p ∈ l) (h : winnerList l = some w) :
    ¬ keyLt p w = true := by
  induction l generalizing w with
  | nil => simp at hp
  | cons a ps ih =>
      cases hps : winnerList ps with
      | none =>
          rw [winnerList_cons_none hps] at h
          simp at h
          have hps' : ps = [] :=
            winnerList_eq_none_iff.mp hps
          subst hps'
          simp at hp
          subst hp
          rw [← h, keyLt_irrefl]
          exact Bool.noConfusion
      | some u =>
          rw [winnerList_cons_some hps] at h
          simp at h
          rw [← h]
          simp at hp
          rcases hp with rfl | hp
          · exact not_keyLt_winner2_left p u
          · exact not_keyLt_winner2_of_not_keyLt_right
              (ih hp hps)

/-- Every nonempty list of proposals has a canonical
    minimum inside the list. -/
theorem exists_canonical_min
    {l : List RecoveryProposal} (hl : l ≠ []) :
    ∃ w, w ∈ l
      ∧ ∀ p ∈ l, ¬ keyLt p w = true := by
  obtain ⟨w, hw⟩ := winnerList_some_of_ne_nil hl
  exact ⟨w, winnerList_mem hw,
    fun p hp => not_keyLt_winnerList hp hw⟩

/-- Two canonical minima of the same list install the
    same roster and threshold. -/
theorem keyEq_of_minimal {l : List RecoveryProposal}
    {w w' : RecoveryProposal}
    (hw : w ∈ l) (hw' : w' ∈ l)
    (hmin : ∀ p ∈ l, ¬ keyLt p w = true)
    (hmin' : ∀ p ∈ l, ¬ keyLt p w' = true) :
    KeyEq w w' := by
  rcases keyLt_trichotomy w w' with h | h | h
  · exact absurd h (hmin' w hw)
  · exact h
  · exact absurd h (hmin w' hw')

/-- Headline: arrival order cannot change the outcome.
    Permuting the proposal list — any gossip order, any
    number of peers — leaves the winning roster and
    threshold exactly the same. No distinctness needed:
    a tie on roster/threshold may return either tied
    proposal, but installs the same roster/threshold. -/
theorem winnerList_perm_keyEq
    {l l' : List RecoveryProposal}
    {w w' : RecoveryProposal}
    (hperm : List.Perm l l')
    (h : winnerList l = some w)
    (h' : winnerList l' = some w') :
    KeyEq w w' := by
  have hw : w ∈ l' :=
    hperm.mem_iff.mp (winnerList_mem h)
  have hw' : w' ∈ l' := winnerList_mem h'
  refine keyEq_of_minimal hw hw' ?_
    (fun p hp => not_keyLt_winnerList hp h')
  intro p hp
  exact not_keyLt_winnerList
    (hperm.mem_iff.mpr hp) h

/-- Reversing the arrival order is a special case. -/
theorem winnerList_reverse_keyEq
    {l : List RecoveryProposal}
    {w w' : RecoveryProposal}
    (h : winnerList l = some w)
    (h' : winnerList l.reverse = some w') :
    KeyEq w w' :=
  winnerList_perm_keyEq
    (List.reverse_perm l).symm h h'

/-- Under pairwise canonical distinctness the winner
    proposal itself, not just its roster/threshold, is
    independent of arrival order. -/
theorem winnerList_perm_eq_of_distinct
    {l l' : List RecoveryProposal}
    {w w' : RecoveryProposal}
    (hperm : List.Perm l l')
    (hdist : ∀ p ∈ l, ∀ q ∈ l, p ≠ q →
      KeyDistinct p q)
    (h : winnerList l = some w)
    (h' : winnerList l' = some w') :
    w = w' := by
  by_cases hne : w = w'
  · exact hne
  · have hw : w ∈ l := winnerList_mem h
    have hw' : w' ∈ l :=
      hperm.mem_iff.mpr (winnerList_mem h')
    exact absurd (winnerList_perm_keyEq hperm h h')
      (hdist w hw w' hw' hne)

/-- On three canonically distinct proposals the list
    winner is exactly Phase 87's three-way winner. -/
theorem winnerList_three {p q r : RecoveryProposal}
    (hpq : KeyDistinct p q) (hpr : KeyDistinct p r)
    (hqr : KeyDistinct q r) :
    winnerList [p, q, r] = some (winner3 p q r) := by
  have hqr' : winnerList [q, r] = some (winner2 q r) :=
    winnerList_cons_some (winnerList_singleton r)
  rw [winnerList_cons_some hqr']
  simp only [Option.some.injEq]
  exact (winner2_assoc hpq hpr hqr).symm

/-- Concrete instance: four peers rotated from
    `[1, 2, 3, 4]` (approvers `[3, 4]`) to
    `[3, 4, 5, 9]`, `[3, 4, 5, 7]`, `[3, 4, 5, 8]` and
    `[3, 4, 5, 6]`, all threshold 3. Two different
    arrival orders both end on `[3, 4, 5, 6]`.
    Checked by `decide`. -/
example :
    winnerList
        [⟨[3, 4, 5, 9], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 8], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 6], 3, [3, 4]⟩]
      = some ⟨[3, 4, 5, 6], 3, [3, 4]⟩
    ∧ winnerList
        [⟨[3, 4, 5, 6], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 8], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 9], 3, [3, 4]⟩,
         ⟨[3, 4, 5, 7], 3, [3, 4]⟩]
      = some ⟨[3, 4, 5, 6], 3, [3, 4]⟩ := by
  decide
