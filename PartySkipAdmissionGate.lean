import PartyGreedyAdmissionGate

/-! Phase 177: Party skip-admission gate —
an unaffordable rival no longer blocks the
rivals behind it.

Phase 176's greedy admission is a prefix rule:
it stops at the first rival whose marginal
price exceeds the remaining budget, even if
later rivals are free (replays cost nothing).
This phase defines `skipAdmit`, which skips a
rival that does not fit and keeps scanning:
admit the head iff its marginal price fits the
remaining budget (deducting the price and
adding it to `seen`), otherwise drop the head
without charging it and continue with the same
`seen` and budget. The headline
(`greedyAdmit_length_le_skipAdmit`) is that
skip-admission never admits fewer rivals than
the Phase 176 prefix rule at the same budget,
while never overspending
(`skipAdmit_affordable`). The admitted list is
a sublist of the rival sequence
(`skipAdmit_sublist`), so nothing is invented
or reordered; when the whole sequence is
affordable, skip-admission admits all of it
(`skipAdmit_eq_whole_of_affordable`) and then
agrees with greedy admission
(`skipAdmit_eq_greedyAdmit_of_affordable`).
Quorum survival for the admitted set needs
only the budget margin
(`cleanCoreAll_quorum_of_skipAdmit`).
Concretely (`party_skip_admission_concrete`)
skip-admission on the party-1 replay list at
budget 0 admits the whole list and keeps a
multi-core of at least 1.

Honest scope: skipping is with respect to the
given rival order and the listed rivals only —
a different order could admit a different set,
and skip-admission is not claimed to maximise
the admitted count over all subsets, nor is a
skipped rival guaranteed unaffordable at the
end (later admissions can cover its marginal
ids and make it cheap). Off-record or
unlisted-family equivocation is not priced
here, ids can be shared or multiplied, and no
real stake is slashed or spent. Real
lodgement, uncontrolled parties/clock, no
off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-176 TCB remain
benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- Computable skip admission: admit the head
    rival iff its marginal price fits the
    remaining budget, deduct the price, and
    recurse; if it does not fit, skip it
    uncharged and keep scanning the rest with
    the same seen set and budget. -/
def skipAdmit
    (f : List QuorumPresentation)
    (seen : List (List QuorumPresentation)) :
    List (List QuorumPresentation) → Nat →
      List (List QuorumPresentation)
  | [], _ => []
  | h :: rest, budget =>
      if marginalTotal f seen [h] ≤ budget then
        h :: skipAdmit f (seen ++ [h]) rest
          (budget - marginalTotal f seen [h])
      else skipAdmit f seen rest budget

/-- A head rival that fits is admitted, and
    scanning continues behind it. -/
theorem skipAdmit_head_admit
    {f : List QuorumPresentation}
    {seen rest : List (List QuorumPresentation)}
    {h : List QuorumPresentation} {budget : Nat}
    (hh : marginalTotal f seen [h] ≤ budget) :
    skipAdmit f seen (h :: rest) budget
      = h :: skipAdmit f (seen ++ [h]) rest
          (budget - marginalTotal f seen [h]) := by
  simp [skipAdmit, hh]

/-- A head rival that does not fit is skipped,
    not a stopping point: scanning continues
    behind it with the same seen set and
    budget. -/
theorem skipAdmit_head_skip
    {f : List QuorumPresentation}
    {seen rest : List (List QuorumPresentation)}
    {h : List QuorumPresentation} {budget : Nat}
    (hh : ¬ marginalTotal f seen [h] ≤ budget) :
    skipAdmit f seen (h :: rest) budget
      = skipAdmit f seen rest budget := by
  simp [skipAdmit, hh]

/-- Skip admission never overspends: the
    admitted rivals' marginal total fits the
    budget. -/
theorem skipAdmit_affordable
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    affordableSequence f seen
      (skipAdmit f seen rivals budget) budget := by
  induction rivals generalizing seen budget with
  | nil => exact affordable_nil f seen budget
  | cons h rest ih =>
      by_cases hh : marginalTotal f seen [h]
          ≤ budget
      · rw [skipAdmit_head_admit hh]
        have hrest := ih (seen := seen ++ [h])
          (budget := budget
            - marginalTotal f seen [h])
        unfold affordableSequence at hrest ⊢
        rw [marginalTotal_head_add]
        omega
      · rw [skipAdmit_head_skip hh]
        exact ih seen budget

/-- Headline: skip admission never admits fewer
    rivals than Phase 176 greedy prefix
    admission at the same seen set and budget —
    skipping an unaffordable rival can only
    help the rivals behind it. -/
theorem greedyAdmit_length_le_skipAdmit
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    (greedyAdmit f seen rivals budget).length
      ≤ (skipAdmit f seen rivals budget).length := by
  induction rivals generalizing seen budget with
  | nil => exact Nat.le_refl 0
  | cons h rest ih =>
      by_cases hh : marginalTotal f seen [h]
          ≤ budget
      · have hgreedy :
            greedyAdmit f seen (h :: rest) budget
              = h :: greedyAdmit f (seen ++ [h])
                  rest
                  (budget
                    - marginalTotal f seen [h]) := by
          simp [greedyAdmit, hh]
        rw [hgreedy, skipAdmit_head_admit hh]
        simp only [List.length_cons]
        have := ih (seen := seen ++ [h])
          (budget := budget
            - marginalTotal f seen [h])
        omega
      · have hgreedy :
            greedyAdmit f seen (h :: rest) budget
              = [] := by
          simp [greedyAdmit, hh]
        rw [hgreedy]
        exact Nat.zero_le _

/-- The admitted rivals are a sublist of the
    rival sequence: nothing invented, nothing
    reordered, each admitted rival admitted at
    most as many times as it appears. -/
theorem skipAdmit_sublist
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    List.Sublist (skipAdmit f seen rivals budget)
      rivals := by
  induction rivals generalizing seen budget with
  | nil => exact List.Sublist.slnil
  | cons h rest ih =>
      by_cases hh : marginalTotal f seen [h]
          ≤ budget
      · rw [skipAdmit_head_admit hh]
        exact List.Sublist.cons_cons h
          (ih (seen ++ [h])
            (budget - marginalTotal f seen [h]))
      · rw [skipAdmit_head_skip hh]
        exact List.Sublist.cons h (ih seen budget)

/-- Skip admission admits no more rivals than
    there are. -/
theorem skipAdmit_length_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    (skipAdmit f seen rivals budget).length
      ≤ rivals.length :=
  (skipAdmit_sublist f seen rivals budget).length_le

/-- Every admitted rival was in the rival
    sequence. -/
theorem mem_of_mem_skipAdmit
    {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    {budget : Nat} {g : List QuorumPresentation}
    (hg : g ∈ skipAdmit f seen rivals budget) :
    g ∈ rivals :=
  (skipAdmit_sublist f seen rivals budget).subset hg

/-- When the whole sequence fits, skip
    admission admits all of it: nothing is
    skipped when everything is affordable. -/
theorem skipAdmit_eq_whole_of_affordable
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat)
    (haff : affordableSequence f seen rivals
      budget) :
    skipAdmit f seen rivals budget = rivals := by
  induction rivals generalizing seen budget with
  | nil => rfl
  | cons h rest ih =>
      unfold affordableSequence at haff
      rw [marginalTotal_head_add] at haff
      have hh : marginalTotal f seen [h]
          ≤ budget := by omega
      rw [skipAdmit_head_admit hh]
      have hrest :
          affordableSequence f (seen ++ [h]) rest
            (budget - marginalTotal f seen [h]) := by
        unfold affordableSequence
        omega
      rw [ih _ _ hrest]

/-- When the whole sequence fits, skip
    admission and greedy prefix admission
    agree: both admit everything. -/
theorem skipAdmit_eq_greedyAdmit_of_affordable
    {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    {budget : Nat}
    (haff : affordableSequence f seen rivals
      budget) :
    skipAdmit f seen rivals budget
      = greedyAdmit f seen rivals budget := by
  rw [skipAdmit_eq_whole_of_affordable f seen
    rivals budget haff,
    greedyAdmit_eq_whole_of_affordable haff]

/-- Quorum survival for the skip-admitted set
    needs only the budget margin. -/
theorem cleanCoreAll_quorum_of_skipAdmit
    {k budget : Nat} {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    (hmargin : k
        + (unionEquivocatorIds f seen).length
        + budget
      ≤ distinctParties f) :
    k ≤ (cleanCoreAllIds f
      (seen ++ skipAdmit f seen rivals
        budget)).length :=
  cleanCoreAll_quorum_of_affordable
    (skipAdmit_affordable f seen rivals budget)
    hmargin

/-- Concretely: skip admission on the party-1
    replay list at budget 0 admits the whole
    list and keeps a multi-core of at least 1. -/
theorem party_skip_admission_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ skipAdmit [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 0
        = [[p, p], [p, p]]
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, haff, hcore⟩ :=
    party_budget_sequence_concrete
  exact ⟨p, hp, hverdict,
    skipAdmit_eq_whole_of_affordable [p, p]
      [[p, p], [p, p]] [[p, p], [p, p]] 0 haff,
    hcore⟩

#print axioms skipAdmit_head_admit
#print axioms skipAdmit_head_skip
#print axioms skipAdmit_affordable
#print axioms greedyAdmit_length_le_skipAdmit
#print axioms skipAdmit_sublist
#print axioms skipAdmit_length_le
#print axioms mem_of_mem_skipAdmit
#print axioms skipAdmit_eq_whole_of_affordable
#print axioms skipAdmit_eq_greedyAdmit_of_affordable
#print axioms cleanCoreAll_quorum_of_skipAdmit
#print axioms party_skip_admission_concrete
