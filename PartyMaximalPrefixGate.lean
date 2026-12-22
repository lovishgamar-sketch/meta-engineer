import PartyBudgetSequenceGate

/-! Phase 175: Party maximal-prefix gate —
the budget gate admits as much as it can.

Phase 174 turned the marginal total into a
budget admission rule, but a reject-everything
gate also satisfies a budget. This phase proves
liveness beside safety: for every rival
sequence and budget there is a maximal
affordable prefix
(`exists_maximalAffordablePrefix`) — a prefix
that fits the budget and cannot be extended by
the next rival without breaking it, unless the
sequence is exhausted. So the gate never stops
early out of caution and never overspends: it
admits exactly up to the budget boundary. If
the whole sequence is affordable, every maximal
prefix is the whole sequence
(`maximal_prefix_eq_whole_of_affordable`), so
nothing is dropped when everything fits. The
next rival after a maximal prefix provably
pushes the marginal total past the budget
(`maximal_prefix_next_exceeds_budget`), the
admitted prefix itself is affordable
(`affordable_of_maximal_prefix`) and no longer
than the sequence
(`maximal_prefix_length_le`), and quorum
survival for the admitted prefix needs only
the budget margin
(`cleanCoreAll_quorum_of_maximal_prefix`).
Concretely (`party_maximal_prefix_concrete`)
replaying the party-1 presentation's rival
list at budget 0 has a maximal prefix equal to
the whole list and keeps a multi-core of at
least 1.

Honest scope: maximality is with respect to
the given rival order and the listed rivals
only — a different order could admit a
different set, off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent. Real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries,
complete lodged lists, collision-resistant
hashes, a real frontier baseline, and all
Phase 130-174 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold. The
v1 proposer is still synthetic, not a frontier
LLM, and no lower-cost or superiority claim
is made.
-/

/-- A maximal affordable prefix: `a` is a prefix
    of `rivals`, it fits the budget, and the
    next rival (if any) cannot be added without
    breaking the budget. -/
def MaximalAffordablePrefix
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat)
    (a : List (List QuorumPresentation)) : Prop :=
  ∃ b, rivals = a ++ b
    ∧ affordableSequence f seen a budget
    ∧ ∀ x t, b = x :: t →
        ¬ affordableSequence f seen (a ++ [x]) budget

/-- Headline (liveness): a maximal affordable
    prefix always exists. The gate admits rivals
    in order until the next one would break the
    budget or the sequence runs out — it never
    has to reject everything to stay in budget,
    and it never stops while the next rival
    still fits. -/
theorem exists_maximalAffordablePrefix
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    ∃ a, MaximalAffordablePrefix f seen rivals
      budget a := by
  induction rivals generalizing seen budget with
  | nil =>
      exact ⟨[], [], rfl, affordable_nil f seen budget,
        fun _ _ hb => by simp at hb⟩
  | cons h rest ih =>
      by_cases hh : affordableSequence f seen [h] budget
      · obtain ⟨a, b, hsplit, haff, hmax⟩ :=
          ih (seen := seen ++ [h])
            (budget := budget
              - marginalTotal f seen [h])
        refine ⟨h :: a, b, ?_, ?_, ?_⟩
        · rw [hsplit]; rfl
        · have hdecomp :
              marginalTotal f seen (h :: a)
                = marginalTotal f seen [h]
                  + marginalTotal f (seen ++ [h]) a := by
            have happ :=
              marginalTotal_append f seen [h] a
            simpa using happ
          unfold affordableSequence at hh haff ⊢
          omega
        · intro x t hb hcontra
          apply hmax x t hb
          have hdecomp :
              marginalTotal f seen ((h :: a) ++ [x])
                = marginalTotal f seen [h]
                  + marginalTotal f (seen ++ [h])
                      (a ++ [x]) := by
            have happ := marginalTotal_append f seen
              [h] (a ++ [x])
            simpa using happ
          unfold affordableSequence at hh hcontra ⊢
          omega
      · refine ⟨[], h :: rest, rfl,
          affordable_nil f seen budget, ?_⟩
        intro x t hb
        simp only [List.cons.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        simpa using hh

/-- The admitted prefix of a maximal prefix is
    affordable: safety is kept. -/
theorem affordable_of_maximal_prefix
    {f : List QuorumPresentation}
    {seen rivals a : List (List QuorumPresentation)}
    {budget : Nat}
    (hmax : MaximalAffordablePrefix f seen rivals
      budget a) :
    affordableSequence f seen a budget := by
  obtain ⟨-, -, haff, -⟩ := hmax
  exact haff

/-- A maximal prefix is no longer than the whole
    sequence. -/
theorem maximal_prefix_length_le
    {f : List QuorumPresentation}
    {seen rivals a : List (List QuorumPresentation)}
    {budget : Nat}
    (hmax : MaximalAffordablePrefix f seen rivals
      budget a) :
    a.length ≤ rivals.length := by
  obtain ⟨b, hsplit, -, -⟩ := hmax
  rw [hsplit, List.length_append]
  omega

/-- If the whole sequence is affordable, every
    maximal prefix is the whole sequence: when
    everything fits, nothing is dropped. -/
theorem maximal_prefix_eq_whole_of_affordable
    {f : List QuorumPresentation}
    {seen rivals a : List (List QuorumPresentation)}
    {budget : Nat}
    (hmax : MaximalAffordablePrefix f seen rivals
      budget a)
    (haff : affordableSequence f seen rivals
      budget) :
    a = rivals := by
  obtain ⟨b, hsplit, -, hnext⟩ := hmax
  cases b with
  | nil => simpa using hsplit.symm
  | cons x t =>
      exfalso
      apply hnext x t rfl
      have hdecomp : rivals = (a ++ [x]) ++ t := by
        rw [hsplit]; simp
      rw [hdecomp] at haff
      exact affordable_prefix haff

/-- The next rival after a maximal prefix
    provably pushes the marginal total past the
    budget: stopping there is forced by the
    price, not by caution. -/
theorem maximal_prefix_next_exceeds_budget
    {f : List QuorumPresentation}
    {seen rivals a b : List (List QuorumPresentation)}
    {budget : Nat} {x : List QuorumPresentation}
    {t : List (List QuorumPresentation)}
    (hmax : MaximalAffordablePrefix f seen rivals
      budget a)
    (hsplit : rivals = a ++ b) (hb : b = x :: t) :
    budget < marginalTotal f seen (a ++ [x]) := by
  obtain ⟨b', hsplit', -, hnext⟩ := hmax
  have hbb : b = b' :=
    List.append_cancel_left
      (hsplit.symm.trans hsplit')
  subst hbb
  have hnot := hnext x t hb
  unfold affordableSequence at hnot
  omega

/-- Quorum survival for the admitted prefix
    needs only the budget margin. -/
theorem cleanCoreAll_quorum_of_maximal_prefix
    {k budget : Nat} {f : List QuorumPresentation}
    {seen rivals a : List (List QuorumPresentation)}
    (hmax : MaximalAffordablePrefix f seen rivals
      budget a)
    (hmargin : k
        + (unionEquivocatorIds f seen).length
        + budget
      ≤ distinctParties f) :
    k ≤ (cleanCoreAllIds f (seen ++ a)).length :=
  cleanCoreAll_quorum_of_affordable
    (affordable_of_maximal_prefix hmax) hmargin

/-- Concretely: replaying the party-1
    presentation's rival list at budget 0 has a
    maximal affordable prefix equal to the whole
    list, and keeps a multi-core of at least 1. -/
theorem party_maximal_prefix_concrete :
    ∃ p : QuorumPresentation,
      ∃ a : List (List QuorumPresentation),
        p.record = [(1, 0, 100, 70203)]
        ∧ partyQuorumVerdict 1 [p, p]
        ∧ MaximalAffordablePrefix [p, p]
            [[p, p], [p, p]] [[p, p], [p, p]] 0 a
        ∧ a = [[p, p], [p, p]]
        ∧ 1 ≤ (cleanCoreAllIds [p, p]
            [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, haff, hcore⟩ :=
    party_budget_sequence_concrete
  obtain ⟨a, hmax⟩ := exists_maximalAffordablePrefix
    [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 0
  exact ⟨p, a, hp, hverdict, hmax,
    maximal_prefix_eq_whole_of_affordable hmax haff,
    hcore⟩

#print axioms exists_maximalAffordablePrefix
#print axioms affordable_of_maximal_prefix
#print axioms maximal_prefix_length_le
#print axioms maximal_prefix_eq_whole_of_affordable
#print axioms maximal_prefix_next_exceeds_budget
#print axioms cleanCoreAll_quorum_of_maximal_prefix
#print axioms party_maximal_prefix_concrete
