import PartyMarginalTotalGate

/-! Phase 174: Party budget-sequence gate —
a hard budget on the marginal total.

Phase 173 priced a whole rival sequence
exactly (`marginalTotal`). This phase turns
that price into an admission rule:
`affordableSequence f seen rivals budget`
holds iff the marginal total fits the budget.
Headline (`affordable_iff_union_le`):
affordability is exactly the statement that
the final union price stays within the seen
price plus the budget — the budget caps the
true deduplicated exclusion price, not the
inflated sum of single-rival counts. The
marginal total is the exact minimal budget:
it is affordable at its own total
(`affordable_exact_budget`) and at no smaller
budget (`not_affordable_below_total`), and
affordability is monotone in the budget
(`affordable_mono_budget`). Prefixes of an
affordable sequence are affordable at the same
budget (`affordable_prefix`), split budgets
compose over concatenated blocks
(`affordable_append_of_split`), replaying
already-seen rivals is affordable at budget 0
(`affordable_replay_zero`), and from scratch
affordability is order-invariant
(`affordable_nil_perm`) even though individual
marginals are not. A budget covering the sum
of single-rival counts is sufficient but not
necessary (`affordable_of_sum_single_le`).
Quorum survival needs only the budget margin,
not the exact total
(`cleanCoreAll_quorum_of_affordable`).
Concretely (`party_budget_sequence_concrete`)
replaying the party-1 presentation's rival
list is affordable at budget 0 and keeps a
multi-core of at least 1.

Honest scope: the budget caps only ids shown
equivocating against listed rivals — off-record
or unlisted-family equivocation is not priced
here, ids can be shared or multiplied, and no
real stake is slashed or spent. Real
lodgement, uncontrolled parties/clock, no
off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-173 TCB remain
benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- A rival sequence is affordable at a budget
    iff its marginal total fits the budget. -/
def affordableSequence
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) : Prop :=
  marginalTotal f seen rivals ≤ budget

/-- Headline: affordability is exactly the final
    union price staying within the seen price
    plus the budget. -/
theorem affordable_iff_union_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    affordableSequence f seen rivals budget
      ↔ (unionEquivocatorIds f (seen ++ rivals)).length
          ≤ (unionEquivocatorIds f seen).length
            + budget := by
  unfold affordableSequence
  have h := union_append_eq_add_marginalTotal
    f seen rivals
  omega

/-- Affordability is monotone in the budget:
    a bigger budget never rejects what a
    smaller one admitted. -/
theorem affordable_mono_budget
    {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    {budget budget' : Nat}
    (hle : budget ≤ budget')
    (h : affordableSequence f seen rivals budget) :
    affordableSequence f seen rivals budget' :=
  Nat.le_trans h hle

/-- The empty sequence is affordable at any
    budget, including zero. -/
theorem affordable_nil
    (f : List QuorumPresentation)
    (seen : List (List QuorumPresentation))
    (budget : Nat) :
    affordableSequence f seen [] budget := by
  unfold affordableSequence
  rw [marginalTotal_nil]
  exact Nat.zero_le budget

/-- The marginal total itself is an affordable
    budget: the exact price fits exactly. -/
theorem affordable_exact_budget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    affordableSequence f seen rivals
      (marginalTotal f seen rivals) :=
  Nat.le_refl _

/-- No smaller budget works: the marginal total
    is the exact minimal affordable budget. -/
theorem not_affordable_below_total
    {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    {budget : Nat}
    (hlt : budget < marginalTotal f seen rivals) :
    ¬ affordableSequence f seen rivals budget :=
  fun h => Nat.not_lt.mpr h hlt

/-- Every prefix of an affordable sequence is
    affordable at the same budget: the gate
    never has to look ahead to stay in budget. -/
theorem affordable_prefix
    {f : List QuorumPresentation}
    {seen a b : List (List QuorumPresentation)}
    {budget : Nat}
    (h : affordableSequence f seen (a ++ b) budget) :
    affordableSequence f seen a budget := by
  unfold affordableSequence at h ⊢
  rw [marginalTotal_append] at h
  omega

/-- Split budgets compose: if each block fits
    its own budget (the second against
    everything before it), the concatenation
    fits the sum. -/
theorem affordable_append_of_split
    {f : List QuorumPresentation}
    {seen a b : List (List QuorumPresentation)}
    {budget₁ budget₂ : Nat}
    (ha : affordableSequence f seen a budget₁)
    (hb : affordableSequence f (seen ++ a) b budget₂) :
    affordableSequence f seen (a ++ b)
      (budget₁ + budget₂) := by
  unfold affordableSequence at ha hb ⊢
  rw [marginalTotal_append]
  omega

/-- Replaying already-seen rivals is affordable
    at budget zero. -/
theorem affordable_replay_zero
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (hsub : ∀ g ∈ rivals, g ∈ seen) :
    affordableSequence f seen rivals 0 := by
  unfold affordableSequence
  rw [marginalTotal_eq_zero_of_subset f seen rivals hsub]
  exact Nat.le_refl 0

/-- From scratch, affordability is
    order-invariant: reordering the rival
    sequence neither creates nor destroys
    budget fit. -/
theorem affordable_nil_perm
    (f : List QuorumPresentation)
    {rivals rivals' : List (List QuorumPresentation)}
    (hperm : List.Perm rivals rivals')
    (budget : Nat) :
    affordableSequence f [] rivals budget
      ↔ affordableSequence f [] rivals' budget := by
  unfold affordableSequence
  rw [marginalTotal_nil_perm f hperm]

/-- A budget covering the sum of single-rival
    counts is sufficient (the true marginal
    total never exceeds it), though the exact
    minimal budget can be strictly smaller. -/
theorem affordable_of_sum_single_le
    {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    {budget : Nat}
    (h : (rivals.map
        (fun g => (equivocatorIds f g).length)).sum
      ≤ budget) :
    affordableSequence f seen rivals budget :=
  Nat.le_trans (marginalTotal_le_sum_single f seen rivals) h

/-- Quorum survival needs only the budget
    margin: if the sequence is affordable and
    the budget fits alongside the seen price,
    the multi-core keeps at least `k` parties. -/
theorem cleanCoreAll_quorum_of_affordable
    {k budget : Nat} {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    (haff : affordableSequence f seen rivals budget)
    (hmargin : k
        + (unionEquivocatorIds f seen).length
        + budget
      ≤ distinctParties f) :
    k ≤ (cleanCoreAllIds f (seen ++ rivals)).length := by
  apply cleanCoreAll_quorum_of_marginalTotal_margin
  unfold affordableSequence at haff
  omega

/-- Concretely: replaying the party-1
    presentation's rival list is affordable at
    budget 0 and keeps a multi-core of at
    least 1. -/
theorem party_budget_sequence_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ affordableSequence [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 0
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, -, hcore⟩ :=
    party_marginal_total_concrete
  exact ⟨p, hp, hverdict,
    affordable_replay_zero _ _ _ (fun _ hg => hg),
    hcore⟩

#print axioms affordable_iff_union_le
#print axioms affordable_mono_budget
#print axioms affordable_nil
#print axioms affordable_exact_budget
#print axioms not_affordable_below_total
#print axioms affordable_prefix
#print axioms affordable_append_of_split
#print axioms affordable_replay_zero
#print axioms affordable_nil_perm
#print axioms affordable_of_sum_single_le
#print axioms cleanCoreAll_quorum_of_affordable
#print axioms party_budget_sequence_concrete
