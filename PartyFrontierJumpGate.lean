import PartyAttainableCountGate

/-! Phase 184: Party frontier-jump gate — exactly
how much one extra budget unit can move the admitted
count, and what a large jump forces.

Phase 183 counted which admitted counts some budget
can realise. This phase looks at single budget steps:
`jumpAt budget` is the increase in admitted count
when the budget rises from `budget` to `budget + 1`.
A count `k` is crossed by that step iff the minimum
budget for `k + 1` is exactly `budget + 1`
(`crossed_iff_minBudget_eq_succ`), so the jump is
positive iff some count's minimum lands exactly on
the new budget (`jumpAt_pos_iff`), and zero iff none
does (`jumpAt_eq_zero_iff`). The headline law
(`two_le_jumpAt_iff`) is that a jump of at least two
happens iff two consecutive counts share that exact
minimum budget; hence a big jump forces a free step
and a count skipped at every budget
(`exists_skipped_of_two_le_jumpAt`) — the frontier
cannot leap over a count that some budget realises.
Jumps telescope: the first `B` jumps sum to the
count gained by budget `B` (`jumpSum_add_length_zero`),
and once the budget reaches the marginal total the
whole rival list is admitted and every later jump is
zero (`jumpSum_eq_full_sub`, `jumpAt_eq_zero_of_total_le`).
Concretely (`party_frontier_jump_concrete`) the
party-1 replay list already admits both rivals at
budget 0, so its first jump and its first three
jumps total 0, and the multi-core stays at least 1.

Honest scope: jumps are over budgets for the listed
rivals in the given order under the marginal-total
price against the listed seen set — exact step
behaviour of this admission problem, not a claim
that an efficient rule finds the cheapest set, and
not a claim that jumps are bounded by one in general
(a jump of two or more is exactly the skipped-count
case). Off-record or unlisted-family equivocation
is not priced here, ids can be shared or multiplied,
and no real stake is slashed or spent. Real
lodgement, uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-183 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority claim
is made.
-/

/-- The increase in admitted count when the budget
    rises by one unit, from `budget` to
    `budget + 1`. -/
def jumpAt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) : Nat :=
  (optimalAdmit f seen rivals (budget + 1)).length
    - (optimalAdmit f seen rivals budget).length

/-- The total admitted-count gain over the first
    `B` single-unit budget steps. -/
def jumpSum
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    Nat → Nat
  | 0 => 0
  | B + 1 => jumpSum f seen rivals B
      + jumpAt f seen rivals B

/-- One more budget unit never admits fewer rivals. -/
theorem length_le_length_succ_budget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    (optimalAdmit f seen rivals budget).length
      ≤ (optimalAdmit f seen rivals
          (budget + 1)).length :=
  optimalAdmit_length_mono_budget f seen rivals
    (Nat.le_succ budget)

/-- No slack in a jump: the old count plus the jump
    is exactly the new count. -/
theorem length_add_jumpAt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    (optimalAdmit f seen rivals budget).length
        + jumpAt f seen rivals budget
      = (optimalAdmit f seen rivals
          (budget + 1)).length := by
  unfold jumpAt
  have h := length_le_length_succ_budget
    f seen rivals budget
  omega

/-- A count `k` is crossed by the step from
    `budget` to `budget + 1` iff the minimum budget
    for `k + 1` rivals is exactly `budget + 1`. -/
theorem crossed_iff_minBudget_eq_succ
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k budget : Nat} (hk : k < rivals.length) :
    ((optimalAdmit f seen rivals budget).length ≤ k
      ∧ k < (optimalAdmit f seen rivals
          (budget + 1)).length)
      ↔ minBudgetForCount f seen rivals (k + 1)
          = budget + 1 := by
  have hnew := (le_optimalAdmit_length_iff_minBudget_le
    f seen rivals (k := k + 1) hk (budget + 1))
  have hold := (le_optimalAdmit_length_iff_minBudget_le
    f seen rivals (k := k + 1) hk budget)
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : minBudgetForCount f seen rivals (k + 1)
        ≤ budget + 1 := hnew.mp (by omega)
    have h2 : ¬ minBudgetForCount f seen rivals
        (k + 1) ≤ budget := by
      intro hle
      have := hold.mpr hle
      omega
    omega
  · intro hmin
    have h1 : k + 1 ≤ (optimalAdmit f seen rivals
        (budget + 1)).length := hnew.mpr (by omega)
    have h2 : ¬ k + 1 ≤ (optimalAdmit f seen rivals
        budget).length := by
      intro hle
      have := hold.mp hle
      omega
    omega

/-- The jump at `budget` is positive iff some
    count's minimum budget is exactly
    `budget + 1`. -/
theorem jumpAt_pos_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    0 < jumpAt f seen rivals budget
      ↔ ∃ k : Nat, k < rivals.length
          ∧ minBudgetForCount f seen rivals (k + 1)
              = budget + 1 := by
  constructor
  · intro hjump
    have hlt : (optimalAdmit f seen rivals
        budget).length
        < (optimalAdmit f seen rivals
            (budget + 1)).length := by
      have h := length_add_jumpAt f seen rivals budget
      omega
    have hk : (optimalAdmit f seen rivals
        budget).length < rivals.length :=
      Nat.lt_of_lt_of_le hlt
        (optimalAdmit_length_le f seen rivals _)
    exact ⟨_, hk,
      (crossed_iff_minBudget_eq_succ
        f seen rivals hk).mp ⟨Nat.le_refl _, hlt⟩⟩
  · rintro ⟨k, hk, hmin⟩
    have hcross := (crossed_iff_minBudget_eq_succ
      f seen rivals hk).mpr hmin
    have h := length_add_jumpAt f seen rivals budget
    omega

/-- The jump at `budget` is zero iff no count's
    minimum budget is exactly `budget + 1`:
    a budget unit that buys no new minimum admits
    nobody new. -/
theorem jumpAt_eq_zero_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    jumpAt f seen rivals budget = 0
      ↔ ∀ k : Nat, k < rivals.length
          → minBudgetForCount f seen rivals (k + 1)
              ≠ budget + 1 := by
  constructor
  · intro hjump k hk hmin
    have hpos := (jumpAt_pos_iff
      f seen rivals budget).mpr ⟨k, hk, hmin⟩
    omega
  · intro hnone
    by_cases hjump : jumpAt f seen rivals budget = 0
    · exact hjump
    · obtain ⟨k, hk, hmin⟩ := (jumpAt_pos_iff
        f seen rivals budget).mp (by omega)
      exact absurd hmin (hnone k hk)

/-- Headline: a jump of at least two happens iff
    two consecutive counts share the exact minimum
    budget `budget + 1`. -/
theorem two_le_jumpAt_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    2 ≤ jumpAt f seen rivals budget
      ↔ ∃ k : Nat, k + 2 ≤ rivals.length
          ∧ minBudgetForCount f seen rivals (k + 1)
              = budget + 1
          ∧ minBudgetForCount f seen rivals (k + 2)
              = budget + 1 := by
  constructor
  · intro hjump
    have h := length_add_jumpAt f seen rivals budget
    have hle := optimalAdmit_length_le
      f seen rivals (budget + 1)
    have hk : (optimalAdmit f seen rivals
        budget).length < rivals.length := by omega
    have hk1 : (optimalAdmit f seen rivals
        budget).length + 1 < rivals.length := by omega
    refine ⟨_, by omega,
      (crossed_iff_minBudget_eq_succ
        f seen rivals hk).mp ⟨Nat.le_refl _, by omega⟩,
      ?_⟩
    have hcross := (crossed_iff_minBudget_eq_succ
      f seen rivals (budget := budget) hk1).mp
      ⟨by omega, by omega⟩
    simpa [Nat.add_assoc] using hcross
  · rintro ⟨k, hk, hmin1, hmin2⟩
    have hcross1 := (crossed_iff_minBudget_eq_succ
      f seen rivals (by omega)).mpr hmin1
    have hcross2 := (crossed_iff_minBudget_eq_succ
      f seen rivals (k := k + 1) (by omega)).mpr (by
        simpa [Nat.add_assoc] using hmin2)
    have h := length_add_jumpAt f seen rivals budget
    omega

/-- A jump of at least two forces a skipped count:
    some count below the full rival count is
    realised by no budget, and its step is free.
    The frontier never leaps over a realisable
    count. -/
theorem exists_skipped_of_two_le_jumpAt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hjump : 2 ≤ jumpAt f seen rivals budget) :
    ∃ k : Nat, k < rivals.length
      ∧ stepPrice f seen rivals k = 0
      ∧ ¬ ∃ b : Nat,
          (optimalAdmit f seen rivals b).length
            = k := by
  obtain ⟨k, hk, hmin1, hmin2⟩ :=
    (two_le_jumpAt_iff f seen rivals budget).mp hjump
  refine ⟨k + 1, by omega, ?_, ?_⟩
  · unfold stepPrice
    have h1 : minBudgetForCount f seen rivals
        (k + 1 + 1) = budget + 1 := by
      simpa [Nat.add_assoc] using hmin2
    omega
  · apply (not_exists_budget_length_eq_iff
      f seen rivals (by omega)).mpr
    unfold stepPrice
    have h1 : minBudgetForCount f seen rivals
        (k + 1 + 1) = budget + 1 := by
      simpa [Nat.add_assoc] using hmin2
    omega

/-- No jump exceeds the rivals not yet admitted. -/
theorem jumpAt_le_length_sub
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    jumpAt f seen rivals budget
      ≤ rivals.length
        - (optimalAdmit f seen rivals budget).length := by
  have h := length_add_jumpAt f seen rivals budget
  have hle := optimalAdmit_length_le
    f seen rivals (budget + 1)
  omega

/-- Jumps telescope: the count admitted at budget 0
    plus the first `B` jumps is exactly the count
    admitted at budget `B`. -/
theorem jumpSum_add_length_zero
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (B : Nat) :
    (optimalAdmit f seen rivals 0).length
        + jumpSum f seen rivals B
      = (optimalAdmit f seen rivals B).length := by
  induction B with
  | zero => simp [jumpSum]
  | succ B ih =>
      show (optimalAdmit f seen rivals 0).length
          + (jumpSum f seen rivals B
            + jumpAt f seen rivals B)
        = (optimalAdmit f seen rivals (B + 1)).length
      have h := length_add_jumpAt f seen rivals B
      omega

/-- Once the budget reaches the marginal total,
    everyone is admitted and the total jump is
    exactly the rivals not already admitted at
    budget 0. -/
theorem jumpSum_eq_full_sub
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {B : Nat} (hB : marginalTotal f seen rivals ≤ B) :
    jumpSum f seen rivals B
      = rivals.length
        - (optimalAdmit f seen rivals 0).length := by
  have hfull : (optimalAdmit f seen rivals B).length
      = rivals.length := by
    apply Nat.le_antisymm
      (optimalAdmit_length_le f seen rivals B)
    have h := optimalAdmit_length_mono_budget
      f seen rivals hB
    rw [optimalAdmit_at_total_budget] at h
    exact h
  have h := jumpSum_add_length_zero f seen rivals B
  omega

/-- At or above the marginal total every jump is
    zero: extra budget admits nobody, because
    everybody is already in. -/
theorem jumpAt_eq_zero_of_total_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hB : marginalTotal f seen rivals ≤ budget) :
    jumpAt f seen rivals budget = 0 := by
  have hfull : ∀ b : Nat,
      marginalTotal f seen rivals ≤ b
        → (optimalAdmit f seen rivals b).length
            = rivals.length := by
    intro b hb
    apply Nat.le_antisymm
      (optimalAdmit_length_le f seen rivals b)
    have h := optimalAdmit_length_mono_budget
      f seen rivals hb
    rw [optimalAdmit_at_total_budget] at h
    exact h
  unfold jumpAt
  rw [hfull (budget + 1) (by omega), hfull budget hB]
  exact Nat.sub_self _

/-- Concretely: the party-1 replay list already
    admits both rivals at budget 0, so its first
    jump is 0, its first three jumps total 0, and
    the multi-core stays at least 1. -/
theorem party_frontier_jump_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ (optimalAdmit [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 0).length = 2
      ∧ jumpAt [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 0 = 0
      ∧ jumpSum [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 3 = 0
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hlen0, _, _, hcore⟩ :=
    party_frontier_exact_concrete
  have hlen : ∀ b : Nat,
      (optimalAdmit [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] b).length = 2 := by
    intro b
    apply Nat.le_antisymm
    · have h := optimalAdmit_length_le
        [p, p] [[p, p], [p, p]] [[p, p], [p, p]] b
      simpa using h
    · have h := optimalAdmit_length_mono_budget
        [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
        (Nat.zero_le b)
      omega
  refine ⟨p, hp, hverdict, hlen0, ?_, ?_, hcore⟩
  · unfold jumpAt
    rw [hlen 1, hlen 0]
  · have h := jumpSum_add_length_zero
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 3
    rw [hlen 0, hlen 3] at h
    omega

#print axioms length_le_length_succ_budget
#print axioms length_add_jumpAt
#print axioms crossed_iff_minBudget_eq_succ
#print axioms jumpAt_pos_iff
#print axioms jumpAt_eq_zero_iff
#print axioms two_le_jumpAt_iff
#print axioms exists_skipped_of_two_le_jumpAt
#print axioms jumpAt_le_length_sub
#print axioms jumpSum_add_length_zero
#print axioms jumpSum_eq_full_sub
#print axioms jumpAt_eq_zero_of_total_le
#print axioms party_frontier_jump_concrete
