import PartyFrontierExactGate

/-! Phase 182: Party step-price gate — the exact
extra budget the next rival costs, and when an
exact admitted count is attainable at all.

Phase 181 showed the minimum-budget intervals
`[minBudget k, minBudget (k+1))` partition the
budgets that do not admit everyone. This phase
prices each frontier step: `stepPrice k` is
`minBudget (k+1) - minBudget k`, the exact extra
budget moving from `k` to `k + 1` rivals costs,
with no slack (`minBudget_add_stepPrice`). A step
is free iff the frontier is flat there, iff the
minimum budget for `k` already admits `k + 1`
(`stepPrice_eq_zero_iff`,
`stepPrice_eq_zero_iff_admits_succ`). The
headline liveness law
(`stepPrice_pos_iff_exists_exact`) is that an
exact count `k` below the full rival count is
attainable by some budget iff its step price is
positive: a free step means that count is
skipped at every budget, a paid step means the
count occurs. Inside the interval, budgets are
exactly the offsets below the step price
(`optimalAdmit_length_eq_iff_offset`). No single
step exceeds the whole marginal total
(`stepPrice_le_total`), the step prices telescope
to each minimum budget
(`stepPriceSum_eq_minBudget`) and to the full
marginal total (`stepPriceSum_full`), and
cheapest witnesses realise the increment exactly
(`exists_cheapest_stepPrice`). Concretely
(`party_step_price_concrete`) the party-1 replay
list has both step prices 0, their sum 0, no
budget admits exactly 1 rival there, and the
multi-core stays at least 1.

Honest scope: step prices are over sublists of
the listed rivals in the given order under the
marginal-total price against the listed seen
set — exact increments for this admission
problem, not a claim that an efficient rule
finds the cheapest set, and not a claim that
step prices are monotone in `k`. Off-record or
unlisted-family equivocation is not priced here,
ids can be shared or multiplied, and no real
stake is slashed or spent. Real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-181 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- The exact extra budget the `(k+1)`-th rival
    costs over the `k`-th: the frontier step
    price. -/
def stepPrice
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (k : Nat) : Nat :=
  minBudgetForCount f seen rivals (k + 1)
    - minBudgetForCount f seen rivals k

/-- The sum of the first `n` step prices. -/
def stepPriceSum
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    Nat → Nat
  | 0 => 0
  | n + 1 => stepPriceSum f seen rivals n
      + stepPrice f seen rivals n

/-- No slack in a step: the minimum for `k`
    plus its step price is exactly the minimum
    for `k + 1`. -/
theorem minBudget_add_stepPrice
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k + 1 ≤ rivals.length) :
    minBudgetForCount f seen rivals k
        + stepPrice f seen rivals k
      = minBudgetForCount f seen rivals (k + 1) := by
  have hmono := minBudgetForCount_mono_count
    f seen rivals hk (Nat.le_succ k)
  unfold stepPrice
  omega

/-- A step is free iff the frontier is flat
    there. -/
theorem stepPrice_eq_zero_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k + 1 ≤ rivals.length) :
    stepPrice f seen rivals k = 0
      ↔ minBudgetForCount f seen rivals (k + 1)
          = minBudgetForCount f seen rivals k := by
  have hmono := minBudgetForCount_mono_count
    f seen rivals hk (Nat.le_succ k)
  unfold stepPrice
  omega

/-- A step is free iff the minimum budget for
    `k` already admits `k + 1` rivals. -/
theorem stepPrice_eq_zero_iff_admits_succ
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k + 1 ≤ rivals.length) :
    stepPrice f seen rivals k = 0
      ↔ k + 1 ≤ (optimalAdmit f seen rivals
          (minBudgetForCount f seen rivals k)).length :=
  (stepPrice_eq_zero_iff f seen rivals hk).trans
    (minBudget_succ_eq_iff_admits_succ
      f seen rivals hk)

/-- Headline liveness law: below the full rival
    count, an exact admitted count `k` is
    attainable by some budget iff its step price
    is positive. A free step skips the count at
    every budget. -/
theorem stepPrice_pos_iff_exists_exact
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k < rivals.length) :
    0 < stepPrice f seen rivals k
      ↔ ∃ budget : Nat,
          (optimalAdmit f seen rivals budget).length
            = k := by
  constructor
  · intro hpos
    refine ⟨minBudgetForCount f seen rivals k, ?_⟩
    apply optimalAdmit_length_eq_of_interval
      f seen rivals (Nat.le_of_lt hk)
      (Nat.le_refl _)
    unfold stepPrice at hpos
    omega
  · rintro ⟨budget, hlen⟩
    have hinterval :=
      (optimalAdmit_length_eq_iff_interval
        f seen rivals hk).mp hlen
    unfold stepPrice
    omega

/-- Inside the `k` interval, budgets are exactly
    the minimum for `k` plus an offset below the
    step price. -/
theorem optimalAdmit_length_eq_iff_offset
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k budget : Nat} (hk : k < rivals.length) :
    (optimalAdmit f seen rivals budget).length = k
      ↔ ∃ d : Nat, d < stepPrice f seen rivals k
          ∧ budget
            = minBudgetForCount f seen rivals k + d := by
  constructor
  · intro hlen
    have hinterval :=
      (optimalAdmit_length_eq_iff_interval
        f seen rivals hk).mp hlen
    refine ⟨budget
      - minBudgetForCount f seen rivals k, ?_, by
        omega⟩
    unfold stepPrice
    omega
  · rintro ⟨d, hd, rfl⟩
    apply optimalAdmit_length_eq_of_interval
      f seen rivals (Nat.le_of_lt hk)
    · exact Nat.le_add_right _ _
    · have hadd := minBudget_add_stepPrice
        f seen rivals hk
      omega

/-- No single step costs more than the whole
    sequence's marginal total. -/
theorem stepPrice_le_total
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k + 1 ≤ rivals.length) :
    stepPrice f seen rivals k
      ≤ marginalTotal f seen rivals := by
  have hle := minBudgetForCount_le_total
    f seen rivals hk
  unfold stepPrice
  omega

/-- Step prices telescope: the first `n` steps
    sum to exactly the minimum budget for `n`. -/
theorem stepPriceSum_eq_minBudget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (n : Nat) (hn : n ≤ rivals.length) :
    stepPriceSum f seen rivals n
      = minBudgetForCount f seen rivals n := by
  induction n with
  | zero =>
      simp [stepPriceSum, minBudgetForCount_zero]
  | succ n ih =>
      have hn' : n ≤ rivals.length :=
        Nat.le_of_succ_le hn
      have ih' := ih hn'
      show stepPriceSum f seen rivals n
          + stepPrice f seen rivals n
        = minBudgetForCount f seen rivals (n + 1)
      rw [ih']
      exact minBudget_add_stepPrice f seen rivals hn

/-- All step prices together sum to exactly the
    whole sequence's marginal total: the frontier
    is priced with no gap and no double count. -/
theorem stepPriceSum_full
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    stepPriceSum f seen rivals rivals.length
      = marginalTotal f seen rivals := by
  rw [stepPriceSum_eq_minBudget f seen rivals _
    (Nat.le_refl _)]
  exact minBudgetForCount_full f seen rivals

/-- Cheapest witnesses realise the step exactly:
    some cheapest `k`-set and cheapest
    `(k+1)`-set differ in price by precisely the
    step price. -/
theorem exists_cheapest_stepPrice
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k + 1 ≤ rivals.length) :
    ∃ b c : List (List QuorumPresentation),
      IsCheapestSublist f seen rivals k b
      ∧ IsCheapestSublist f seen rivals (k + 1) c
      ∧ marginalTotal f seen b
          + stepPrice f seen rivals k
        = marginalTotal f seen c := by
  obtain ⟨b, hb⟩ := exists_isCheapestSublist
    f seen rivals (Nat.le_of_succ_le hk)
  obtain ⟨c, hc⟩ := exists_isCheapestSublist
    f seen rivals hk
  refine ⟨b, c, hb, hc, ?_⟩
  rw [isCheapestSublist_marginalTotal_eq
      f seen rivals (Nat.le_of_succ_le hk) hb,
    isCheapestSublist_marginalTotal_eq
      f seen rivals hk hc]
  exact minBudget_add_stepPrice f seen rivals hk

/-- Concretely: the party-1 replay list has both
    step prices 0 and their sum 0, so no budget
    admits exactly 1 rival there, and the
    multi-core stays at least 1. -/
theorem party_step_price_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ stepPrice [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 0 = 0
      ∧ stepPrice [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 1 = 0
      ∧ stepPriceSum [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 2 = 0
      ∧ ¬ (∃ budget : Nat,
          (optimalAdmit [p, p] [[p, p], [p, p]]
            [[p, p], [p, p]] budget).length = 1)
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, _, hmin, _, hcore⟩ :=
    party_frontier_exact_concrete
  have hmin1 : minBudgetForCount [p, p]
      [[p, p], [p, p]] [[p, p], [p, p]] 1 = 0 := by
    apply Nat.le_zero.mp
    have hmono := minBudgetForCount_mono_count
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
      (k := 1) (k' := 2) (by simp) (by omega)
    omega
  have hstep0 : stepPrice [p, p] [[p, p], [p, p]]
      [[p, p], [p, p]] 0 = 0 := by
    unfold stepPrice
    rw [hmin1, minBudgetForCount_zero]
  have hstep1 : stepPrice [p, p] [[p, p], [p, p]]
      [[p, p], [p, p]] 1 = 0 := by
    unfold stepPrice
    rw [hmin, hmin1]
  refine ⟨p, hp, hverdict, hstep0, hstep1, ?_, ?_,
    hcore⟩
  · simp [stepPriceSum, hstep0, hstep1]
  · intro hexact
    have hpos := (stepPrice_pos_iff_exists_exact
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
      (k := 1) (by simp)).mpr hexact
    omega

#print axioms minBudget_add_stepPrice
#print axioms stepPrice_eq_zero_iff
#print axioms stepPrice_eq_zero_iff_admits_succ
#print axioms stepPrice_pos_iff_exists_exact
#print axioms optimalAdmit_length_eq_iff_offset
#print axioms stepPrice_le_total
#print axioms stepPriceSum_eq_minBudget
#print axioms stepPriceSum_full
#print axioms exists_cheapest_stepPrice
#print axioms party_step_price_concrete
