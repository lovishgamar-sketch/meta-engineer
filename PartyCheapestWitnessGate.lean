import PartyMinBudgetGate

/-! Phase 180: Party cheapest-witness gate —
the minimum budget is attained by an actual
cheapest sublist, not just a threshold.

Phase 179 priced the cheapest budget admitting
`k` rivals (`minBudgetForCount`) and proved the
threshold law, but left the attaining object
implicit: a budget number alone does not name
which rivals to admit. This phase closes that
gap. A sublist is cheapest for `k` when it has
length `k` and no other length-`k` sublist has
a smaller marginal total (`IsCheapestSublist`).

The headline (`exists_isCheapestSublist`) is
that for every `k` within the rival count a
cheapest sublist exists, and its marginal
total is exactly `minBudgetForCount`
(`exists_sublist_marginalTotal_eq_minBudget`):
the minimum budget is attained, with no slack.
Conversely every length-`k` sublist costs at
least the minimum
(`minBudget_le_marginalTotal_of_sublist`), so
a length-`k` sublist is cheapest iff its price
equals the minimum
(`marginalTotal_eq_minBudget_iff_isCheapest`),
and every cheapest sublist has that exact
price (`isCheapestSublist_marginalTotal_eq`).
At the full rival count the only length-`k`
sublist is the whole sequence, so the minimum
budget for all rivals is exactly the whole
marginal total (`minBudgetForCount_full`).
The minimum is zero iff some length-`k`
sublist is already free
(`minBudgetForCount_eq_zero_iff`). On the
budget frontier, optimal admission at the
minimum budget for `k` admits some count whose
own minimum is that same budget — the frontier
has no wasted step
(`minBudgetForCount_optimal_length_at_minBudget`)
— and below the minimum for `k + 1` rivals,
optimal admission admits at most `k`
(`optimalAdmit_length_le_of_budget_lt_minBudget_succ`).
A cheapest witness also carries quorum
survival under the usual budget margin
(`exists_cheapest_quorum_of_margin`).
Concretely (`party_cheapest_witness_concrete`)
the party-1 replay list has a cheapest
2-sublist of price exactly 0 keeping a
multi-core of at least 1.

Honest scope: cheapest is over sublists of the
listed rivals in the given order under the
marginal-total price against the listed seen
set — an exact witness for this admission
problem, not a claim that an efficient rule
finds it; existence is proved from the Phase
179 bounded search, not exhibited as a fast
algorithm. Off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent. Real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-179 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- A cheapest length-`k` sublist of the rivals:
    no other length-`k` sublist has a smaller
    marginal total. -/
def IsCheapestSublist
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (k : Nat)
    (b : List (List QuorumPresentation)) : Prop :=
  List.Sublist b rivals ∧ b.length = k
    ∧ ∀ c : List (List QuorumPresentation),
      List.Sublist c rivals → c.length = k →
      marginalTotal f seen b
        ≤ marginalTotal f seen c

/-- Every length-`k` sublist costs at least the
    minimum budget for `k`: its own marginal
    total is an admitting budget. -/
theorem minBudget_le_marginalTotal_of_sublist
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} {b : List (List QuorumPresentation)}
    (hb : List.Sublist b rivals)
    (hlen : b.length = k) :
    minBudgetForCount f seen rivals k
      ≤ marginalTotal f seen b :=
  minBudgetForCount_le_of_admits f seen rivals
    (le_optimalAdmit_length_of_exists_affordable
      f seen rivals (marginalTotal f seen b) k
      ⟨b, hb, Nat.le_refl _, hlen⟩)

/-- Headline attainment: some length-`k` sublist
    has marginal total exactly the minimum
    budget. The price is not just a threshold;
    a concrete admitted set attains it. -/
theorem exists_sublist_marginalTotal_eq_minBudget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length) :
    ∃ b : List (List QuorumPresentation),
      List.Sublist b rivals ∧ b.length = k
      ∧ marginalTotal f seen b
        = minBudgetForCount f seen rivals k := by
  obtain ⟨b, hb, haff, hlen⟩ :=
    (le_optimalAdmit_length_iff f seen rivals
      (minBudgetForCount f seen rivals k) k).mp
      (minBudgetForCount_admits f seen rivals hk)
  refine ⟨b, hb, hlen, ?_⟩
  have hle := minBudget_le_marginalTotal_of_sublist
    f seen rivals hb hlen
  unfold affordableSequence at haff
  omega

/-- A cheapest length-`k` sublist always exists
    within the rival count. -/
theorem exists_isCheapestSublist
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length) :
    ∃ b : List (List QuorumPresentation),
      IsCheapestSublist f seen rivals k b := by
  obtain ⟨b, hb, hlen, hprice⟩ :=
    exists_sublist_marginalTotal_eq_minBudget
      f seen rivals hk
  refine ⟨b, hb, hlen, fun c hc hclen => ?_⟩
  rw [hprice]
  exact minBudget_le_marginalTotal_of_sublist
    f seen rivals hc hclen

/-- Every cheapest sublist has price exactly the
    minimum budget: cheapest sets all cost the
    same, and that cost is the Phase 179 price. -/
theorem isCheapestSublist_marginalTotal_eq
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length)
    {b : List (List QuorumPresentation)}
    (hb : IsCheapestSublist f seen rivals k b) :
    marginalTotal f seen b
      = minBudgetForCount f seen rivals k := by
  obtain ⟨c, hc, hclen, hprice⟩ :=
    exists_sublist_marginalTotal_eq_minBudget
      f seen rivals hk
  have h1 := hb.2.2 c hc hclen
  have h2 := minBudget_le_marginalTotal_of_sublist
    f seen rivals hb.1 hb.2.1
  omega

/-- A length-`k` sublist is cheapest iff its
    price equals the minimum budget. -/
theorem marginalTotal_eq_minBudget_iff_isCheapest
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length)
    {b : List (List QuorumPresentation)}
    (hb : List.Sublist b rivals)
    (hlen : b.length = k) :
    marginalTotal f seen b
        = minBudgetForCount f seen rivals k
      ↔ IsCheapestSublist f seen rivals k b := by
  constructor
  · intro hprice
    refine ⟨hb, hlen, fun c hc hclen => ?_⟩
    rw [hprice]
    exact minBudget_le_marginalTotal_of_sublist
      f seen rivals hc hclen
  · intro hcheap
    exact isCheapestSublist_marginalTotal_eq
      f seen rivals hk hcheap

/-- Admitting every rival costs exactly the
    whole sequence's marginal total: the only
    full-length sublist is the sequence itself. -/
theorem minBudgetForCount_full
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    minBudgetForCount f seen rivals rivals.length
      = marginalTotal f seen rivals := by
  obtain ⟨b, hb, hlen, hprice⟩ :=
    exists_sublist_marginalTotal_eq_minBudget
      f seen rivals (Nat.le_refl _)
  have hbeq : b = rivals :=
    hb.eq_of_length hlen
  rw [hbeq] at hprice
  exact hprice.symm

/-- The minimum budget is zero iff some
    length-`k` sublist is already free against
    the seen set. -/
theorem minBudgetForCount_eq_zero_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length) :
    minBudgetForCount f seen rivals k = 0
      ↔ ∃ b : List (List QuorumPresentation),
        List.Sublist b rivals ∧ b.length = k
        ∧ marginalTotal f seen b = 0 := by
  constructor
  · intro hzero
    obtain ⟨b, hb, hlen, hprice⟩ :=
      exists_sublist_marginalTotal_eq_minBudget
        f seen rivals hk
    exact ⟨b, hb, hlen, by rw [hprice, hzero]⟩
  · rintro ⟨b, hb, hlen, hprice⟩
    have h := minBudget_le_marginalTotal_of_sublist
      f seen rivals hb hlen
    omega

/-- No wasted frontier step: optimal admission
    at the minimum budget for `k` admits a count
    whose own minimum budget is that same
    budget. -/
theorem minBudgetForCount_optimal_length_at_minBudget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k : Nat} (hk : k ≤ rivals.length) :
    minBudgetForCount f seen rivals
        (optimalAdmit f seen rivals
          (minBudgetForCount f seen rivals k)).length
      = minBudgetForCount f seen rivals k := by
  apply Nat.le_antisymm
  · exact minBudgetForCount_le_of_admits
      f seen rivals (Nat.le_refl _)
  · exact minBudgetForCount_mono_count f seen
      rivals (optimalAdmit_length_le f seen rivals _)
      (minBudgetForCount_admits f seen rivals hk)

/-- Below the minimum budget for `k + 1` rivals,
    optimal admission admits at most `k`: the
    frontier count is exact at every budget. -/
theorem optimalAdmit_length_le_of_budget_lt_minBudget_succ
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {k budget : Nat}
    (hlt : budget
      < minBudgetForCount f seen rivals (k + 1)) :
    (optimalAdmit f seen rivals budget).length
      ≤ k := by
  by_cases h : k + 1
      ≤ (optimalAdmit f seen rivals budget).length
  · have hle := minBudgetForCount_le_of_admits
      f seen rivals h
    omega
  · omega

/-- A cheapest witness carries quorum survival:
    under the budget margin at the minimum
    budget, some cheapest admitted set keeps a
    multi-core of at least `m`. -/
theorem exists_cheapest_quorum_of_margin
    {m k : Nat} {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    (hk : k ≤ rivals.length)
    (hmargin : m
        + (unionEquivocatorIds f seen).length
        + minBudgetForCount f seen rivals k
      ≤ distinctParties f) :
    ∃ b : List (List QuorumPresentation),
      IsCheapestSublist f seen rivals k b
      ∧ m ≤ (cleanCoreAllIds f (seen ++ b)).length := by
  obtain ⟨b, hb, hlen, hprice⟩ :=
    exists_sublist_marginalTotal_eq_minBudget
      f seen rivals hk
  refine ⟨b,
    (marginalTotal_eq_minBudget_iff_isCheapest
      f seen rivals hk hb hlen).mp hprice, ?_⟩
  exact cleanCoreAll_quorum_of_affordable
    (show affordableSequence f seen b
        (minBudgetForCount f seen rivals k)
      from Nat.le_of_eq hprice) hmargin

/-- Concretely: the party-1 replay list has a
    cheapest 2-sublist of price exactly 0, and
    keeps a multi-core of at least 1. -/
theorem party_cheapest_witness_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ (∃ b : List (List QuorumPresentation),
          IsCheapestSublist [p, p] [[p, p], [p, p]]
            [[p, p], [p, p]] 2 b
          ∧ marginalTotal [p, p] [[p, p], [p, p]] b
            = 0)
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hmin, hcore⟩ :=
    party_min_budget_concrete
  refine ⟨p, hp, hverdict, ?_, hcore⟩
  obtain ⟨b, hb⟩ :
      ∃ b : List (List QuorumPresentation),
        IsCheapestSublist [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 2 b :=
    exists_isCheapestSublist
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
      (by simp)
  refine ⟨b, hb, ?_⟩
  rw [isCheapestSublist_marginalTotal_eq
    [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
    (by simp) hb, hmin]

#print axioms minBudget_le_marginalTotal_of_sublist
#print axioms exists_sublist_marginalTotal_eq_minBudget
#print axioms exists_isCheapestSublist
#print axioms isCheapestSublist_marginalTotal_eq
#print axioms marginalTotal_eq_minBudget_iff_isCheapest
#print axioms minBudgetForCount_full
#print axioms minBudgetForCount_eq_zero_iff
#print axioms minBudgetForCount_optimal_length_at_minBudget
#print axioms optimalAdmit_length_le_of_budget_lt_minBudget_succ
#print axioms exists_cheapest_quorum_of_margin
#print axioms party_cheapest_witness_concrete
