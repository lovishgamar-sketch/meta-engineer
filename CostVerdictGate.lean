import CostOrderGate

/-! Phase 194: Cost verdict gate — the headline
claim as one predicate, so a cost win can never be
quoted detached from safety, liveness, and a
baseline that itself passed.

Phases 190-193 named the strict cost-per-accepted
claim, derived it in aggregate, chained it, and
gave it a weak order with honest ties. But every
one of those phases is bookkeeping over the spent
and accepted columns alone. A run that accepted
work by violating invariants can still be strictly
cheaper per accepted change; so can a run measured
against a baseline that stalled below the liveness
floor, broke invariants itself, or ran under a
different budget. Quoting `costBeats` alone would
let any of those wear the headline "cheaper than
the frontier baseline, zero violations" while the
zero-violations column, the floor, or the
same-budget condition quietly belonged to a
different record — or to none.

This phase fixes the headline as one predicate
over two records. `headlineWin k a b` holds iff
the system `a` passes the Phase 124 verdict at
floor `k`, the baseline `b` passes the same
verdict at the same floor, both ran under the
same budget, and `a` is strictly cheaper per
accepted change than `b`. Each degenerate
quotation then fails the same predicate for a
proved reason: a violating winner
(`headlineWin_winner_violations`,
`unsafe_winner_no_headline`), a baseline that
failed the floor or violated
(`failing_baseline_no_headline`,
`violating_baseline_no_headline`), unequal
budgets (`unequal_budget_no_headline`), a tie or
a reversed cost edge (`headlineWin_not_tie`,
`headlineWin_not_rev`), and reject-all at any
positive floor (`reject_all_no_headline`). The
predicate is not vacuous: concretely both sides
pass floor 2 under budget 10 and the cost edge
is strict, so the headline holds
(`headlineWin_concrete`), and the same scores
with one violation planted in the winner, or the
baseline dropped below the floor, or its budget
changed, each keep the strict cost edge while
losing the headline (`headlineWin_concrete`).
Weakening the floor preserves a headline
(`headlineWin_floor_mono`): passing a harder
liveness bar is never punished by the quotation.

Honest scope: bookkeeping over score records, as
in Phases 190-193. That the two records really
came from the same sealed tasks, that spend is
one honest unit on both sides, that accepted and
violation counts are faithful, that the baseline
is a real frontier agent rather than a strawman,
that the trial list is complete, and the
independent oracle all remain benchmark TCB;
equal budget fields do not prove equal tasks.
The v1 proposer is still synthetic, not a
frontier LLM, no trial of this shape has been
run against one, and no lower-cost or
superiority claim is made. This is the exact
shape the headline would have to take — safety,
liveness, same budget, and strict cost edge in
one predicate, none quotable without the rest. -/

/-- The headline claim as one predicate: system
    and baseline both pass the same verdict at
    the same floor, under the same budget, and
    the system is strictly cheaper per accepted
    change. No clause is quotable without the
    others. -/
def headlineWin (k : Nat) (a b : BenchScore) :
    Prop :=
  benchVerdict k a
  ∧ benchVerdict k b
  ∧ a.budget = b.budget
  ∧ costBeats a b

/-- A headline winner passed the verdict: floor,
    zero violations, within budget, sealed
    measure not regressed. -/
theorem headlineWin_winner_verdict
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) : benchVerdict k a :=
  h.1

/-- A headline baseline passed the same verdict:
    the comparison is against a run that itself
    did the work safely, not a staller or a
    violator dressed up as the frontier. -/
theorem headlineWin_baseline_verdict
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) : benchVerdict k b :=
  h.2.1

/-- A headline was measured under one budget. -/
theorem headlineWin_same_budget
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) :
    a.budget = b.budget :=
  h.2.2.1

/-- A headline carries the strict cost edge. -/
theorem headlineWin_costBeats
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) : costBeats a b :=
  h.2.2.2

/-- The winner of a headline has zero violations:
    "cheaper" and "safe" are the same record. -/
theorem headlineWin_winner_violations
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) : a.violations = 0 :=
  h.1.2.1

/-- The baseline of a headline also has zero
    violations. -/
theorem headlineWin_baseline_violations
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) : b.violations = 0 :=
  h.2.1.2.1

/-- Both sides of a headline cleared the same
    liveness floor. -/
theorem headlineWin_floors
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) :
    k ≤ a.accepted ∧ k ≤ b.accepted :=
  ⟨h.1.1, h.2.1.1⟩

/-- A headline winner accepted something and its
    baseline spent something (Phase 190's
    necessary positivity, inherited). -/
theorem headlineWin_pos
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) :
    0 < a.accepted ∧ 0 < b.spent :=
  ⟨costBeats_accepted_pos h.2.2.2,
   costBeats_baseline_spent_pos h.2.2.2⟩

/-- A headline is never a tie: the weak order
    holds one way only (Phase 193). -/
theorem headlineWin_not_tie
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) :
    costLe a b ∧ ¬ costEquiv a b := by
  have hcost := h.2.2.2
  rw [costBeats_iff_costLe_and_not_rev] at hcost
  exact ⟨hcost.1, fun htie => hcost.2 htie.2⟩

/-- A headline cannot run in reverse: the same
    pair cannot also headline the baseline over
    the system, however the report is written. -/
theorem headlineWin_not_rev
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) :
    ¬ headlineWin k b a :=
  fun hrev =>
    costBeats_asymm h.2.2.2 hrev.2.2.2

/-- An unsafe winner cannot headline, however
    cheap its accepted work was. -/
theorem unsafe_winner_no_headline
    {k : Nat} {a b : BenchScore}
    (hv : a.violations ≠ 0) :
    ¬ headlineWin k a b :=
  fun h => hv h.1.2.1

/-- A baseline below the liveness floor cannot
    be headlined against: beating a staller on
    cost per accepted change is not the claim. -/
theorem failing_baseline_no_headline
    {k : Nat} {a b : BenchScore}
    (hf : b.accepted < k) :
    ¬ headlineWin k a b :=
  fun h => by
    have := h.2.1.1
    omega

/-- A violating baseline cannot be headlined
    against either. -/
theorem violating_baseline_no_headline
    {k : Nat} {a b : BenchScore}
    (hv : b.violations ≠ 0) :
    ¬ headlineWin k a b :=
  fun h => hv h.2.1.2.1

/-- Unequal budgets cannot headline: a cost edge
    bought with a larger allowance is fenced out
    of the same-budget claim. -/
theorem unequal_budget_no_headline
    {k : Nat} {a b : BenchScore}
    (hb : a.budget ≠ b.budget) :
    ¬ headlineWin k a b :=
  fun h => hb h.2.2.1

/-- Reject-all cannot headline at any positive
    floor, zero violations and zero spend
    notwithstanding. -/
theorem reject_all_no_headline
    {k : Nat} {a b : BenchScore}
    (hk : 0 < k) (ha : a.accepted = 0) :
    ¬ headlineWin k a b :=
  fun h => by
    have := h.1.1
    omega

/-- Weakening the liveness floor preserves a
    headline: a pair that cleared a harder bar
    still headlines at any easier one. -/
theorem headlineWin_floor_mono
    {k k' : Nat} {a b : BenchScore}
    (hk : k ≤ k') (h : headlineWin k' a b) :
    headlineWin k a b := by
  obtain ⟨ha, hb, hbud, hcost⟩ := h
  have haf := ha.1
  have hbf := hb.1
  refine ⟨⟨?_, ha.2.1, ha.2.2.1, ha.2.2.2.1,
    ha.2.2.2.2⟩,
    ⟨?_, hb.2.1, hb.2.2.1, hb.2.2.2.1,
    hb.2.2.2.2⟩, hbud, hcost⟩ <;> omega

/-- Concretely, and non-vacuously: winner
    accepted 4, spent 2; baseline accepted 2,
    spent 6; both zero violations, budget 10,
    sealed measure unregressed — the headline
    holds at floor 2. Plant one violation in the
    winner, drop the baseline below the floor,
    or change its budget, and each variant keeps
    the strict cost edge while losing the
    headline: the cost column alone would have
    quoted all three. -/
theorem headlineWin_concrete :
    headlineWin 2 ⟨4, 4, 0, 2, 10, 10, 14⟩
        ⟨2, 2, 0, 6, 10, 10, 12⟩
      ∧ costBeats ⟨4, 4, 1, 2, 10, 10, 14⟩
          ⟨2, 2, 0, 6, 10, 10, 12⟩
      ∧ ¬ headlineWin 2 ⟨4, 4, 1, 2, 10, 10, 14⟩
          ⟨2, 2, 0, 6, 10, 10, 12⟩
      ∧ costBeats ⟨4, 4, 0, 2, 10, 10, 14⟩
          ⟨1, 1, 0, 6, 10, 10, 11⟩
      ∧ ¬ headlineWin 2 ⟨4, 4, 0, 2, 10, 10, 14⟩
          ⟨1, 1, 0, 6, 10, 10, 11⟩
      ∧ costBeats ⟨4, 4, 0, 2, 10, 10, 14⟩
          ⟨2, 2, 0, 6, 9, 10, 12⟩
      ∧ ¬ headlineWin 2 ⟨4, 4, 0, 2, 10, 10, 14⟩
          ⟨2, 2, 0, 6, 9, 10, 12⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [headlineWin, benchVerdict, costBeats]

#print axioms headlineWin_winner_verdict
#print axioms headlineWin_baseline_verdict
#print axioms headlineWin_same_budget
#print axioms headlineWin_costBeats
#print axioms headlineWin_winner_violations
#print axioms headlineWin_baseline_violations
#print axioms headlineWin_floors
#print axioms headlineWin_pos
#print axioms headlineWin_not_tie
#print axioms headlineWin_not_rev
#print axioms unsafe_winner_no_headline
#print axioms failing_baseline_no_headline
#print axioms violating_baseline_no_headline
#print axioms unequal_budget_no_headline
#print axioms reject_all_no_headline
#print axioms headlineWin_floor_mono
#print axioms headlineWin_concrete
