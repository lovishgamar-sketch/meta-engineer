import BaselineDominanceGate

/-! Phase 126: Run composition gate — consecutive
runs aggregate honestly, or not at all.

The measurable claim is about many *consecutive
dependent* changes, but Phases 124-125 score one run
and compare two runs. Aggregation is where a long
claim can be quietly rigged: reset the sealed start
between segments so a regression in segment one is
covered by segment two starting from the regressed
value, quote the summed accepted count against one
segment's budget, or drop a segment's violations
from the total.

This phase defines the only aggregation the project
may quote. `composeScore a b` sums accepted,
attempts, violations, spent and budget, and takes
the sealed start from `a` and the sealed final from
`b`. `chained a b` requires `b` to start exactly
where `a` ended on the sealed measure — no reset.
Proved: two passing chained segments compose to a
pass at the summed floor (`verdict_compose`), a
violation in either segment fails the composite at
every floor (`compose_violation_fails`), composition
is associative so segment grouping cannot change
the total (`compose_assoc`), the empty run is a
two-sided identity (`compose_empty_left`,
`compose_empty_right`), and Phase 125 dominance is
preserved when the same segment is composed on
either side (`dominates_compose_left`,
`dominates_compose_right`), so a head-to-head win
survives extending both runs by the same work.

Honest scope, proved not just stated: composition
is one-directional. An unchained composite can pass
while a segment regressed on the sealed measure
(`unchained_hides_regression_concrete`), and even a
chained composite pass does not imply each segment
passed — a mid-run sealed dip can recover by the
end (`compose_pass_not_segment_concrete`). So the
quotable long-run claim needs every segment's own
verdict plus chaining; the composite alone proves
only the totals. This phase also does not show the
segments were really run consecutively on dependent
state — that linkage in practice, sealing, rotation
and the independent oracle remain TCB, the v1
proposer is still synthetic, not a frontier LLM, and
no lower-cost or superiority claim is made.
-/

/-- Aggregate of two consecutive runs: every counted
    column sums, sealed start from the first run,
    sealed final from the second. Nothing is dropped
    and no budget is shared or double-counted. -/
def composeScore (a b : BenchScore) : BenchScore where
  accepted := a.accepted + b.accepted
  attempts := a.attempts + b.attempts
  violations := a.violations + b.violations
  spent := a.spent + b.spent
  budget := a.budget + b.budget
  sealedStart := a.sealedStart
  sealedFinal := b.sealedFinal

/-- The second run starts exactly where the first
    ended on the sealed measure. Without this, a
    reset between segments can hide a regression. -/
def chained (a b : BenchScore) : Prop :=
  a.sealedFinal = b.sealedStart

/-- The empty run at a sealed value: no work, no
    spend, no movement. -/
def emptyScore (s : Nat) : BenchScore :=
  ⟨0, 0, 0, 0, 0, s, s⟩

/-- Two passing chained segments compose to a pass
    at the summed floor, against the summed budget.
    This is the induction step a long consecutive
    claim is built from. -/
theorem verdict_compose {k1 k2 : Nat}
    {a b : BenchScore} (ha : benchVerdict k1 a)
    (hb : benchVerdict k2 b) (hc : chained a b) :
    benchVerdict (k1 + k2) (composeScore a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show k1 + k2 ≤ a.accepted + b.accepted
    have h1 := ha.1
    have h2 := hb.1
    omega
  · show a.violations + b.violations = 0
    simp [ha.2.1, hb.2.1]
  · show a.spent + b.spent ≤ a.budget + b.budget
    have h1 := ha.2.2.1
    have h2 := hb.2.2.1
    omega
  · show a.attempts + b.attempts ≤ a.budget + b.budget
    have h1 := ha.2.2.2.1
    have h2 := hb.2.2.2.1
    omega
  · show a.sealedStart ≤ b.sealedFinal
    have h1 := ha.2.2.2.2
    have h2 := hb.2.2.2.2
    have h3 : a.sealedFinal = b.sealedStart := hc
    omega

/-- A violation in either segment fails the composite
    at every floor: violations sum, they cannot be
    averaged or dropped away. -/
theorem compose_violation_fails {k : Nat}
    {a b : BenchScore}
    (h : 0 < a.violations ∨ 0 < b.violations) :
    ¬ benchVerdict k (composeScore a b) := by
  intro hv
  have h1 : a.violations + b.violations = 0 := hv.2.1
  rcases h with h | h <;> omega

/-- Accepted work in the composite is exactly the
    sum: no segment's work is counted twice and none
    is invented by aggregation. -/
theorem compose_accepted (a b : BenchScore) :
    (composeScore a b).accepted
      = a.accepted + b.accepted := rfl

/-- The composite budget is exactly the sum of the
    segment budgets: summed work may not be quoted
    against a single segment's budget. -/
theorem compose_budget (a b : BenchScore) :
    (composeScore a b).budget
      = a.budget + b.budget := rfl

/-- Grouping segments cannot change the total. -/
theorem compose_assoc (a b c : BenchScore) :
    composeScore (composeScore a b) c
      = composeScore a (composeScore b c) := by
  cases a; cases b; cases c
  simp [composeScore, Nat.add_assoc]

/-- The empty run before a run changes nothing,
    provided it sits at that run's sealed start. -/
theorem compose_empty_left (a : BenchScore) :
    composeScore (emptyScore a.sealedStart) a = a := by
  cases a
  simp [composeScore, emptyScore]

/-- The empty run after a run changes nothing,
    provided it sits at that run's sealed final. -/
theorem compose_empty_right (a : BenchScore) :
    composeScore a (emptyScore a.sealedFinal) = a := by
  cases a
  simp [composeScore, emptyScore]

/-- Dominance survives appending the same segment to
    both runs: extending a head-to-head comparison by
    identical work cannot flip it. -/
theorem dominates_compose_right {a a' b : BenchScore}
    (h : dominates a a') :
    dominates (composeScore a b) (composeScore a' b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, h2, ?_, ?_, ?_, ?_, Nat.le_refl _⟩
  · show a.budget + b.budget = a'.budget + b.budget
    omega
  · show a'.accepted + b.accepted ≤ a.accepted + b.accepted
    omega
  · show a.spent + b.spent ≤ a'.spent + b.spent
    omega
  · show a.attempts + b.attempts ≤ a'.attempts + b.attempts
    omega
  · show a.violations + b.violations
        ≤ a'.violations + b.violations
    omega

/-- Dominance survives prepending the same segment to
    both runs. -/
theorem dominates_compose_left {a b b' : BenchScore}
    (h : dominates b b') :
    dominates (composeScore a b) (composeScore a b') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, h7⟩
  · show a.budget + b.budget = a.budget + b'.budget
    omega
  · show a.accepted + b'.accepted ≤ a.accepted + b.accepted
    omega
  · show a.spent + b.spent ≤ a.spent + b'.spent
    omega
  · show a.attempts + b.attempts ≤ a.attempts + b'.attempts
    omega
  · show a.violations + b.violations
        ≤ a.violations + b'.violations
    omega

/-- Cost per accepted change for a composed pass, in
    the exact cross-multiplied form of Phase 124,
    now over the summed floor and summed budget. -/
theorem compose_cost_per_accepted {k1 k2 : Nat}
    {a b : BenchScore} (ha : benchVerdict k1 a)
    (hb : benchVerdict k2 b) (hc : chained a b) :
    (composeScore a b).spent * (k1 + k2)
      ≤ (composeScore a b).budget
        * (composeScore a b).accepted :=
  verdict_cost_per_accepted (k1 + k2) _
    (verdict_compose ha hb hc)

/-- Why chaining is a hypothesis, not decoration:
    without it, a segment that regressed the sealed
    measure 10 → 5 composed with one reset to start
    at 0 passes the composite sealed
    clause 10 → 10. The reset hides the regression,
    so an unchained composite is unquotable. -/
theorem unchained_hides_regression_concrete :
    ¬ chained ⟨1, 1, 0, 1, 5, 10, 5⟩ ⟨1, 1, 0, 1, 5, 0, 10⟩
    ∧ ¬ benchVerdict 1 ⟨1, 1, 0, 1, 5, 10, 5⟩
    ∧ benchVerdict 2
        (composeScore ⟨1, 1, 0, 1, 5, 10, 5⟩
          ⟨1, 1, 0, 1, 5, 0, 10⟩) := by
  refine ⟨by unfold chained; decide,
    sealed_regression_fails_verdict 1 _ (by decide), ?_⟩
  unfold benchVerdict composeScore
  decide

/-- Why the composite alone is never the claim: even
    chained, a mid-run sealed dip 10 → 5 that recovers
    5 → 10 passes the composite while the first
    segment itself fails. A quotable long run needs
    every segment's own verdict, chained — exactly
    the hypotheses of `verdict_compose`. -/
theorem compose_pass_not_segment_concrete :
    chained ⟨1, 1, 0, 1, 5, 10, 5⟩ ⟨1, 1, 0, 1, 5, 5, 10⟩
    ∧ ¬ benchVerdict 1 ⟨1, 1, 0, 1, 5, 10, 5⟩
    ∧ benchVerdict 2
        (composeScore ⟨1, 1, 0, 1, 5, 10, 5⟩
          ⟨1, 1, 0, 1, 5, 5, 10⟩) := by
  refine ⟨rfl,
    sealed_regression_fails_verdict 1 _ (by decide), ?_⟩
  unfold benchVerdict composeScore
  decide

/-- Concrete, on the real Phase 123 gate: one real
    restock from stock 10 (sealed 10 → 15) chained
    with a second restock segment starting at the
    sealed value 15 composes to a floor-2 pass with
    summed spend 4 against summed budget 10 — the
    two-segment shape of the consecutive-changes
    claim, at toy scale. -/
theorem compose_concrete :
    chained
        (dualAttemptScore inventorySystem
          (fun i => i.stock.toNat)
          (fun i => (i.stock - i.reserved).toNat)
          (fun _ => 2) ⟨10, 0⟩ 5 [.restock 5])
        ⟨1, 1, 0, 2, 5, 15, 20⟩
    ∧ benchVerdict 2
        (composeScore
          (dualAttemptScore inventorySystem
            (fun i => i.stock.toNat)
            (fun i => (i.stock - i.reserved).toNat)
            (fun _ => 2) ⟨10, 0⟩ 5 [.restock 5])
          ⟨1, 1, 0, 2, 5, 15, 20⟩)
    ∧ (composeScore
          (dualAttemptScore inventorySystem
            (fun i => i.stock.toNat)
            (fun i => (i.stock - i.reserved).toNat)
            (fun _ => 2) ⟨10, 0⟩ 5 [.restock 5])
          ⟨1, 1, 0, 2, 5, 15, 20⟩).spent = 4
    ∧ (composeScore
          (dualAttemptScore inventorySystem
            (fun i => i.stock.toNat)
            (fun i => (i.stock - i.reserved).toNat)
            (fun _ => 2) ⟨10, 0⟩ 5 [.restock 5])
          ⟨1, 1, 0, 2, 5, 15, 20⟩).budget = 10 := by
  refine ⟨by unfold chained; decide, ?_, by decide,
    by decide⟩
  unfold benchVerdict composeScore
  decide
