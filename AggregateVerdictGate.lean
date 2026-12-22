import MarginListOrderGate

/-! Phase 208: Aggregate verdict gate — pooling for
a margin quote must not hide a dirty run.

Phases 201-207 pooled records by accepted and spent
only: `poolScore` takes every other field from the
first record, because only those two columns move
the margin. That is safe for quoting a margin and
unsafe for anything else. If a pooled record were
ever fed to `benchVerdict` (Phase 124), the second
run's violations, attempts, budget and sealed
regression would simply vanish — a clean first run
could launder a dirty second one
(`poolScore_hides_violation_concrete`).

Phase 208 defines `aggregateScore`, the pooling
that is safe to judge: accepted, attempts,
violations, spent and budget all add, and the
sealed window is the conservative intersection
(latest start, earliest final). The margin quote
is unchanged — aggregate and pool have identical
accepted/spent columns, so exact margin and the
checker agree on both sides
(`exactMargin_aggregateScore_left`,
`exactMargin_aggregateScore_right`,
`marginFactorCheck_aggregateScore_left`) — but a
passing aggregate verdict now implies both runs
had zero violations and neither regressed on the
sealed measure (`benchVerdict_aggregate_imp`), and
a violation or sealed regression on either side
makes every aggregate verdict fail
(`aggregate_violation_fails`,
`aggregate_sealed_regression_fails`). Aggregation
order is irrelevant (`aggregateScore_comm`), and
two passing runs aggregate to a passing verdict at
the summed floor whenever their sealed windows are
compatible, in particular when they share one
sealed window (`benchVerdict_aggregate_of_both`,
`benchVerdict_aggregate_of_both_same_window`):
the gate is live, not reject-everything.

Honest limits, proved not just stated: an aggregate
pass does NOT imply each run stayed in budget or
reached its own floor — one run's slack compensates
the other's overspend in the summed columns
(`aggregate_compensation_concrete`). Aggregate
verdicts therefore certify the pair's totals plus
per-run cleanliness (violations, sealed), never
per-run budget or floor; those still need per-run
verdicts. Bookkeeping over score records, as in
Phases 124 and 190-207: same sealed tasks, one
honest spend unit, faithful counts, a real frontier
baseline, a complete trial list, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim
is made. -/

/-- Pool two records for judging, not just quoting:
    every additive column adds, and the sealed
    window is the conservative intersection —
    latest start, earliest final — so neither
    run's sealed regression can hide. -/
def aggregateScore (a b : BenchScore) : BenchScore where
  accepted := a.accepted + b.accepted
  attempts := a.attempts + b.attempts
  violations := a.violations + b.violations
  spent := a.spent + b.spent
  budget := a.budget + b.budget
  sealedStart := max a.sealedStart b.sealedStart
  sealedFinal := min a.sealedFinal b.sealedFinal

/-- The aggregate columns are what they claim. -/
theorem aggregateScore_columns (a b : BenchScore) :
    (aggregateScore a b).accepted
        = a.accepted + b.accepted
      ∧ (aggregateScore a b).attempts
        = a.attempts + b.attempts
      ∧ (aggregateScore a b).violations
        = a.violations + b.violations
      ∧ (aggregateScore a b).spent
        = a.spent + b.spent
      ∧ (aggregateScore a b).budget
        = a.budget + b.budget
      ∧ (aggregateScore a b).sealedStart
        = max a.sealedStart b.sealedStart
      ∧ (aggregateScore a b).sealedFinal
        = min a.sealedFinal b.sealedFinal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Aggregation order is irrelevant, field for
    field — not just in the margin columns. -/
theorem aggregateScore_comm (a b : BenchScore) :
    aggregateScore a b = aggregateScore b a := by
  cases a; cases b
  simp [aggregateScore, Nat.add_comm, Nat.max_comm,
    Nat.min_comm]

/-- Aggregating instead of pooling changes no margin
    quote: the accepted/spent columns are identical,
    so every Phase 201-207 margin theorem transfers
    to the judgeable record. -/
theorem exactMargin_aggregateScore_left
    (a b c : BenchScore) :
    exactMargin (aggregateScore a b) c
      = exactMargin (poolScore a b) c :=
  exactMargin_eq_of_columns_eq_left rfl rfl

/-- The same on the baseline side. -/
theorem exactMargin_aggregateScore_right
    (a b c : BenchScore) :
    exactMargin a (aggregateScore b c)
      = exactMargin a (poolScore b c) :=
  exactMargin_eq_of_columns_eq_right rfl rfl

/-- The runnable checker also agrees on aggregate
    and pool: switching to the honest record costs
    no passing margin. -/
theorem marginFactorCheck_aggregateScore_left
    (m : Nat) (a b c : BenchScore) :
    marginFactorCheck m (aggregateScore a b) c
      = marginFactorCheck m (poolScore a b) c :=
  marginFactorCheck_eq_of_columns_eq_left rfl rfl

/-- A passing aggregate verdict unpacks to per-run
    cleanliness — both violation counts zero, neither
    sealed measure regressed — plus the summed
    floor, spend and attempts bounds. Nothing dirty
    survives aggregation. -/
theorem benchVerdict_aggregate_imp
    {k : Nat} {a b : BenchScore}
    (hv : benchVerdict k (aggregateScore a b)) :
    a.violations = 0 ∧ b.violations = 0
      ∧ a.sealedStart ≤ a.sealedFinal
      ∧ b.sealedStart ≤ b.sealedFinal
      ∧ k ≤ a.accepted + b.accepted
      ∧ a.spent + b.spent ≤ a.budget + b.budget
      ∧ a.attempts + b.attempts
          ≤ a.budget + b.budget := by
  obtain ⟨hfloor, hviol, hspent, hattempts,
    hsealed⟩ := hv
  simp only [aggregateScore] at *
  omega

/-- A violation on either side fails every aggregate
    verdict, however clean the other run is: the
    Phase 124 clause, now aggregation-proof. -/
theorem aggregate_violation_fails
    (k : Nat) {a b : BenchScore}
    (h : 0 < a.violations ∨ 0 < b.violations) :
    ¬ benchVerdict k (aggregateScore a b) := by
  intro hv
  have h1 := (benchVerdict_aggregate_imp hv).1
  have h2 := (benchVerdict_aggregate_imp hv).2.1
  omega

/-- A sealed regression on either side fails every
    aggregate verdict: proxy gaming cannot be
    averaged away by a clean partner run. -/
theorem aggregate_sealed_regression_fails
    (k : Nat) {a b : BenchScore}
    (h : a.sealedFinal < a.sealedStart
      ∨ b.sealedFinal < b.sealedStart) :
    ¬ benchVerdict k (aggregateScore a b) := by
  intro hv
  have h1 := (benchVerdict_aggregate_imp hv).2.2.1
  have h2 := (benchVerdict_aggregate_imp hv).2.2.2.1
  omega

/-- Liveness: two passing runs aggregate to a passing
    verdict at the summed floor, provided their
    sealed windows are compatible (latest start no
    later than earliest final). The conservative
    sealed intersection is the only extra condition,
    and it is stated, not hidden. -/
theorem benchVerdict_aggregate_of_both
    {k₁ k₂ : Nat} {a b : BenchScore}
    (ha : benchVerdict k₁ a)
    (hb : benchVerdict k₂ b)
    (hwindow : max a.sealedStart b.sealedStart
      ≤ min a.sealedFinal b.sealedFinal) :
    benchVerdict (k₁ + k₂) (aggregateScore a b) := by
  obtain ⟨hf₁, hv₁, hs₁, ht₁, _⟩ := ha
  obtain ⟨hf₂, hv₂, hs₂, ht₂, _⟩ := hb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [aggregateScore] <;> omega

/-- Runs sharing one sealed window — the normal
    benchmark shape, same sealed tasks start to
    finish — always aggregate: compatibility is
    automatic when both windows coincide and
    neither regressed. -/
theorem benchVerdict_aggregate_of_both_same_window
    {k₁ k₂ : Nat} {a b : BenchScore}
    (ha : benchVerdict k₁ a)
    (hb : benchVerdict k₂ b)
    (hstart : a.sealedStart = b.sealedStart)
    (hfinal : a.sealedFinal = b.sealedFinal) :
    benchVerdict (k₁ + k₂) (aggregateScore a b) := by
  apply benchVerdict_aggregate_of_both ha hb
  rw [← hstart, ← hfinal]
  simp [ha.2.2.2.2]

/-- The hole this phase closes, concretely: pooling
    a clean run with a 5-violation run passes the
    verdict (the violations vanish into the first
    record's fields), while aggregating the same
    pair fails it — at the same exact margin, so
    the honest record costs no quote. -/
theorem poolScore_hides_violation_concrete :
    benchVerdict 8
        (poolScore ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨8, 8, 5, 8, 100, 10, 18⟩)
      ∧ ¬ benchVerdict 8
          (aggregateScore ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨8, 8, 5, 8, 100, 10, 18⟩)
      ∧ exactMargin
          (aggregateScore ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨8, 8, 5, 8, 100, 10, 18⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩
        = exactMargin
          (poolScore ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨8, 8, 5, 8, 100, 10, 18⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ := by
  refine ⟨by unfold benchVerdict poolScore; decide,
    by unfold benchVerdict aggregateScore; decide, rfl⟩

/-- The honest limit, concretely: an aggregate pass
    certifies totals, not each run. A run that spent
    150 of a 100 budget aggregates with a frugal
    partner to a passing verdict at floor 16 while
    failing its own verdict, and a zero-accepted run
    rides a strong partner past the summed floor.
    Per-run budget and floor still need per-run
    verdicts; only violations and sealed regression
    are per-run guaranteed by aggregation. -/
theorem aggregate_compensation_concrete :
    benchVerdict 16
        (aggregateScore ⟨8, 8, 0, 150, 100, 10, 18⟩
          ⟨8, 8, 0, 8, 100, 10, 18⟩)
      ∧ ¬ benchVerdict 8 ⟨8, 8, 0, 150, 100, 10, 18⟩
      ∧ benchVerdict 8
          (aggregateScore ⟨0, 0, 0, 0, 100, 10, 18⟩
            ⟨8, 8, 0, 8, 100, 10, 18⟩)
      ∧ ¬ benchVerdict 8 ⟨0, 0, 0, 0, 100, 10, 18⟩ := by
  refine ⟨by unfold benchVerdict aggregateScore; decide,
    by unfold benchVerdict; decide,
    by unfold benchVerdict aggregateScore; decide,
    by unfold benchVerdict; decide⟩

#print axioms aggregateScore_columns
#print axioms aggregateScore_comm
#print axioms exactMargin_aggregateScore_left
#print axioms exactMargin_aggregateScore_right
#print axioms marginFactorCheck_aggregateScore_left
#print axioms benchVerdict_aggregate_imp
#print axioms aggregate_violation_fails
#print axioms aggregate_sealed_regression_fails
#print axioms benchVerdict_aggregate_of_both
#print axioms benchVerdict_aggregate_of_both_same_window
#print axioms poolScore_hides_violation_concrete
#print axioms aggregate_compensation_concrete
