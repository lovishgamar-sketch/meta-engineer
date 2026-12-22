import MarginSubsetGate

/-! Phase 204: Margin reweight gate — counting the
cheap run many times over still cannot beat the best
component.

Phase 202 trapped a pooled margin between its
components and Phase 203 trapped subsetting, but a
reporter could still reweight: pool the cheap run
`k` times over against the expensive run once,
hoping the repetition drowns the expensive part and
quotes the cheap run's margin for the whole report.
Phase 204 proves reweighting only interpolates.
`weightedPool k a b` pools `scaleScore k a` with
`b`. Weight one is the plain pool
(`exactMargin_weighted_one`) and weight zero is
exactly the other run (`exactMargin_weighted_zero`):
the endpoints are honest records, not new ones. For
any positive weight, if both runs pass the checker
at `m` the reweighted pool passes
(`marginFactorCheck_weighted_of_both`), and if the
reweighted pool passes then one of the runs already
passed it (`marginFactorCheck_weighted_imp`) — no
weight manufactures a pass neither run had. At
exact-margin level the reweighted margin lies
between the two component margins for every
positive weight (`exactMargin_weighted_between`),
so it can approach the cheap run's margin but never
reach past the best component, however large `k`
grows. The same trap holds reweighting the baseline
(`marginFactorCheck_weighted_baseline_of_both`,
`marginFactorCheck_weighted_baseline_imp`): a
reweighted baseline is no softer a target than its
softest component. Concretely, weighting the
margin-7 run ten times against the margin-3 run
moves the pooled margin from 5 to 6 — checker
passing at 6, failing at 7 — still short of the
cheap run's own 7 (`marginReweight_concrete`).

Honest scope: bookkeeping over score records, as in
Phases 190-203. This does not stop anyone weighting
a report; it proves the weighted margin is trapped
between the component margins, so weights must be
declared and a complete trial list remains required
before any weighted quote means anything. Same
sealed tasks, one honest spend unit, faithful
counts, a real frontier baseline rather than a
strawman, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- Reweight a pool: count run `a` `k` times over
    against run `b` once. -/
def weightedPool (k : Nat) (a b : BenchScore) :
    BenchScore :=
  poolScore (scaleScore k a) b

/-- The reweighted columns are what they claim. -/
theorem weightedPool_columns
    (k : Nat) (a b : BenchScore) :
    (weightedPool k a b).accepted
        = k * a.accepted + b.accepted
      ∧ (weightedPool k a b).spent
        = k * a.spent + b.spent :=
  ⟨rfl, rfl⟩

/-- Weight one is the plain pool: no reweighting,
    no change. -/
theorem exactMargin_weighted_one
    (a b c : BenchScore) :
    exactMargin (weightedPool 1 a b) c
      = exactMargin (poolScore a b) c :=
  exactMargin_eq_of_columns_eq_left
    (by simp [weightedPool, poolScore, scaleScore])
    (by simp [weightedPool, poolScore, scaleScore])

/-- Weight zero is exactly the other run: dropping
    a run by weight zero quotes that run alone,
    which Phase 203 already traps. -/
theorem exactMargin_weighted_zero
    (a b c : BenchScore) :
    exactMargin (weightedPool 0 a b) c
      = exactMargin b c :=
  exactMargin_eq_of_columns_eq_left
    (by simp [weightedPool, poolScore, scaleScore])
    (by simp [weightedPool, poolScore, scaleScore])

/-- If both runs pass the checker at `m`, every
    positively reweighted pool passes too. -/
theorem marginFactorCheck_weighted_of_both
    {k m : Nat} (hk : 0 < k) {a b c : BenchScore}
    (ha : marginFactorCheck m a c = true)
    (hb : marginFactorCheck m b c = true) :
    marginFactorCheck m (weightedPool k a b) c
      = true := by
  apply marginFactorCheck_pool_of_both _ hb
  rw [marginFactorCheck_scale_left hk]
  exact ha

/-- If a positively reweighted pool passes at `m`,
    one of the runs already passed it: repetition
    cannot manufacture a pass neither run had. -/
theorem marginFactorCheck_weighted_imp
    {k m : Nat} (hk : 0 < k) {a b c : BenchScore}
    (h : marginFactorCheck m (weightedPool k a b) c
        = true) :
    marginFactorCheck m a c = true
      ∨ marginFactorCheck m b c = true := by
  rcases marginFactorCheck_pool_imp h with h' | h'
  · left
    rwa [marginFactorCheck_scale_left hk] at h'
  · exact Or.inr h'

/-- The reweighted exact margin lies between the
    component margins for every positive weight:
    reweighting interpolates, it never amplifies
    past the best component. -/
theorem exactMargin_weighted_between
    {k : Nat} (hk : 0 < k) {a b c : BenchScore}
    (ha : 0 < a.spent) (hb : 0 < b.spent)
    (hc : 0 < c.accepted) :
    min (exactMargin a c) (exactMargin b c)
        ≤ exactMargin (weightedPool k a b) c
      ∧ exactMargin (weightedPool k a b) c
        ≤ max (exactMargin a c) (exactMargin b c) := by
  have hsp : 0 < (scaleScore k a).spent :=
    Nat.mul_pos hk ha
  have hmin := exactMargin_min_le_pool hsp hb hc
  have hmax := exactMargin_pool_le_max hsp hb hc
  rw [exactMargin_scale_left hk] at hmin hmax
  exact ⟨hmin, hmax⟩

/-- Reweighting the baseline is trapped the same
    way: passing against both baselines passes
    against any positively reweighted pool of them. -/
theorem marginFactorCheck_weighted_baseline_of_both
    {k m : Nat} (hk : 0 < k) {a b b' : BenchScore}
    (h1 : marginFactorCheck m a b = true)
    (h2 : marginFactorCheck m a b' = true) :
    marginFactorCheck m a (weightedPool k b b')
      = true := by
  apply marginFactorCheck_pool_baseline_of_both _ h2
  rw [marginFactorCheck_scale_right hk]
  exact h1

/-- Passing against a reweighted baseline means
    already passing against one component: the
    reweighted baseline is no softer a target than
    its softest component. -/
theorem marginFactorCheck_weighted_baseline_imp
    {k m : Nat} (hk : 0 < k) {a b b' : BenchScore}
    (h : marginFactorCheck m a (weightedPool k b b')
        = true) :
    marginFactorCheck m a b = true
      ∨ marginFactorCheck m a b' = true := by
  rcases marginFactorCheck_pool_baseline_imp h
    with h' | h'
  · left
    rwa [marginFactorCheck_scale_right hk] at h'
  · exact Or.inr h'

/-- Concretely: the margin-7 run weighted ten times
    against the margin-3 run quotes margin 6 —
    up from the plain pool's 5, still short of 7 —
    and the checker passes at 6 and fails at 7.
    Ten copies of the cheap run do not drown the
    expensive one. -/
theorem marginReweight_concrete :
    exactMargin
        (weightedPool 10 ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨4, 4, 0, 8, 100, 10, 14⟩)
        ⟨1, 1, 0, 8, 100, 10, 11⟩ = 6
      ∧ marginFactorCheck 6
          (weightedPool 10 ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨4, 4, 0, 8, 100, 10, 14⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = true
      ∧ marginFactorCheck 7
          (weightedPool 10 ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨4, 4, 0, 8, 100, 10, 14⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = false
      ∧ exactMargin
          (weightedPool 0 ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨4, 4, 0, 8, 100, 10, 14⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms weightedPool_columns
#print axioms exactMargin_weighted_one
#print axioms exactMargin_weighted_zero
#print axioms marginFactorCheck_weighted_of_both
#print axioms marginFactorCheck_weighted_imp
#print axioms exactMargin_weighted_between
#print axioms marginFactorCheck_weighted_baseline_of_both
#print axioms marginFactorCheck_weighted_baseline_imp
#print axioms marginReweight_concrete
