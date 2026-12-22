import MarginReweightGate

/-! Phase 205: Margin weights gate — arbitrary
declared weights on both runs still only interpolate.

Phase 204 weighted one run against the other counted
once. A reporter could still declare weights on both
sides — `k` copies of the cheap run against `l` copies
of the expensive one — and hope some pair `(k, l)`
quotes past both components, or that inflating both
weights together changes the answer. Phase 205 proves
neither move works. `weightedPool2 k l a b` pools
`scaleScore k a` with `scaleScore l b`. Weights
`(1, 1)` are the plain pool
(`exactMargin_weighted2_one_one`) and weight `1` on
the second run is exactly Phase 204
(`exactMargin_weighted2_right_one`). Multiplying both
weights by a common positive factor changes neither
the exact margin (`exactMargin_weighted2_common_scale`)
nor the checker (`marginFactorCheck_weighted2_common_scale`):
only the ratio of the weights can matter, never their
absolute size. For any positive weights, both runs
passing makes the weighted pool pass
(`marginFactorCheck_weighted2_of_both`), and a passing
weighted pool means one run already passed
(`marginFactorCheck_weighted2_imp`). The weighted
exact margin lies between the component margins for
every pair of positive weights
(`exactMargin_weighted2_between`). The same trap holds
weighting the baseline
(`marginFactorCheck_weighted2_baseline_of_both`,
`marginFactorCheck_weighted2_baseline_imp`).
Concretely, weights `(10, 1)` on the margin-7 and
margin-3 runs quote margin 6, weights `(1, 10)` quote
margin 3, and weights `(20, 10)` quote the same
margin 5 as weights `(2, 1)` — checker passing at 5,
failing at 6 (`marginWeights_concrete`).

Honest scope: bookkeeping over score records, as in
Phases 190-204. This does not stop anyone weighting a
report; it proves every positively weighted margin is
trapped between the component margins and depends at
most on the weight ratio, so weights must be declared
and a complete trial list remains required before any
weighted quote means anything. Same sealed tasks, one
honest spend unit, faithful counts, a real frontier
baseline rather than a strawman, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
trial of this shape has been run against one, and no
lower-cost, margin, or superiority claim is made. -/

/-- Weight both runs: count run `a` `k` times over
    against run `b` `l` times over. -/
def weightedPool2 (k l : Nat) (a b : BenchScore) :
    BenchScore :=
  poolScore (scaleScore k a) (scaleScore l b)

/-- The weighted columns are what they claim. -/
theorem weightedPool2_columns
    (k l : Nat) (a b : BenchScore) :
    (weightedPool2 k l a b).accepted
        = k * a.accepted + l * b.accepted
      ∧ (weightedPool2 k l a b).spent
        = k * a.spent + l * b.spent :=
  ⟨rfl, rfl⟩

/-- Weights `(1, 1)` are the plain pool. -/
theorem exactMargin_weighted2_one_one
    (a b c : BenchScore) :
    exactMargin (weightedPool2 1 1 a b) c
      = exactMargin (poolScore a b) c :=
  exactMargin_eq_of_columns_eq_left
    (by simp [weightedPool2, poolScore, scaleScore])
    (by simp [weightedPool2, poolScore, scaleScore])

/-- Weight `1` on the second run is exactly the
    Phase 204 one-sided reweighting. -/
theorem exactMargin_weighted2_right_one
    (k : Nat) (a b c : BenchScore) :
    exactMargin (weightedPool2 k 1 a b) c
      = exactMargin (weightedPool k a b) c :=
  exactMargin_eq_of_columns_eq_left
    (by simp [weightedPool2, weightedPool, poolScore,
      scaleScore])
    (by simp [weightedPool2, weightedPool, poolScore,
      scaleScore])

/-- Multiplying both weights by a common positive
    factor cannot change the exact margin: only the
    weight ratio can matter. -/
theorem exactMargin_weighted2_common_scale
    {t : Nat} (ht : 0 < t) (k l : Nat)
    (a b c : BenchScore) :
    exactMargin (weightedPool2 (t * k) (t * l) a b) c
      = exactMargin (weightedPool2 k l a b) c := by
  have hacc : (weightedPool2 (t * k) (t * l) a b).accepted
      = (scaleScore t (weightedPool2 k l a b)).accepted := by
    simp only [weightedPool2, poolScore, scaleScore]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  have hsp : (weightedPool2 (t * k) (t * l) a b).spent
      = (scaleScore t (weightedPool2 k l a b)).spent := by
    simp only [weightedPool2, poolScore, scaleScore]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  have h : exactMargin (weightedPool2 (t * k) (t * l) a b) c
      = exactMargin (scaleScore t (weightedPool2 k l a b)) c :=
    exactMargin_eq_of_columns_eq_left hacc hsp
  rw [h, exactMargin_scale_left ht]

/-- The checker is likewise invariant under a common
    positive rescaling of both weights. -/
theorem marginFactorCheck_weighted2_common_scale
    {t : Nat} (ht : 0 < t) (k l m : Nat)
    (a b c : BenchScore) :
    marginFactorCheck m (weightedPool2 (t * k) (t * l) a b) c
      = marginFactorCheck m (weightedPool2 k l a b) c := by
  have hacc : (weightedPool2 (t * k) (t * l) a b).accepted
      = (scaleScore t (weightedPool2 k l a b)).accepted := by
    simp only [weightedPool2, poolScore, scaleScore]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  have hsp : (weightedPool2 (t * k) (t * l) a b).spent
      = (scaleScore t (weightedPool2 k l a b)).spent := by
    simp only [weightedPool2, poolScore, scaleScore]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  have h : marginFactorCheck m
        (weightedPool2 (t * k) (t * l) a b) c
      = marginFactorCheck m
          (scaleScore t (weightedPool2 k l a b)) c := by
    unfold marginFactorCheck
    rw [hacc, hsp]
  rw [h, marginFactorCheck_scale_left ht]

/-- If both runs pass the checker at `m`, every
    positively weighted pool of them passes too. -/
theorem marginFactorCheck_weighted2_of_both
    {k l m : Nat} (hk : 0 < k) (hl : 0 < l)
    {a b c : BenchScore}
    (ha : marginFactorCheck m a c = true)
    (hb : marginFactorCheck m b c = true) :
    marginFactorCheck m (weightedPool2 k l a b) c
      = true := by
  apply marginFactorCheck_pool_of_both
  · rw [marginFactorCheck_scale_left hk]; exact ha
  · rw [marginFactorCheck_scale_left hl]; exact hb

/-- If a positively weighted pool passes at `m`, one
    of the runs already passed it: no pair of weights
    manufactures a pass neither run had. -/
theorem marginFactorCheck_weighted2_imp
    {k l m : Nat} (hk : 0 < k) (hl : 0 < l)
    {a b c : BenchScore}
    (h : marginFactorCheck m (weightedPool2 k l a b) c
        = true) :
    marginFactorCheck m a c = true
      ∨ marginFactorCheck m b c = true := by
  rcases marginFactorCheck_pool_imp h with h' | h'
  · left
    rwa [marginFactorCheck_scale_left hk] at h'
  · right
    rwa [marginFactorCheck_scale_left hl] at h'

/-- The weighted exact margin lies between the
    component margins for every pair of positive
    weights: two-sided weighting interpolates, it
    never amplifies past the best component. -/
theorem exactMargin_weighted2_between
    {k l : Nat} (hk : 0 < k) (hl : 0 < l)
    {a b c : BenchScore}
    (ha : 0 < a.spent) (hb : 0 < b.spent)
    (hc : 0 < c.accepted) :
    min (exactMargin a c) (exactMargin b c)
        ≤ exactMargin (weightedPool2 k l a b) c
      ∧ exactMargin (weightedPool2 k l a b) c
        ≤ max (exactMargin a c) (exactMargin b c) := by
  have hsp1 : 0 < (scaleScore k a).spent :=
    Nat.mul_pos hk ha
  have hsp2 : 0 < (scaleScore l b).spent :=
    Nat.mul_pos hl hb
  have hmin := exactMargin_min_le_pool hsp1 hsp2 hc
  have hmax := exactMargin_pool_le_max hsp1 hsp2 hc
  rw [exactMargin_scale_left hk,
    exactMargin_scale_left hl] at hmin hmax
  exact ⟨hmin, hmax⟩

/-- Weighting the baseline on both sides is trapped
    the same way: passing against both baselines
    passes against any positively weighted pool. -/
theorem marginFactorCheck_weighted2_baseline_of_both
    {k l m : Nat} (hk : 0 < k) (hl : 0 < l)
    {a b b' : BenchScore}
    (h1 : marginFactorCheck m a b = true)
    (h2 : marginFactorCheck m a b' = true) :
    marginFactorCheck m a (weightedPool2 k l b b')
      = true := by
  apply marginFactorCheck_pool_baseline_of_both
  · rw [marginFactorCheck_scale_right hk]; exact h1
  · rw [marginFactorCheck_scale_right hl]; exact h2

/-- Passing against a two-sided weighted baseline
    means already passing against one component: the
    weighted baseline is no softer a target than its
    softest component. -/
theorem marginFactorCheck_weighted2_baseline_imp
    {k l m : Nat} (hk : 0 < k) (hl : 0 < l)
    {a b b' : BenchScore}
    (h : marginFactorCheck m a (weightedPool2 k l b b')
        = true) :
    marginFactorCheck m a b = true
      ∨ marginFactorCheck m a b' = true := by
  rcases marginFactorCheck_pool_baseline_imp h
    with h' | h'
  · left
    rwa [marginFactorCheck_scale_right hk] at h'
  · right
    rwa [marginFactorCheck_scale_right hl] at h'

/-- Concretely: weights `(10, 1)` on the margin-7 and
    margin-3 runs quote margin 6, weights `(1, 10)`
    quote margin 3, and weights `(20, 10)` quote the
    same margin 5 as weights `(2, 1)`, checker
    passing at 5 and failing at 6. -/
theorem marginWeights_concrete :
    exactMargin
        (weightedPool2 10 1 ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨4, 4, 0, 8, 100, 10, 14⟩)
        ⟨1, 1, 0, 8, 100, 10, 11⟩ = 6
      ∧ exactMargin
          (weightedPool2 1 10 ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨4, 4, 0, 8, 100, 10, 14⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 3
      ∧ exactMargin
          (weightedPool2 20 10 ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨4, 4, 0, 8, 100, 10, 14⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 5
      ∧ marginFactorCheck 5
          (weightedPool2 20 10 ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨4, 4, 0, 8, 100, 10, 14⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = true
      ∧ marginFactorCheck 6
          (weightedPool2 20 10 ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨4, 4, 0, 8, 100, 10, 14⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms weightedPool2_columns
#print axioms exactMargin_weighted2_one_one
#print axioms exactMargin_weighted2_right_one
#print axioms exactMargin_weighted2_common_scale
#print axioms marginFactorCheck_weighted2_common_scale
#print axioms marginFactorCheck_weighted2_of_both
#print axioms marginFactorCheck_weighted2_imp
#print axioms exactMargin_weighted2_between
#print axioms marginFactorCheck_weighted2_baseline_of_both
#print axioms marginFactorCheck_weighted2_baseline_imp
#print axioms marginWeights_concrete
