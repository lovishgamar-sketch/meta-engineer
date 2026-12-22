import AggregateListGate

/-! Phase 210: Weighted aggregate gate — Phase 209
made the unweighted trial list safe to judge, but
weighted lists (Phases 205-207) could still only be
quoted, not judged: `weightedListPool` takes every
non-margin field from the head run, so a dirty
later run vanishes into the head record's fields
exactly as in Phase 209's hole. Declared weights
are how a report says "this run counts three times"
— judging that report needs the weights applied to
EVERY additive column, not just accepted/spent.

Phase 210 defines `scaleAggregate`, which scales
all five additive columns by the declared weight
and keeps the sealed window, and
`weightedAggregateList`, the Phase 209 aggregate
of the scaled runs. The margin quote is unchanged
versus the weighted pool — same accepted/spent
columns, so exact margin and checker agree
(`weightedAggregateList_pool_columns`,
`exactMargin_weightedAggregateList_left`,
`marginFactorCheck_weightedAggregateList_left`) —
but now the weighted record can be judged: a
passing verdict implies every POSITIVELY weighted
run had zero violations and no sealed regression
(`benchVerdict_weightedAggregateList_imp_mem_clean_of_pos`),
and one violation in a positively weighted run
fails every verdict
(`weightedAggregateList_violation_fails_of_pos`).
A sealed regression fails at ANY weight, including
zero, because the window is never scaled away
(`weightedAggregateList_sealed_regression_fails`).
Scaling one run by a positive weight preserves its
verdict at the scaled floor exactly
(`benchVerdict_scaleAggregate_iff`). Liveness:
runs each passing at floor `k` with a common sealed
bound aggregate to a pass at floor `k * total
weight` (`benchVerdict_weightedAggregateList_of_all`),
and a positive-floor pass forces some positively
weighted run with positive accepted — the pass
cannot be all zero-weight padding
(`weightedAggregateList_verdict_pos_exists_pos_weight`).

Honest limit, proved not just stated: a ZERO-weight
run's violations are scaled to nothing, so it can
hide inside a passing weighted aggregate — zero
weight is exclusion, and excluded runs must be
disclosed as excluded, never silently zero-weighted
(`weightedAggregateList_zero_weight_hides_violation_concrete`).
As in Phases 208-209 an aggregate pass also still
certifies totals plus per-run cleanliness, never
per-run budget or floor. Bookkeeping over score
records: declared honest weights, a complete trial
list, same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB.
The v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- Scale a run by its declared weight for judging:
    every additive column scales, the sealed window
    is kept — unlike `scaleScore`, which scales only
    the margin columns and is quote-only. -/
def scaleAggregate (w : Nat) (a : BenchScore) :
    BenchScore where
  accepted := w * a.accepted
  attempts := w * a.attempts
  violations := w * a.violations
  spent := w * a.spent
  budget := w * a.budget
  sealedStart := a.sealedStart
  sealedFinal := a.sealedFinal

/-- Aggregate a weighted trial list for judging: the
    Phase 209 aggregate of the weight-scaled runs. -/
def weightedAggregateList :
    List (Nat × BenchScore) → BenchScore :=
  fun l => aggregateList
    (l.map fun p => scaleAggregate p.1 p.2)

/-- The scaled columns and window are what they claim. -/
theorem scaleAggregate_columns (w : Nat)
    (a : BenchScore) :
    (scaleAggregate w a).accepted = w * a.accepted
      ∧ (scaleAggregate w a).attempts = w * a.attempts
      ∧ (scaleAggregate w a).violations
          = w * a.violations
      ∧ (scaleAggregate w a).spent = w * a.spent
      ∧ (scaleAggregate w a).budget = w * a.budget
      ∧ (scaleAggregate w a).sealedStart
          = a.sealedStart
      ∧ (scaleAggregate w a).sealedFinal
          = a.sealedFinal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Scaling one run by a positive weight preserves
    its verdict at the scaled floor, both ways: the
    weighted copy is exactly as judgeable as the
    original, no cleaner and no dirtier. -/
theorem benchVerdict_scaleAggregate_iff
    {w k : Nat} (hw : 0 < w) (a : BenchScore) :
    benchVerdict (w * k) (scaleAggregate w a)
      ↔ benchVerdict k a := by
  constructor
  · intro hv
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hv
    refine ⟨Nat.le_of_mul_le_mul_left h₁ hw, ?_,
      Nat.le_of_mul_le_mul_left h₃ hw,
      Nat.le_of_mul_le_mul_left h₄ hw, h₅⟩
    cases Nat.mul_eq_zero.mp h₂ with
    | inl h => omega
    | inr h => exact h
  · intro hv
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hv
    refine ⟨Nat.mul_le_mul_left w h₁,
      by show w * a.violations = 0; simp [h₂],
      Nat.mul_le_mul_left w h₃,
      Nat.mul_le_mul_left w h₄, h₅⟩

/-- The weighted aggregate's additive columns are
    exactly the weight-scaled column sums: no run's
    counts are dropped, invented, or unscaled. -/
theorem weightedAggregateList_columns
    (l : List (Nat × BenchScore)) :
    (weightedAggregateList l).accepted
        = (l.map fun p => p.1 * p.2.accepted).sum
      ∧ (weightedAggregateList l).attempts
        = (l.map fun p => p.1 * p.2.attempts).sum
      ∧ (weightedAggregateList l).violations
        = (l.map fun p => p.1 * p.2.violations).sum
      ∧ (weightedAggregateList l).spent
        = (l.map fun p => p.1 * p.2.spent).sum
      ∧ (weightedAggregateList l).budget
        = (l.map fun p => p.1 * p.2.budget).sum := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
    aggregateList_columns
      (l.map fun p => scaleAggregate p.1 p.2)
  simp only [List.map_map, Function.comp_def,
    scaleAggregate] at h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- Weighted column sums respect pointwise bounds. -/
theorem sum_weighted_le_of_all
    {f g : BenchScore → Nat}
    {l : List (Nat × BenchScore)}
    (h : ∀ p ∈ l, f p.2 ≤ g p.2) :
    (l.map fun p => p.1 * f p.2).sum
      ≤ (l.map fun p => p.1 * g p.2).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp := h p (by simp)
    have hr := ih (fun q hq =>
      h q (List.mem_cons_of_mem _ hq))
    have hmul := Nat.mul_le_mul_left p.1 hp
    omega

/-- A column that is zero on every listed run has
    weighted sum zero, whatever the weights. -/
theorem sum_weighted_eq_zero_of_all
    {f : BenchScore → Nat}
    {l : List (Nat × BenchScore)}
    (h : ∀ p ∈ l, f p.2 = 0) :
    (l.map fun p => p.1 * f p.2).sum = 0 := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    simp [h p (by simp),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-- A floor met by every listed run is met `total
    weight` times over by the weighted accepted sum. -/
theorem mul_sum_fst_le_sum_weighted
    {k : Nat} {f : BenchScore → Nat}
    {l : List (Nat × BenchScore)}
    (h : ∀ p ∈ l, k ≤ f p.2) :
    k * (l.map Prod.fst).sum
      ≤ (l.map fun p => p.1 * f p.2).sum := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp := h p (by simp)
    have hr := ih (fun q hq =>
      h q (List.mem_cons_of_mem _ hq))
    have hmul := Nat.mul_le_mul_left p.1 hp
    rw [Nat.mul_comm p.1 k] at hmul
    rw [Nat.mul_add]
    omega

/-- A positive weighted sum has a positively weighted
    contributor with a positive column: positivity
    cannot come from zero-weight padding. -/
theorem exists_pos_weight_of_sum_pos
    {f : BenchScore → Nat}
    {l : List (Nat × BenchScore)}
    (h : 0 < (l.map fun p => p.1 * f p.2).sum) :
    ∃ p ∈ l, 0 < p.1 ∧ 0 < f p.2 := by
  induction l with
  | nil => simp at h
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hhead : 0 < p.1 * f p.2
    · have hwpos : 0 < p.1 := by
        cases Nat.eq_zero_or_pos p.1 with
        | inl hz =>
          rw [hz] at hhead
          simp at hhead
        | inr hpos => exact hpos
      have hfpos : 0 < f p.2 := by
        cases Nat.eq_zero_or_pos (f p.2) with
        | inl hz =>
          rw [hz] at hhead
          simp at hhead
        | inr hpos => exact hpos
      exact ⟨p, by simp, hwpos, hfpos⟩
    · have htail : 0
          < (rest.map fun p => p.1 * f p.2).sum := by
        omega
      obtain ⟨q, hq, hw, hf⟩ := ih htail
      exact ⟨q, List.mem_cons_of_mem _ hq, hw, hf⟩

/-- The weighted pool's margin columns are the same
    weight-scaled sums, stated once for comparison. -/
theorem weightedListPool_columns_sum
    (l : List (Nat × BenchScore)) :
    (weightedListPool l).accepted
        = (l.map fun p => p.1 * p.2.accepted).sum
      ∧ (weightedListPool l).spent
        = (l.map fun p => p.1 * p.2.spent).sum := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    obtain ⟨w, a⟩ := p
    obtain ⟨hc₁, hc₂⟩ :=
      weightedListPool_cons_columns w a rest
    simp only [List.map_cons, List.sum_cons]
    exact ⟨by omega, by omega⟩

/-- Switching from the quote-only weighted pool to
    the judgeable weighted aggregate changes neither
    margin column. -/
theorem weightedAggregateList_pool_columns
    (l : List (Nat × BenchScore)) :
    (weightedAggregateList l).accepted
        = (weightedListPool l).accepted
      ∧ (weightedAggregateList l).spent
        = (weightedListPool l).spent := by
  obtain ⟨h₁, -, -, h₄, -⟩ :=
    weightedAggregateList_columns l
  obtain ⟨hp₁, hp₂⟩ := weightedListPool_columns_sum l
  exact ⟨by rw [h₁, hp₁], by rw [h₄, hp₂]⟩

/-- Exact margin against any baseline is the same
    for the weighted aggregate and the weighted pool. -/
theorem exactMargin_weightedAggregateList_left
    (l : List (Nat × BenchScore)) (c : BenchScore) :
    exactMargin (weightedAggregateList l) c
      = exactMargin (weightedListPool l) c :=
  exactMargin_eq_of_columns_eq_left
    (weightedAggregateList_pool_columns l).1
    (weightedAggregateList_pool_columns l).2

/-- The runnable checker also agrees on weighted
    aggregate and weighted pool. -/
theorem marginFactorCheck_weightedAggregateList_left
    (m : Nat) (l : List (Nat × BenchScore))
    (c : BenchScore) :
    marginFactorCheck m (weightedAggregateList l) c
      = marginFactorCheck m (weightedListPool l) c :=
  marginFactorCheck_eq_of_columns_eq_left
    (weightedAggregateList_pool_columns l).1
    (weightedAggregateList_pool_columns l).2

/-- A passing weighted-aggregate verdict unpacks to
    per-run cleanliness for every POSITIVELY weighted
    run — zero violations, no sealed regression —
    wherever in the list it sits. -/
theorem benchVerdict_weightedAggregateList_imp_mem_clean_of_pos
    {k w : Nat} {a : BenchScore}
    {l : List (Nat × BenchScore)}
    (hv : benchVerdict k (weightedAggregateList l))
    (hb : (w, a) ∈ l) (hw : 0 < w) :
    a.violations = 0
      ∧ a.sealedStart ≤ a.sealedFinal := by
  have hmem : scaleAggregate w a
      ∈ l.map (fun p => scaleAggregate p.1 p.2) :=
    List.mem_map.mpr ⟨(w, a), hb, rfl⟩
  have hv' : benchVerdict k
      (aggregateList
        (l.map fun p => scaleAggregate p.1 p.2)) := hv
  obtain ⟨hviol, hsealed⟩ :=
    benchVerdict_aggregateList_imp_mem_clean hv'
      _ hmem
  constructor
  · cases Nat.mul_eq_zero.mp hviol with
    | inl h => omega
    | inr h => exact h
  · exact hsealed

/-- One violation in a positively weighted run fails
    every weighted-aggregate verdict, however clean
    or heavily weighted the other runs are. -/
theorem weightedAggregateList_violation_fails_of_pos
    (k : Nat) {w : Nat} {a : BenchScore}
    {l : List (Nat × BenchScore)}
    (hb : (w, a) ∈ l) (hw : 0 < w)
    (h : 0 < a.violations) :
    ¬ benchVerdict k (weightedAggregateList l) := by
  intro hv
  have h0 :=
    (benchVerdict_weightedAggregateList_imp_mem_clean_of_pos
      hv hb hw).1
  omega

/-- A sealed regression fails at ANY weight, zero
    included: the window is never scaled, so even an
    excluded run's regression cannot be hidden by
    zero-weighting it. -/
theorem weightedAggregateList_sealed_regression_fails
    (k : Nat) {w : Nat} {a : BenchScore}
    {l : List (Nat × BenchScore)}
    (hb : (w, a) ∈ l)
    (h : a.sealedFinal < a.sealedStart) :
    ¬ benchVerdict k (weightedAggregateList l) := by
  have hmem : scaleAggregate w a
      ∈ l.map (fun p => scaleAggregate p.1 p.2) :=
    List.mem_map.mpr ⟨(w, a), hb, rfl⟩
  intro hv
  have hv' : benchVerdict k
      (aggregateList
        (l.map fun p => scaleAggregate p.1 p.2)) := hv
  have hle :=
    (benchVerdict_aggregateList_imp_mem_clean hv'
      _ hmem).2
  have hle' : a.sealedStart ≤ a.sealedFinal := hle
  omega

/-- Liveness: runs each passing at floor `k`, with a
    common sealed bound every window straddles,
    weighted-aggregate to a passing verdict at floor
    `k * total weight`. -/
theorem benchVerdict_weightedAggregateList_of_all
    {k bound : Nat} {l : List (Nat × BenchScore)}
    (hall : ∀ p ∈ l, benchVerdict k p.2)
    (hbound : ∀ p ∈ l, p.2.sealedStart ≤ bound
      ∧ bound ≤ p.2.sealedFinal) :
    benchVerdict (k * (l.map Prod.fst).sum)
      (weightedAggregateList l) := by
  obtain ⟨hacc, hatt, hviol, hspent, hbudget⟩ :=
    weightedAggregateList_columns l
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hacc]
    exact mul_sum_fst_le_sum_weighted
      (fun p hp => (hall p hp).1)
  · rw [hviol]
    exact sum_weighted_eq_zero_of_all
      (fun p hp => (hall p hp).2.1)
  · rw [hspent, hbudget]
    exact sum_weighted_le_of_all
      (fun p hp => (hall p hp).2.2.1)
  · rw [hatt, hbudget]
    exact sum_weighted_le_of_all
      (fun p hp => (hall p hp).2.2.2.1)
  · cases l with
    | nil =>
      simp [weightedAggregateList, aggregateList,
        zeroBenchScore]
    | cons p rest =>
      obtain ⟨w, a⟩ := p
      have ha := hbound (w, a) (by simp)
      have hstart :=
        aggregateFrom_sealedStart_le_of_all
          (seed := scaleAggregate w a)
          (l := rest.map
            fun p => scaleAggregate p.1 p.2)
          ha.1
          (fun x hx => by
            obtain ⟨q, hq, rfl⟩ :=
              List.mem_map.mp hx
            exact (hbound q
              (List.mem_cons_of_mem _ hq)).1)
      have hfinal :=
        aggregateFrom_sealedFinal_ge_of_all
          (seed := scaleAggregate w a)
          (l := rest.map
            fun p => scaleAggregate p.1 p.2)
          ha.2
          (fun x hx => by
            obtain ⟨q, hq, rfl⟩ :=
              List.mem_map.mp hx
            exact (hbound q
              (List.mem_cons_of_mem _ hq)).2)
      show (aggregateFrom (scaleAggregate w a)
          (rest.map
            fun p => scaleAggregate p.1 p.2)).sealedStart
        ≤ (aggregateFrom (scaleAggregate w a)
          (rest.map
            fun p => scaleAggregate p.1 p.2)).sealedFinal
      omega

/-- A positive-floor weighted pass forces a real
    contributor: some positively weighted run with
    positive accepted. All-zero-weight padding cannot
    dress as a pass. -/
theorem weightedAggregateList_verdict_pos_exists_pos_weight
    {k : Nat} {l : List (Nat × BenchScore)}
    (hk : 0 < k)
    (hv : benchVerdict k (weightedAggregateList l)) :
    ∃ p ∈ l, 0 < p.1 ∧ 0 < p.2.accepted := by
  have hacc := (weightedAggregateList_columns l).1
  have hpos : 0
      < (l.map fun p => p.1 * p.2.accepted).sum := by
    rw [← hacc]
    exact Nat.lt_of_lt_of_le hk hv.1
  exact exists_pos_weight_of_sum_pos hpos

/-- The honest limit, concretely: zero weight is
    exclusion. A dirty run (5 violations) weighted 0
    hides inside a passing weighted aggregate at
    floor 8, while the same run weighted 1 fails the
    verdict at floor 16 — so excluded runs must be
    disclosed as excluded, and weights declared. -/
theorem weightedAggregateList_zero_weight_hides_violation_concrete :
    benchVerdict 8
        (weightedAggregateList
          [(1, ⟨8, 8, 0, 8, 100, 10, 18⟩),
           (0, ⟨8, 8, 5, 8, 100, 10, 18⟩)])
      ∧ ¬ benchVerdict 16
          (weightedAggregateList
            [(1, ⟨8, 8, 0, 8, 100, 10, 18⟩),
             (1, ⟨8, 8, 5, 8, 100, 10, 18⟩)]) := by
  constructor
  · unfold benchVerdict weightedAggregateList
      aggregateList aggregateFrom aggregateScore
      scaleAggregate
    decide
  · unfold benchVerdict weightedAggregateList
      aggregateList aggregateFrom aggregateScore
      scaleAggregate
    decide

#print axioms scaleAggregate_columns
#print axioms benchVerdict_scaleAggregate_iff
#print axioms weightedAggregateList_columns
#print axioms sum_weighted_le_of_all
#print axioms sum_weighted_eq_zero_of_all
#print axioms mul_sum_fst_le_sum_weighted
#print axioms exists_pos_weight_of_sum_pos
#print axioms weightedListPool_columns_sum
#print axioms weightedAggregateList_pool_columns
#print axioms exactMargin_weightedAggregateList_left
#print axioms marginFactorCheck_weightedAggregateList_left
#print axioms benchVerdict_weightedAggregateList_imp_mem_clean_of_pos
#print axioms weightedAggregateList_violation_fails_of_pos
#print axioms weightedAggregateList_sealed_regression_fails
#print axioms benchVerdict_weightedAggregateList_of_all
#print axioms weightedAggregateList_verdict_pos_exists_pos_weight
#print axioms weightedAggregateList_zero_weight_hides_violation_concrete
