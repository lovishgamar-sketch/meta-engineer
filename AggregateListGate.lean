import AggregateVerdictGate

/-! Phase 209: Aggregate list gate — Phase 208 made
pooling two runs safe to judge; real trial lists are
not bounded at two. The Phase 205 weighted list pool
still takes every non-margin field from the head run,
so judging it would launder every later run: a dirty
middle run vanishes exactly as in Phase 208's pair
hole (`weightedListPool_hides_violation_concrete`).

Phase 209 folds `aggregateScore` over a whole list
(`aggregateList`, seeded by the head run so the sealed
window needs no fictitious identity element; the empty
list is the zero record). Every additive column is the
sum over the list (`aggregateList_columns`), the sealed
window is the conservative intersection — aggregate
start at least every run's start, aggregate final at
most every run's final — and regrouping the fold
changes nothing (`aggregateFrom_append`,
`aggregateScore_assoc`). A passing aggregate verdict
therefore implies EVERY listed run had zero violations
and no sealed regression
(`benchVerdict_aggregateList_imp_mem_clean`); one
violation or one sealed regression anywhere in the
list fails every aggregate verdict
(`aggregateList_violation_fails`,
`aggregateList_sealed_regression_fails`). The margin
quote is unchanged: aggregate and weight-1 weighted
pool share accepted/spent columns, so exact margin
and checker agree (`exactMargin_aggregateList_left`,
`marginFactorCheck_aggregateList_left`). Liveness:
runs each passing at floor `k` with a common sealed
bound aggregate to a pass at floor `k * length`
(`benchVerdict_aggregateList_of_all`) — the gate is
not reject-everything.

Honest limits, proved not just stated: the empty list
passes at floor 0 vacuously, so a positive floor is
what forces a nonempty list
(`aggregateList_empty_vacuous`,
`aggregateList_verdict_pos_nonempty`); and as in
Phase 208 an aggregate pass certifies totals plus
per-run cleanliness, never per-run budget or floor —
slack still compensates overspend across the list
(`aggregateList_compensation_concrete`). Bookkeeping
over score records, as in Phases 124 and 190-208: a
complete trial list (no run quietly omitted before
aggregating), same sealed tasks, one honest spend
unit, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain benchmark
TCB. The v1 proposer is still synthetic, not a
frontier LLM, no trial of this shape has been run
against one, and no lower-cost, margin, or superiority
claim is made. -/

/-- Fold aggregation over a list from a seed run:
    each next run is aggregated in, field for field. -/
def aggregateFrom (seed : BenchScore) :
    List BenchScore → BenchScore
  | [] => seed
  | a :: rest => aggregateFrom (aggregateScore seed a) rest

/-- Aggregate a whole trial list for judging. The head
    run seeds the fold, so the sealed window is the
    intersection of real windows; the empty list is
    the zero record. -/
def aggregateList : List BenchScore → BenchScore
  | [] => zeroBenchScore
  | a :: rest => aggregateFrom a rest

/-- Aggregation regroups freely: the three-run case of
    fold order irrelevance, field for field. -/
theorem aggregateScore_assoc (a b c : BenchScore) :
    aggregateScore (aggregateScore a b) c
      = aggregateScore a (aggregateScore b c) := by
  cases a; cases b; cases c
  simp [aggregateScore, Nat.add_assoc, Nat.max_assoc,
    Nat.min_assoc]

/-- Splitting a fold at any point changes nothing:
    aggregating the first part, then continuing with
    the second, is aggregating the whole. -/
theorem aggregateFrom_append (seed : BenchScore)
    (l₁ l₂ : List BenchScore) :
    aggregateFrom seed (l₁ ++ l₂)
      = aggregateFrom (aggregateFrom seed l₁) l₂ := by
  induction l₁ generalizing seed with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, aggregateFrom]
    exact ih _

/-- The folded additive columns are seed plus list
    sums: no run's accepted, attempts, violations,
    spent or budget is dropped or invented. -/
theorem aggregateFrom_columns (seed : BenchScore)
    (l : List BenchScore) :
    (aggregateFrom seed l).accepted
        = seed.accepted
          + (l.map BenchScore.accepted).sum
      ∧ (aggregateFrom seed l).attempts
        = seed.attempts
          + (l.map BenchScore.attempts).sum
      ∧ (aggregateFrom seed l).violations
        = seed.violations
          + (l.map BenchScore.violations).sum
      ∧ (aggregateFrom seed l).spent
        = seed.spent + (l.map BenchScore.spent).sum
      ∧ (aggregateFrom seed l).budget
        = seed.budget
          + (l.map BenchScore.budget).sum := by
  induction l generalizing seed with
  | nil => simp [aggregateFrom]
  | cons a rest ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
      ih (aggregateScore seed a)
    simp only [aggregateFrom, List.map_cons,
      List.sum_cons, aggregateScore] at *
    exact ⟨by omega, by omega, by omega, by omega,
      by omega⟩

/-- The list aggregate's additive columns are exactly
    the column sums over the list. -/
theorem aggregateList_columns (l : List BenchScore) :
    (aggregateList l).accepted
        = (l.map BenchScore.accepted).sum
      ∧ (aggregateList l).attempts
        = (l.map BenchScore.attempts).sum
      ∧ (aggregateList l).violations
        = (l.map BenchScore.violations).sum
      ∧ (aggregateList l).spent
        = (l.map BenchScore.spent).sum
      ∧ (aggregateList l).budget
        = (l.map BenchScore.budget).sum := by
  cases l with
  | nil => simp [aggregateList, zeroBenchScore]
  | cons a rest =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
      aggregateFrom_columns a rest
    simp only [aggregateList, List.map_cons,
      List.sum_cons]
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- The aggregate sealed start never moves earlier
    than the seed's: intersection only shrinks. -/
theorem aggregateFrom_sealedStart_ge_seed
    (seed : BenchScore) (l : List BenchScore) :
    seed.sealedStart
      ≤ (aggregateFrom seed l).sealedStart := by
  induction l generalizing seed with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    have h := ih (seed := aggregateScore seed a)
    simp only [aggregateFrom, aggregateScore] at h ⊢
    omega

/-- Every listed run's sealed start is at or before
    the aggregate start: no start hides below the max. -/
theorem aggregateFrom_sealedStart_ge_mem
    {seed b : BenchScore} {l : List BenchScore}
    (hb : b ∈ l) :
    b.sealedStart
      ≤ (aggregateFrom seed l).sealedStart := by
  induction l generalizing seed with
  | nil => cases hb
  | cons a rest ih =>
    cases List.mem_cons.mp hb with
    | inl h =>
      subst h
      have hge := aggregateFrom_sealedStart_ge_seed
        (aggregateScore seed b) rest
      simp only [aggregateFrom, aggregateScore] at hge ⊢
      omega
    | inr h =>
      exact ih h

/-- The aggregate sealed final never moves later than
    the seed's. -/
theorem aggregateFrom_sealedFinal_le_seed
    (seed : BenchScore) (l : List BenchScore) :
    (aggregateFrom seed l).sealedFinal
      ≤ seed.sealedFinal := by
  induction l generalizing seed with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    have h := ih (seed := aggregateScore seed a)
    simp only [aggregateFrom, aggregateScore] at h ⊢
    omega

/-- Every listed run's sealed final is at or after the
    aggregate final: no final hides above the min. -/
theorem aggregateFrom_sealedFinal_le_mem
    {seed b : BenchScore} {l : List BenchScore}
    (hb : b ∈ l) :
    (aggregateFrom seed l).sealedFinal
      ≤ b.sealedFinal := by
  induction l generalizing seed with
  | nil => cases hb
  | cons a rest ih =>
    cases List.mem_cons.mp hb with
    | inl h =>
      subst h
      have hle := aggregateFrom_sealedFinal_le_seed
        (aggregateScore seed b) rest
      simp only [aggregateFrom, aggregateScore] at hle ⊢
      omega
    | inr h =>
      exact ih h

/-- If the seed and every listed run start at or before
    a bound, so does the aggregate: the compatibility
    half of liveness. -/
theorem aggregateFrom_sealedStart_le_of_all
    {seed : BenchScore} {l : List BenchScore} {bound : Nat}
    (hseed : seed.sealedStart ≤ bound)
    (hall : ∀ a ∈ l, a.sealedStart ≤ bound) :
    (aggregateFrom seed l).sealedStart ≤ bound := by
  induction l generalizing seed with
  | nil => exact hseed
  | cons a rest ih =>
    apply ih
    · simp only [aggregateScore]
      have ha := hall a (List.mem_cons_self)
      omega
    · exact fun x hx =>
        hall x (List.mem_cons_of_mem _ hx)

/-- If a bound is at or before the seed's and every
    listed run's sealed final, it is at or before the
    aggregate final. -/
theorem aggregateFrom_sealedFinal_ge_of_all
    {seed : BenchScore} {l : List BenchScore} {bound : Nat}
    (hseed : bound ≤ seed.sealedFinal)
    (hall : ∀ a ∈ l, bound ≤ a.sealedFinal) :
    bound ≤ (aggregateFrom seed l).sealedFinal := by
  induction l generalizing seed with
  | nil => exact hseed
  | cons a rest ih =>
    apply ih
    · simp only [aggregateScore]
      have ha := hall a (List.mem_cons_self)
      omega
    · exact fun x hx =>
        hall x (List.mem_cons_of_mem _ hx)


/-- Every listed run's sealed start is at or before the
    list aggregate's start. -/
theorem aggregateList_sealedStart_ge_mem
    {b : BenchScore} {l : List BenchScore} (hb : b ∈ l) :
    b.sealedStart ≤ (aggregateList l).sealedStart := by
  cases l with
  | nil => cases hb
  | cons a rest =>
    cases List.mem_cons.mp hb with
    | inl h =>
      subst h
      exact aggregateFrom_sealedStart_ge_seed b rest
    | inr h =>
      exact aggregateFrom_sealedStart_ge_mem h

/-- The list aggregate's sealed final is at or before
    every listed run's final. -/
theorem aggregateList_sealedFinal_le_mem
    {b : BenchScore} {l : List BenchScore} (hb : b ∈ l) :
    (aggregateList l).sealedFinal ≤ b.sealedFinal := by
  cases l with
  | nil => cases hb
  | cons a rest =>
    cases List.mem_cons.mp hb with
    | inl h =>
      subst h
      exact aggregateFrom_sealedFinal_le_seed b rest
    | inr h =>
      exact aggregateFrom_sealedFinal_le_mem h


/-- A listed run's violations are one term of the
    violations sum. -/
theorem violations_le_sum_map_mem
    {b : BenchScore} {l : List BenchScore} (hb : b ∈ l) :
    b.violations
      ≤ (l.map BenchScore.violations).sum := by
  induction l with
  | nil => cases hb
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    cases List.mem_cons.mp hb with
    | inl h => subst h; omega
    | inr h =>
      have hle := ih h
      omega

/-- A passing list-aggregate verdict unpacks to per-run
    cleanliness for EVERY listed run — zero violations,
    no sealed regression — however long the list and
    wherever in it a run sits. -/
theorem benchVerdict_aggregateList_imp_mem_clean
    {k : Nat} {l : List BenchScore}
    (hv : benchVerdict k (aggregateList l)) :
    ∀ b ∈ l, b.violations = 0
      ∧ b.sealedStart ≤ b.sealedFinal := by
  intro b hb
  obtain ⟨-, hviol, -, -, hsealed⟩ := hv
  have hsum := (aggregateList_columns l).2.2.1
  rw [hsum] at hviol
  constructor
  · have hle := violations_le_sum_map_mem hb
    omega
  · have h₁ := aggregateList_sealedStart_ge_mem hb
    have h₂ := aggregateList_sealedFinal_le_mem hb
    omega

/-- One violation anywhere in the list fails every
    aggregate verdict, however clean the other runs. -/
theorem aggregateList_violation_fails
    (k : Nat) {l : List BenchScore} {b : BenchScore}
    (hb : b ∈ l) (h : 0 < b.violations) :
    ¬ benchVerdict k (aggregateList l) := by
  intro hv
  have h0 :=
    (benchVerdict_aggregateList_imp_mem_clean hv b hb).1
  omega

/-- One sealed regression anywhere in the list fails
    every aggregate verdict: proxy gaming in one run
    cannot be averaged away by clean partners. -/
theorem aggregateList_sealed_regression_fails
    (k : Nat) {l : List BenchScore} {b : BenchScore}
    (hb : b ∈ l) (h : b.sealedFinal < b.sealedStart) :
    ¬ benchVerdict k (aggregateList l) := by
  intro hv
  have hle :=
    (benchVerdict_aggregateList_imp_mem_clean hv b hb).2
  omega

/-- Column sums respect pointwise bounds. -/
theorem sum_map_le_sum_map
    {f g : BenchScore → Nat} {l : List BenchScore}
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self)
    have hr := ih (fun x hx =>
      h x (List.mem_cons_of_mem _ hx))
    omega

/-- A column that is zero on every listed run sums to
    zero. -/
theorem sum_map_eq_zero_of_all
    {f : BenchScore → Nat} {l : List BenchScore}
    (h : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- A floor met by every listed run is met `length`
    times over by the accepted sum. -/
theorem mul_length_le_sum_map_accepted
    {k : Nat} {l : List BenchScore}
    (h : ∀ a ∈ l, k ≤ a.accepted) :
    k * l.length
      ≤ (l.map BenchScore.accepted).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.map_cons,
      List.sum_cons]
    have ha := h a (List.mem_cons_self)
    have hr := ih (fun x hx =>
      h x (List.mem_cons_of_mem _ hx))
    have : k * (rest.length + 1)
        = k * rest.length + k := by
      rw [Nat.mul_succ]
    omega

/-- Liveness: runs each passing at floor `k`, with a
    common sealed bound every window straddles (the
    normal shape: one sealed window), aggregate to a
    passing verdict at floor `k * length`. -/
theorem benchVerdict_aggregateList_of_all
    {k bound : Nat} {l : List BenchScore}
    (hall : ∀ a ∈ l, benchVerdict k a)
    (hbound : ∀ a ∈ l, a.sealedStart ≤ bound
      ∧ bound ≤ a.sealedFinal) :
    benchVerdict (k * l.length) (aggregateList l) := by
  obtain ⟨hacc, hatt, hviol, hspent, hbudget⟩ :=
    aggregateList_columns l
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hacc]
    exact mul_length_le_sum_map_accepted
      (fun a ha => (hall a ha).1)
  · rw [hviol]
    exact sum_map_eq_zero_of_all
      (fun a ha => (hall a ha).2.1)
  · rw [hspent, hbudget]
    exact sum_map_le_sum_map
      (fun a ha => (hall a ha).2.2.1)
  · rw [hatt, hbudget]
    exact sum_map_le_sum_map
      (fun a ha => (hall a ha).2.2.2.1)
  · cases l with
    | nil =>
      simp [aggregateList, zeroBenchScore]
    | cons a rest =>
      have ha := hbound a (List.mem_cons_self)
      have hstart := aggregateFrom_sealedStart_le_of_all
        ha.1 (fun x hx =>
          (hbound x (List.mem_cons_of_mem _ hx)).1)
      have hfinal := aggregateFrom_sealedFinal_ge_of_all
        ha.2 (fun x hx =>
          (hbound x (List.mem_cons_of_mem _ hx)).2)
      simp only [aggregateList]
      omega

/-- The weight-1 weighted pool has the same accepted
    and spent columns as the list aggregate: switching
    to the judgeable record changes no margin quote. -/
theorem weightedListPool_one_columns (l : List BenchScore) :
    (weightedListPool (l.map fun a => (1, a))).accepted
        = (aggregateList l).accepted
      ∧ (weightedListPool (l.map fun a => (1, a))).spent
        = (aggregateList l).spent := by
  have hacc : ∀ l : List BenchScore,
      (weightedListPool (l.map fun a => (1, a))).accepted
        = (l.map BenchScore.accepted).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, weightedListPool,
        poolScore, scaleScore, List.sum_cons]
      omega
  have hsp : ∀ l : List BenchScore,
      (weightedListPool (l.map fun a => (1, a))).spent
        = (l.map BenchScore.spent).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, weightedListPool,
        poolScore, scaleScore, List.sum_cons]
      omega
  exact ⟨by rw [hacc, (aggregateList_columns l).1],
    by rw [hsp, (aggregateList_columns l).2.2.2.1]⟩

/-- Exact margin against any baseline is the same for
    the list aggregate and the weight-1 pool. -/
theorem exactMargin_aggregateList_left
    (l : List BenchScore) (c : BenchScore) :
    exactMargin (aggregateList l) c
      = exactMargin
          (weightedListPool (l.map fun a => (1, a))) c :=
  exactMargin_eq_of_columns_eq_left
    (weightedListPool_one_columns l).1.symm
    (weightedListPool_one_columns l).2.symm

/-- The runnable checker also agrees on aggregate list
    and weight-1 pool. -/
theorem marginFactorCheck_aggregateList_left
    (m : Nat) (l : List BenchScore) (c : BenchScore) :
    marginFactorCheck m (aggregateList l) c
      = marginFactorCheck m
          (weightedListPool (l.map fun a => (1, a))) c :=
  marginFactorCheck_eq_of_columns_eq_left
    (weightedListPool_one_columns l).1.symm
    (weightedListPool_one_columns l).2.symm

/-- The honest limit at the empty end: no runs at all
    passes floor 0 vacuously and no positive floor, so
    an aggregate pass means something only at a
    positive floor over a complete list. -/
theorem aggregateList_empty_vacuous :
    benchVerdict 0 (aggregateList [])
      ∧ ¬ benchVerdict 1 (aggregateList []) := by
  refine ⟨(by unfold benchVerdict aggregateList zeroBenchScore; decide),
    (by unfold benchVerdict aggregateList zeroBenchScore; decide)⟩

/-- A positive-floor aggregate pass forces a nonempty
    list: the vacuous empty pass cannot be dressed as
    a real one. -/
theorem aggregateList_verdict_pos_nonempty
    {k : Nat} {l : List BenchScore} (hk : 0 < k)
    (hv : benchVerdict k (aggregateList l)) :
    l ≠ [] := by
  intro hl
  subst hl
  have h := hv.1
  simp [aggregateList, zeroBenchScore] at h
  omega

/-- The hole this phase closes, concretely: the
    weight-1 pool of clean–dirty–clean passes the
    verdict at floor 24 (the middle run's 5 violations
    vanish into the head record's fields), while the
    aggregate of the same list fails it — at the same
    exact margin. -/
theorem weightedListPool_hides_violation_concrete :
    benchVerdict 24
        (weightedListPool
          [(1, ⟨8, 8, 0, 8, 100, 10, 18⟩),
           (1, ⟨8, 8, 5, 8, 100, 10, 18⟩),
           (1, ⟨8, 8, 0, 8, 100, 10, 18⟩)])
      ∧ ¬ benchVerdict 24
          (aggregateList
            [⟨8, 8, 0, 8, 100, 10, 18⟩,
             ⟨8, 8, 5, 8, 100, 10, 18⟩,
             ⟨8, 8, 0, 8, 100, 10, 18⟩])
      ∧ exactMargin
          (aggregateList
            [⟨8, 8, 0, 8, 100, 10, 18⟩,
             ⟨8, 8, 5, 8, 100, 10, 18⟩,
             ⟨8, 8, 0, 8, 100, 10, 18⟩])
          ⟨1, 1, 0, 8, 100, 10, 11⟩
        = exactMargin
          (weightedListPool
            [(1, ⟨8, 8, 0, 8, 100, 10, 18⟩),
             (1, ⟨8, 8, 5, 8, 100, 10, 18⟩),
             (1, ⟨8, 8, 0, 8, 100, 10, 18⟩)])
          ⟨1, 1, 0, 8, 100, 10, 11⟩ := by
  refine ⟨(by unfold benchVerdict weightedListPool poolScore scaleScore; decide),
    (by unfold benchVerdict aggregateList aggregateFrom aggregateScore; decide),
    exactMargin_aggregateList_left _ _⟩

/-- The honest limit, concretely: slack compensates
    overspend across the list. A run that spent 150 of
    a 100 budget aggregates with two frugal partners to
    a passing verdict at floor 24 while failing its
    own; per-run budget and floor still need per-run
    verdicts. -/
theorem aggregateList_compensation_concrete :
    benchVerdict 24
        (aggregateList
          [⟨8, 8, 0, 150, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩])
      ∧ ¬ benchVerdict 8 ⟨8, 8, 0, 150, 100, 10, 18⟩ := by
  refine ⟨(by unfold benchVerdict aggregateList aggregateFrom aggregateScore; decide),
    (by unfold benchVerdict; decide)⟩

#print axioms aggregateScore_assoc
#print axioms aggregateFrom_append
#print axioms aggregateFrom_columns
#print axioms aggregateList_columns
#print axioms aggregateFrom_sealedStart_ge_seed
#print axioms aggregateFrom_sealedStart_ge_mem
#print axioms aggregateFrom_sealedFinal_le_seed
#print axioms aggregateFrom_sealedFinal_le_mem
#print axioms aggregateFrom_sealedStart_le_of_all
#print axioms aggregateFrom_sealedFinal_ge_of_all
#print axioms aggregateList_sealedStart_ge_mem
#print axioms aggregateList_sealedFinal_le_mem
#print axioms violations_le_sum_map_mem
#print axioms benchVerdict_aggregateList_imp_mem_clean
#print axioms aggregateList_violation_fails
#print axioms aggregateList_sealed_regression_fails
#print axioms sum_map_le_sum_map
#print axioms sum_map_eq_zero_of_all
#print axioms mul_length_le_sum_map_accepted
#print axioms benchVerdict_aggregateList_of_all
#print axioms weightedListPool_one_columns
#print axioms exactMargin_aggregateList_left
#print axioms marginFactorCheck_aggregateList_left
#print axioms aggregateList_empty_vacuous
#print axioms aggregateList_verdict_pos_nonempty
#print axioms weightedListPool_hides_violation_concrete
#print axioms aggregateList_compensation_concrete
