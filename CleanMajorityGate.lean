import MajorityRunsGate

/-! Phase 213: Clean majority gate — majority
without a dirty minority.

Phase 212 defined the majority claim and proved
its honest limit concretely: a majority pass
tolerates a dirty minority, so "passed in a
majority of trials" can hide runs with escaped
violations or sealed regressions. Quoting that
claim where cleanliness matters is exactly the
laundering this project exists to block.

Phase 213 defines the strengthened claim.
`runClean sc` is the safety half of the Phase 124
verdict alone: zero violations and no sealed
regression (no liveness floor, no budget clause).
`cleanMajorityVerdict k l` is majority pass at
floor `k` AND every listed run clean. A clean
stalling minority is still tolerated — that is
what majority means — but a dirty minority is
not, at any size.

What is proved. Passing implies clean
(`benchVerdict_imp_runClean`), so the per-run
claim implies clean majority
(`allRunsVerdict_imp_cleanMajorityVerdict`), and
clean majority implies majority, non-emptiness,
a witnessed passing run, and cleanliness of
every listed run. Failure is exact: not clean
majority iff not majority or some listed run is
dirty (`not_cleanMajorityVerdict_iff`). The claim
is reorder-invariant, majorities-with-cleanliness
of both halves compose, and lowering the floor
can only help. Clean majority also pools
cleanly in the one column it controls: the
aggregate violation total is exactly zero
(`cleanMajorityVerdict_aggregate_violations`).

Honest limits, proved concretely both ways.
Clean majority is strictly weaker than per-run
pass: two passes plus a clean stall is a clean
majority that fails `allRunsVerdict`
(`cleanMajority_stall_minority_concrete`). It is
strictly stronger than plain majority: the
Phase 212 dirty minority and a sealed-regression
minority both pass majority and fail clean
majority (`majority_not_cleanMajority_concrete`,
`sealed_regression_minority_concrete`). And it is
incomparable with the aggregate claim: a clean
overspending minority keeps clean majority while
the pooled aggregate fails its budget
(`cleanMajority_not_aggregate_concrete`), while
one big pass carrying two clean stalls passes
the aggregate with no majority at all
(`aggregate_not_cleanMajority_concrete`). Clean
majority therefore certifies majority liveness
plus total cleanliness — never per-run budget,
never per-run floor, never pooled totals.
Bookkeeping over score records: a complete trial
list, same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- The safety half of the verdict alone: zero
    violations, sealed measure not regressed. -/
def runClean (sc : BenchScore) : Prop :=
  sc.violations = 0 ∧ sc.sealedStart ≤ sc.sealedFinal

/-- Majority pass at floor `k`, and every listed
    run clean: no dirty minority, however small. -/
def cleanMajorityVerdict (k : Nat)
    (l : List BenchScore) : Prop :=
  majorityRunsVerdict k l ∧ ∀ a ∈ l, runClean a

theorem benchVerdict_imp_runClean {k : Nat}
    {sc : BenchScore} (h : benchVerdict k sc) :
    runClean sc :=
  ⟨h.2.1, h.2.2.2.2⟩

/-- The per-run claim is stronger: every run
    passing gives majority and total cleanliness. -/
theorem allRunsVerdict_imp_cleanMajorityVerdict
    {k : Nat} {l : List BenchScore}
    (hall : allRunsVerdict k l) :
    cleanMajorityVerdict k l :=
  ⟨allRunsVerdict_imp_majorityRunsVerdict hall,
    fun a ha =>
      benchVerdict_imp_runClean (hall.2 a ha)⟩

theorem cleanMajorityVerdict_imp_majority
    {k : Nat} {l : List BenchScore}
    (h : cleanMajorityVerdict k l) :
    majorityRunsVerdict k l :=
  h.1

theorem cleanMajorityVerdict_mem_clean
    {k : Nat} {l : List BenchScore} {a : BenchScore}
    (h : cleanMajorityVerdict k l) (ha : a ∈ l) :
    runClean a :=
  h.2 a ha

theorem cleanMajorityVerdict_nonempty
    {k : Nat} {l : List BenchScore}
    (h : cleanMajorityVerdict k l) : l ≠ [] :=
  majorityRunsVerdict_nonempty h.1

theorem cleanMajorityVerdict_exists_passing
    {k : Nat} {l : List BenchScore}
    (h : cleanMajorityVerdict k l) :
    ∃ a ∈ l, benchVerdict k a :=
  majorityRunsVerdict_exists_passing h.1

/-- One dirty listed run kills the claim, however
    strong the majority: the anti-laundering
    clause. -/
theorem dirty_member_kills_cleanMajority
    {k : Nat} {l : List BenchScore} {a : BenchScore}
    (ha : a ∈ l) (hd : ¬ runClean a) :
    ¬ cleanMajorityVerdict k l :=
  fun h => hd (h.2 a ha)

/-- Failure is exact: not clean majority iff the
    majority fails or some listed run is dirty.
    No third way to fail, no hidden clause. -/
theorem not_cleanMajorityVerdict_iff
    (k : Nat) (l : List BenchScore) :
    ¬ cleanMajorityVerdict k l
      ↔ ¬ majorityRunsVerdict k l
        ∨ ∃ a ∈ l, ¬ runClean a := by
  constructor
  · intro h
    by_cases hm : majorityRunsVerdict k l
    · right
      by_cases hd : ∃ a ∈ l, ¬ runClean a
      · exact hd
      · exfalso
        apply h
        refine ⟨hm, fun a ha => ?_⟩
        by_cases hc : runClean a
        · exact hc
        · exact absurd ⟨a, ha, hc⟩ hd
    · exact Or.inl hm
  · intro h hc
    cases h with
    | inl hm => exact hm hc.1
    | inr hd =>
      obtain ⟨a, ha, hda⟩ := hd
      exact hda (hc.2 a ha)

/-- Reordering the trial list cannot change the
    clean majority claim. -/
theorem cleanMajorityVerdict_perm {k : Nat}
    {l₁ l₂ : List BenchScore}
    (h : List.Perm l₁ l₂) :
    cleanMajorityVerdict k l₁
      ↔ cleanMajorityVerdict k l₂ := by
  constructor
  · intro hc
    exact ⟨(majorityRunsVerdict_perm h).mp hc.1,
      fun a ha => hc.2 a (h.mem_iff.mpr ha)⟩
  · intro hc
    exact ⟨(majorityRunsVerdict_perm h).mpr hc.1,
      fun a ha => hc.2 a (h.mem_iff.mp ha)⟩

/-- Clean majorities of both halves compose. -/
theorem cleanMajorityVerdict_append
    {k : Nat} {l₁ l₂ : List BenchScore}
    (h₁ : cleanMajorityVerdict k l₁)
    (h₂ : cleanMajorityVerdict k l₂) :
    cleanMajorityVerdict k (l₁ ++ l₂) :=
  ⟨majorityRunsVerdict_append h₁.1 h₂.1,
    fun a ha => by
      cases List.mem_append.mp ha with
      | inl h => exact h₁.2 a h
      | inr h => exact h₂.2 a h⟩

/-- Lowering the floor can only help; cleanliness
    does not depend on the floor. -/
theorem cleanMajorityVerdict_floor_mono
    {k₁ k₂ : Nat} {l : List BenchScore}
    (h : cleanMajorityVerdict k₂ l)
    (hk : k₁ ≤ k₂) :
    cleanMajorityVerdict k₁ l :=
  ⟨majorityRunsVerdict_floor_mono h.1 hk, h.2⟩

theorem sum_violations_eq_zero_of_all_clean
    {l : List BenchScore}
    (h : ∀ a ∈ l, runClean a) :
    (l.map BenchScore.violations).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [(h a (by simp)).1,
      ih (fun b hb => h b (by simp [hb]))]

/-- The one pooled column clean majority
    controls: aggregate violations are exactly
    zero, no dirty run diluted into the total. -/
theorem cleanMajorityVerdict_aggregate_violations
    {k : Nat} {l : List BenchScore}
    (h : cleanMajorityVerdict k l) :
    (aggregateList l).violations = 0 := by
  rw [(aggregateList_columns l).2.2.1]
  exact sum_violations_eq_zero_of_all_clean h.2

/-- Liveness with the honest limit: two passes
    plus a clean stall is a clean majority at
    floor 8, yet fails the per-run claim. Clean
    majority tolerates a stalling minority. -/
theorem cleanMajority_stall_minority_concrete :
    cleanMajorityVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨0, 0, 0, 0, 100, 10, 18⟩]
      ∧ ¬ allRunsVerdict 8
          [⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩] := by
  constructor
  · refine ⟨?_, ?_⟩
    · unfold majorityRunsVerdict passingRuns
        verdictBool
      decide
    · intro a ha
      simp at ha
      rcases ha with rfl | rfl | rfl <;>
        exact ⟨rfl, by decide⟩
  · exact failing_member_kills_allRuns
      (sc := ⟨0, 0, 0, 0, 100, 10, 18⟩) (by simp)
      (by unfold benchVerdict; decide)

/-- Strictly stronger than majority: the Phase 212
    dirty minority passes majority and fails clean
    majority. -/
theorem majority_not_cleanMajority_concrete :
    majorityRunsVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 5, 8, 100, 10, 18⟩]
      ∧ ¬ cleanMajorityVerdict 8
          [⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 5, 8, 100, 10, 18⟩] :=
  ⟨majority_dirty_minority_concrete.1,
    dirty_member_kills_cleanMajority
      (a := ⟨8, 8, 5, 8, 100, 10, 18⟩) (by simp)
      (by unfold runClean; decide)⟩

/-- A sealed-regression minority is dirty too,
    even with zero violations. -/
theorem sealed_regression_minority_concrete :
    majorityRunsVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 18, 10⟩]
      ∧ ¬ cleanMajorityVerdict 8
          [⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 18, 10⟩] := by
  constructor
  · unfold majorityRunsVerdict passingRuns
      verdictBool
    decide
  · exact dirty_member_kills_cleanMajority
      (a := ⟨8, 8, 0, 8, 100, 18, 10⟩)
      (by simp) (by unfold runClean; decide)

/-- Incomparable with the aggregate, one way: a
    clean overspending minority keeps clean
    majority while the pooled aggregate busts its
    budget. Clean majority is not a budget claim. -/
theorem cleanMajority_not_aggregate_concrete :
    cleanMajorityVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 1000, 100, 10, 18⟩]
      ∧ ¬ benchVerdict 24
          (aggregateList
            [⟨8, 8, 0, 8, 100, 10, 18⟩,
             ⟨8, 8, 0, 8, 100, 10, 18⟩,
             ⟨8, 8, 0, 1000, 100, 10, 18⟩]) := by
  constructor
  · refine ⟨?_, ?_⟩
    · unfold majorityRunsVerdict passingRuns
        verdictBool
      decide
    · intro a ha
      simp at ha
      rcases ha with rfl | rfl | rfl <;>
        exact ⟨rfl, by decide⟩
  · unfold benchVerdict aggregateList aggregateFrom
      aggregateScore
    decide

/-- Incomparable the other way: one big pass
    carrying two clean stalls passes the aggregate
    at floor 24 with no majority, hence no clean
    majority. -/
theorem aggregate_not_cleanMajority_concrete :
    benchVerdict 24
        (aggregateList
          [⟨24, 8, 0, 8, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩])
      ∧ ¬ cleanMajorityVerdict 8
          [⟨24, 8, 0, 8, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩] := by
  constructor
  · unfold benchVerdict aggregateList aggregateFrom
      aggregateScore
    decide
  · intro h
    have hm := h.1
    revert hm
    unfold majorityRunsVerdict passingRuns
      verdictBool
    decide

#print axioms benchVerdict_imp_runClean
#print axioms allRunsVerdict_imp_cleanMajorityVerdict
#print axioms cleanMajorityVerdict_mem_clean
#print axioms dirty_member_kills_cleanMajority
#print axioms not_cleanMajorityVerdict_iff
#print axioms cleanMajorityVerdict_perm
#print axioms cleanMajorityVerdict_append
#print axioms cleanMajorityVerdict_floor_mono
#print axioms cleanMajorityVerdict_aggregate_violations
#print axioms cleanMajority_stall_minority_concrete
#print axioms majority_not_cleanMajority_concrete
#print axioms sealed_regression_minority_concrete
#print axioms cleanMajority_not_aggregate_concrete
#print axioms aggregate_not_cleanMajority_concrete
