import PerRunVerdictGate

/-! Phase 212: Majority runs gate — the claim
between "every run passed" and the aggregate.

Phase 129/211 judge a batch by `allRunsVerdict`:
EVERY listed run passes on its own record. Phases
208-210 judge the pooled totals. Real repetition
claims are often neither: "the system passed in a
majority of trials" (pass@k-style reporting,
median-of-runs, quorum acceptance). Until now that
middle claim had no definition here, so it could be
quoted with no proved relationship to either
neighbour — in particular, a majority claim sounds
like cleanliness but is not: a dirty minority is
exactly what a majority tolerates.

Phase 212 defines it exactly. `passingRuns k l` is
the sublist of runs passing the Phase 124 verdict
at floor `k` (via the computable `verdictBool`,
proved equivalent to `benchVerdict`).
`majorityRunsVerdict k l` is a STRICT majority:
`l.length < 2 * (passingRuns k l).length`, so a
tie is not a majority and the empty batch fails.
`quorumRunsVerdict m k l` generalises: at least
`m ≥ 1` passing runs.

What is proved. Membership in `passingRuns` is
exactly listed-and-passing
(`mem_passingRuns`), and the passing sublist itself
satisfies the per-run claim iff it is non-empty
(`allRunsVerdict_passingRuns_iff`). The chain of
strength is exact in the useful direction:
`allRunsVerdict` implies majority
(`allRunsVerdict_imp_majorityRunsVerdict`), majority
implies a quorum of any size up to the passing
count and in particular a passing run exists
(`majorityRunsVerdict_imp_quorum`,
`majorityRunsVerdict_exists_passing`), and majority
forces a non-empty batch
(`majorityRunsVerdict_nonempty`). Failure is exact:
not majority iff twice the passing count does not
exceed the batch size
(`not_majorityRunsVerdict_iff`). The claim is
reorder-invariant (`majorityRunsVerdict_perm`),
majorities of both halves compose to a majority of
the whole (`majorityRunsVerdict_append`), lowering
the floor can only help
(`majorityRunsVerdict_floor_mono`), and raising the
quorum can only hurt (`quorumRunsVerdict_mono`).

Honest limits, proved concretely. Majority does
NOT imply per-run pass and does NOT imply aggregate
pass: two clean passing runs plus one run with 5
violations is a majority pass at floor 8 while
failing `allRunsVerdict` and failing every
aggregate verdict (the violation pools)
(`majority_dirty_minority_concrete`). A tie is not
a majority: one pass, one stall fails
(`tie_not_majority_concrete`). And majority of the
whole does not imply majority of each half: a
strong first half can carry a failing second half
(`majority_append_not_each_concrete`) — splitting a
majority claim after the fact can launder a weak
segment, so segment majorities must be claimed
separately or not at all. A majority claim must
therefore always be quoted as a majority claim,
never upgraded to "the runs passed" or "the
aggregate passed". Bookkeeping over score records:
a complete trial list, same sealed tasks, one
honest spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost,
margin, or superiority claim is made. -/

/-- Computable form of the Phase 124 verdict, so
    passing runs can be filtered. Proved equivalent
    below; the Bool is bookkeeping, not a second
    definition of passing. -/
def verdictBool (k : Nat) (sc : BenchScore) : Bool :=
  decide (k ≤ sc.accepted)
    && decide (sc.violations = 0)
    && decide (sc.spent ≤ sc.budget)
    && decide (sc.attempts ≤ sc.budget)
    && decide (sc.sealedStart ≤ sc.sealedFinal)

theorem verdictBool_iff (k : Nat) (sc : BenchScore) :
    verdictBool k sc = true ↔ benchVerdict k sc := by
  simp only [verdictBool, benchVerdict, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2,
      h.1.2, h.2⟩,
    fun h => ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩,
      h.2.2.2.1⟩, h.2.2.2.2⟩⟩

/-- The sublist of listed runs passing at floor
    `k`, in listed order. -/
def passingRuns (k : Nat)
    (l : List BenchScore) : List BenchScore :=
  l.filter (verdictBool k)

theorem mem_passingRuns {k : Nat}
    {l : List BenchScore} {a : BenchScore} :
    a ∈ passingRuns k l
      ↔ a ∈ l ∧ benchVerdict k a := by
  simp [passingRuns, verdictBool_iff]

theorem passingRuns_length_le (k : Nat)
    (l : List BenchScore) :
    (passingRuns k l).length ≤ l.length :=
  List.length_filter_le _ _

/-- Strict majority of listed runs pass at floor
    `k`. A tie is not a majority; the empty batch
    is not a majority. -/
def majorityRunsVerdict (k : Nat)
    (l : List BenchScore) : Prop :=
  l.length < 2 * (passingRuns k l).length

/-- At least `m ≥ 1` listed runs pass at floor
    `k`. Majority is the special case where `m`
    exceeds half the batch. -/
def quorumRunsVerdict (m k : Nat)
    (l : List BenchScore) : Prop :=
  0 < m ∧ m ≤ (passingRuns k l).length

/-- The passing sublist itself passes per-run iff
    somebody passed: filtering cannot manufacture a
    failing member. -/
theorem allRunsVerdict_passingRuns_iff
    (k : Nat) (l : List BenchScore) :
    allRunsVerdict k (passingRuns k l)
      ↔ passingRuns k l ≠ [] := by
  constructor
  · intro h
    exact h.1
  · intro hne
    exact ⟨hne, fun a ha =>
      (mem_passingRuns.mp ha).2⟩

/-- Every run passing is a majority passing: the
    per-run claim is strictly stronger. -/
theorem passingRuns_eq_self_of_all {k : Nat}
    {l : List BenchScore}
    (h : ∀ a ∈ l, benchVerdict k a) :
    passingRuns k l = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : verdictBool k a = true :=
      (verdictBool_iff k a).mpr (h a (by simp))
    have hrest := ih (fun b hb => h b (by simp [hb]))
    unfold passingRuns at hrest ⊢
    simp [ha, hrest]

theorem allRunsVerdict_imp_majorityRunsVerdict
    {k : Nat} {l : List BenchScore}
    (hall : allRunsVerdict k l) :
    majorityRunsVerdict k l := by
  unfold majorityRunsVerdict
  rw [passingRuns_eq_self_of_all hall.2]
  have hpos : 0 < l.length := by
    cases l with
    | nil => exact absurd rfl hall.1
    | cons a rest => simp
  omega

/-- A majority batch is non-empty: no vacuous
    majority over zero trials. -/
theorem majorityRunsVerdict_nonempty
    {k : Nat} {l : List BenchScore}
    (h : majorityRunsVerdict k l) : l ≠ [] := by
  intro he
  rw [he] at h
  simp [majorityRunsVerdict, passingRuns] at h

/-- A majority contains a passing run, and that
    run is listed: the claim is witnessed, not
    statistical vapour. -/
theorem majorityRunsVerdict_exists_passing
    {k : Nat} {l : List BenchScore}
    (h : majorityRunsVerdict k l) :
    ∃ a ∈ l, benchVerdict k a := by
  have hpos : 0 < (passingRuns k l).length := by
    unfold majorityRunsVerdict at h
    omega
  cases hp : passingRuns k l with
  | nil => simp [hp] at hpos
  | cons a rest =>
    have ha : a ∈ passingRuns k l := by
      rw [hp]; simp
    exact ⟨a, (mem_passingRuns.mp ha).1,
      (mem_passingRuns.mp ha).2⟩

/-- Majority implies any quorum up to the passing
    count. -/
theorem majorityRunsVerdict_imp_quorum
    {m k : Nat} {l : List BenchScore}
    (_h : majorityRunsVerdict k l)
    (hm : 0 < m)
    (hle : m ≤ (passingRuns k l).length) :
    quorumRunsVerdict m k l :=
  ⟨hm, hle⟩

/-- Raising the quorum can only hurt. -/
theorem quorumRunsVerdict_mono
    {m₁ m₂ k : Nat} {l : List BenchScore}
    (h : quorumRunsVerdict m₂ k l)
    (hm : 0 < m₁) (hle : m₁ ≤ m₂) :
    quorumRunsVerdict m₁ k l :=
  ⟨hm, Nat.le_trans hle h.2⟩

/-- Failure is exact: not a majority iff twice the
    passing count does not exceed the batch size.
    Ties fail, by arithmetic, not by convention. -/
theorem not_majorityRunsVerdict_iff
    (k : Nat) (l : List BenchScore) :
    ¬ majorityRunsVerdict k l
      ↔ 2 * (passingRuns k l).length ≤ l.length := by
  unfold majorityRunsVerdict
  omega

/-- Reordering the trial list cannot change the
    majority claim. -/
theorem majorityRunsVerdict_perm {k : Nat}
    {l₁ l₂ : List BenchScore}
    (h : List.Perm l₁ l₂) :
    majorityRunsVerdict k l₁
      ↔ majorityRunsVerdict k l₂ := by
  unfold majorityRunsVerdict passingRuns
  rw [h.length_eq, (h.filter _).length_eq]

/-- Majorities of both halves compose: neither
    half's majority is diluted by the other. -/
theorem majorityRunsVerdict_append
    {k : Nat} {l₁ l₂ : List BenchScore}
    (h₁ : majorityRunsVerdict k l₁)
    (h₂ : majorityRunsVerdict k l₂) :
    majorityRunsVerdict k (l₁ ++ l₂) := by
  unfold majorityRunsVerdict passingRuns at *
  rw [List.filter_append, List.length_append,
    List.length_append]
  omega

theorem passingRuns_length_floor_mono
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    (l : List BenchScore) :
    (passingRuns k₂ l).length
      ≤ (passingRuns k₁ l).length := by
  induction l with
  | nil => simp [passingRuns]
  | cons a rest ih =>
    by_cases ha : verdictBool k₂ a = true
    · have ha' : verdictBool k₁ a = true := by
        rw [verdictBool_iff] at ha ⊢
        exact ⟨Nat.le_trans hk ha.1, ha.2⟩
      unfold passingRuns at ih ⊢
      simp [ha, ha']
      omega
    · unfold passingRuns at ih ⊢
      by_cases hb : verdictBool k₁ a = true
      · simp [ha, hb]
        omega
      · simp [ha, hb]
        exact ih

/-- Lowering the floor can only help: every run
    passing at the higher floor passes at the
    lower, so the passing count grows. -/
theorem majorityRunsVerdict_floor_mono
    {k₁ k₂ : Nat} {l : List BenchScore}
    (h : majorityRunsVerdict k₂ l)
    (hk : k₁ ≤ k₂) :
    majorityRunsVerdict k₁ l := by
  have hmono := passingRuns_length_floor_mono hk l
  unfold majorityRunsVerdict at *
  omega

/-- The honest limit, concretely: two clean passes
    plus one run with 5 violations is a majority
    pass at floor 8, yet fails the per-run claim
    and fails the aggregate verdict at floor 24 —
    the dirty minority pools into the aggregate.
    Majority is not cleanliness. -/
theorem majority_dirty_minority_concrete :
    majorityRunsVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 5, 8, 100, 10, 18⟩]
      ∧ ¬ allRunsVerdict 8
          [⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 5, 8, 100, 10, 18⟩]
      ∧ ¬ benchVerdict 24
          (aggregateList
            [⟨8, 8, 0, 8, 100, 10, 18⟩,
             ⟨8, 8, 0, 8, 100, 10, 18⟩,
             ⟨8, 8, 5, 8, 100, 10, 18⟩]) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold majorityRunsVerdict passingRuns
      verdictBool
    decide
  · exact failing_member_kills_allRuns
      (sc := ⟨8, 8, 5, 8, 100, 10, 18⟩) (by simp)
      (by unfold benchVerdict; decide)
  · unfold benchVerdict aggregateList aggregateFrom
      aggregateScore
    decide

/-- A tie is not a majority: one pass, one stall
    fails the majority claim at floor 8. -/
theorem tie_not_majority_concrete :
    ¬ majorityRunsVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨0, 0, 0, 0, 100, 10, 18⟩] := by
  unfold majorityRunsVerdict passingRuns verdictBool
  decide

/-- Majority of the whole does not imply majority
    of each half: three passes carry a second half
    of two stalls. Segment majorities must be
    claimed separately or not at all. -/
theorem majority_append_not_each_concrete :
    majorityRunsVerdict 8
        ([⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨8, 8, 0, 8, 100, 10, 18⟩]
         ++ [⟨0, 0, 0, 0, 100, 10, 18⟩,
             ⟨0, 0, 0, 0, 100, 10, 18⟩])
      ∧ ¬ majorityRunsVerdict 8
          [⟨0, 0, 0, 0, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩] := by
  constructor
  · unfold majorityRunsVerdict passingRuns
      verdictBool
    decide
  · unfold majorityRunsVerdict passingRuns
      verdictBool
    decide

#print axioms verdictBool_iff
#print axioms mem_passingRuns
#print axioms allRunsVerdict_passingRuns_iff
#print axioms allRunsVerdict_imp_majorityRunsVerdict
#print axioms majorityRunsVerdict_nonempty
#print axioms majorityRunsVerdict_exists_passing
#print axioms not_majorityRunsVerdict_iff
#print axioms majorityRunsVerdict_perm
#print axioms majorityRunsVerdict_append
#print axioms majorityRunsVerdict_floor_mono
#print axioms majority_dirty_minority_concrete
#print axioms tie_not_majority_concrete
#print axioms majority_append_not_each_concrete
