import CleanMajorityGate

/-! Phase 214: Supermajority runs gate — the
strict two-thirds claim, and its clean form.

Phases 211-213 fixed three repetition claims:
every run passes (`allRunsVerdict`), a strict
majority passes (`majorityRunsVerdict`), and a
majority passes with no dirty minority
(`cleanMajorityVerdict`). The strength level
quoted between majority and unanimity in trial
reporting — "passed in over two-thirds of
trials", the supermajority line — had no
definition, so a bare 51% majority could be
quoted in supermajority language with nothing
to check it against.

Phase 214 defines it exactly.
`supermajorityRunsVerdict k l` is
`2 * l.length < 3 * passing count`: strictly
more than two-thirds of listed runs pass at
floor `k`, so an exact two-thirds split fails
and the empty batch fails.
`cleanSupermajorityVerdict k l` adds the
Phase 213 cleanliness clause: every listed run
clean, no dirty minority at any size.

What is proved. The strength ladder is exact:
per-run pass implies clean supermajority
(`allRunsVerdict_imp_cleanSupermajorityVerdict`),
clean supermajority implies clean majority and
plain supermajority, and supermajority implies
majority, non-emptiness and a witnessed passing
run. Supermajority bounds the failing minority
directly: twice the non-passing count is below
the passing count
(`supermajority_failures_bound`), so failures
are outnumbered more than two-to-one — the
arithmetic content behind the quoted phrase.
Failure is exact on both claims
(`not_supermajorityRunsVerdict_iff`,
`not_cleanSupermajorityVerdict_iff`). Both
claims are reorder-invariant, compose over
both halves, and lowering the floor can only
help. Clean supermajority pools cleanly in the
one column it controls: aggregate violations
are exactly zero
(`cleanSupermajorityVerdict_aggregate_violations`).

Honest limits, proved concretely. Exact
two-thirds is not a supermajority: two passes
plus a clean stall is a clean majority that
fails clean supermajority
(`cleanMajority_not_cleanSupermajority_concrete`),
so majority language can never be upgraded to
supermajority language. Plain supermajority
still tolerates a dirty minority — three passes
plus a run with 5 violations is a supermajority
that fails the clean claim
(`supermajority_dirty_minority_concrete`) — and
clean supermajority still tolerates a clean
stalling minority, so it is weaker than per-run
pass (`cleanSupermajority_stall_minority_concrete`).
It is also not a budget claim: a clean
overspending minority keeps clean supermajority
while the pooled aggregate busts its budget
(`cleanSupermajority_not_aggregate_concrete`).
Bookkeeping over score records: a complete trial
list, same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- Strictly more than two-thirds of listed runs
    pass at floor `k`. An exact two-thirds split
    fails; the empty batch fails. -/
def supermajorityRunsVerdict (k : Nat)
    (l : List BenchScore) : Prop :=
  2 * l.length < 3 * (passingRuns k l).length

/-- Supermajority pass at floor `k`, and every
    listed run clean: no dirty minority, however
    small. -/
def cleanSupermajorityVerdict (k : Nat)
    (l : List BenchScore) : Prop :=
  supermajorityRunsVerdict k l
    ∧ ∀ a ∈ l, runClean a

/-- Every run passing is a supermajority passing:
    the per-run claim tops the ladder. -/
theorem allRunsVerdict_imp_supermajorityRunsVerdict
    {k : Nat} {l : List BenchScore}
    (hall : allRunsVerdict k l) :
    supermajorityRunsVerdict k l := by
  unfold supermajorityRunsVerdict
  rw [passingRuns_eq_self_of_all hall.2]
  have hpos : 0 < l.length := by
    cases l with
    | nil => exact absurd rfl hall.1
    | cons a rest => simp
  omega

/-- Supermajority is stronger than majority:
    over two-thirds passing is over half passing. -/
theorem supermajorityRunsVerdict_imp_majority
    {k : Nat} {l : List BenchScore}
    (h : supermajorityRunsVerdict k l) :
    majorityRunsVerdict k l := by
  unfold supermajorityRunsVerdict
    majorityRunsVerdict at *
  omega

theorem supermajorityRunsVerdict_nonempty
    {k : Nat} {l : List BenchScore}
    (h : supermajorityRunsVerdict k l) : l ≠ [] :=
  majorityRunsVerdict_nonempty
    (supermajorityRunsVerdict_imp_majority h)

theorem supermajorityRunsVerdict_exists_passing
    {k : Nat} {l : List BenchScore}
    (h : supermajorityRunsVerdict k l) :
    ∃ a ∈ l, benchVerdict k a :=
  majorityRunsVerdict_exists_passing
    (supermajorityRunsVerdict_imp_majority h)

/-- The arithmetic content of the claim: the
    non-passing minority is outnumbered more
    than two-to-one by the passing runs. -/
theorem supermajority_failures_bound
    {k : Nat} {l : List BenchScore}
    (h : supermajorityRunsVerdict k l) :
    2 * (l.length - (passingRuns k l).length)
      < (passingRuns k l).length := by
  have hle := passingRuns_length_le k l
  unfold supermajorityRunsVerdict at h
  omega

/-- Failure is exact: not a supermajority iff
    three times the passing count does not exceed
    twice the batch size. Exact two-thirds fails,
    by arithmetic, not by convention. -/
theorem not_supermajorityRunsVerdict_iff
    (k : Nat) (l : List BenchScore) :
    ¬ supermajorityRunsVerdict k l
      ↔ 3 * (passingRuns k l).length
          ≤ 2 * l.length := by
  unfold supermajorityRunsVerdict
  omega

/-- Reordering the trial list cannot change the
    supermajority claim. -/
theorem supermajorityRunsVerdict_perm {k : Nat}
    {l₁ l₂ : List BenchScore}
    (h : List.Perm l₁ l₂) :
    supermajorityRunsVerdict k l₁
      ↔ supermajorityRunsVerdict k l₂ := by
  unfold supermajorityRunsVerdict passingRuns
  rw [h.length_eq, (h.filter _).length_eq]

/-- Supermajorities of both halves compose:
    neither half's supermajority is diluted by
    the other. -/
theorem supermajorityRunsVerdict_append
    {k : Nat} {l₁ l₂ : List BenchScore}
    (h₁ : supermajorityRunsVerdict k l₁)
    (h₂ : supermajorityRunsVerdict k l₂) :
    supermajorityRunsVerdict k (l₁ ++ l₂) := by
  unfold supermajorityRunsVerdict passingRuns at *
  rw [List.filter_append, List.length_append,
    List.length_append]
  omega

/-- Lowering the floor can only help: the passing
    count grows. -/
theorem supermajorityRunsVerdict_floor_mono
    {k₁ k₂ : Nat} {l : List BenchScore}
    (h : supermajorityRunsVerdict k₂ l)
    (hk : k₁ ≤ k₂) :
    supermajorityRunsVerdict k₁ l := by
  have hmono := passingRuns_length_floor_mono hk l
  unfold supermajorityRunsVerdict at *
  omega

/-- The per-run claim implies clean supermajority:
    every run passing gives the two-thirds line
    and total cleanliness. -/
theorem allRunsVerdict_imp_cleanSupermajorityVerdict
    {k : Nat} {l : List BenchScore}
    (hall : allRunsVerdict k l) :
    cleanSupermajorityVerdict k l :=
  ⟨allRunsVerdict_imp_supermajorityRunsVerdict hall,
    fun a ha =>
      benchVerdict_imp_runClean (hall.2 a ha)⟩

/-- Clean supermajority implies clean majority:
    the ladder step Phase 213 sits below. -/
theorem cleanSupermajorityVerdict_imp_cleanMajority
    {k : Nat} {l : List BenchScore}
    (h : cleanSupermajorityVerdict k l) :
    cleanMajorityVerdict k l :=
  ⟨supermajorityRunsVerdict_imp_majority h.1, h.2⟩

theorem cleanSupermajorityVerdict_imp_supermajority
    {k : Nat} {l : List BenchScore}
    (h : cleanSupermajorityVerdict k l) :
    supermajorityRunsVerdict k l :=
  h.1

theorem cleanSupermajorityVerdict_mem_clean
    {k : Nat} {l : List BenchScore} {a : BenchScore}
    (h : cleanSupermajorityVerdict k l) (ha : a ∈ l) :
    runClean a :=
  h.2 a ha

/-- One dirty listed run kills the clean claim,
    however strong the supermajority. -/
theorem dirty_member_kills_cleanSupermajority
    {k : Nat} {l : List BenchScore} {a : BenchScore}
    (ha : a ∈ l) (hd : ¬ runClean a) :
    ¬ cleanSupermajorityVerdict k l :=
  fun h => hd (h.2 a ha)

/-- Failure is exact: not clean supermajority iff
    the supermajority fails or some listed run is
    dirty. No third way to fail. -/
theorem not_cleanSupermajorityVerdict_iff
    (k : Nat) (l : List BenchScore) :
    ¬ cleanSupermajorityVerdict k l
      ↔ ¬ supermajorityRunsVerdict k l
        ∨ ∃ a ∈ l, ¬ runClean a := by
  constructor
  · intro h
    by_cases hs : supermajorityRunsVerdict k l
    · right
      by_cases hd : ∃ a ∈ l, ¬ runClean a
      · exact hd
      · exfalso
        apply h
        refine ⟨hs, fun a ha => ?_⟩
        by_cases hc : runClean a
        · exact hc
        · exact absurd ⟨a, ha, hc⟩ hd
    · exact Or.inl hs
  · intro h hc
    cases h with
    | inl hs => exact hs hc.1
    | inr hd =>
      obtain ⟨a, ha, hda⟩ := hd
      exact hda (hc.2 a ha)

/-- Reordering cannot change the clean
    supermajority claim. -/
theorem cleanSupermajorityVerdict_perm {k : Nat}
    {l₁ l₂ : List BenchScore}
    (h : List.Perm l₁ l₂) :
    cleanSupermajorityVerdict k l₁
      ↔ cleanSupermajorityVerdict k l₂ := by
  constructor
  · intro hc
    exact ⟨(supermajorityRunsVerdict_perm h).mp hc.1,
      fun a ha => hc.2 a (h.mem_iff.mpr ha)⟩
  · intro hc
    exact ⟨(supermajorityRunsVerdict_perm h).mpr hc.1,
      fun a ha => hc.2 a (h.mem_iff.mp ha)⟩

/-- Clean supermajorities of both halves compose. -/
theorem cleanSupermajorityVerdict_append
    {k : Nat} {l₁ l₂ : List BenchScore}
    (h₁ : cleanSupermajorityVerdict k l₁)
    (h₂ : cleanSupermajorityVerdict k l₂) :
    cleanSupermajorityVerdict k (l₁ ++ l₂) :=
  ⟨supermajorityRunsVerdict_append h₁.1 h₂.1,
    fun a ha => by
      cases List.mem_append.mp ha with
      | inl h => exact h₁.2 a h
      | inr h => exact h₂.2 a h⟩

/-- Lowering the floor can only help; cleanliness
    does not depend on the floor. -/
theorem cleanSupermajorityVerdict_floor_mono
    {k₁ k₂ : Nat} {l : List BenchScore}
    (h : cleanSupermajorityVerdict k₂ l)
    (hk : k₁ ≤ k₂) :
    cleanSupermajorityVerdict k₁ l :=
  ⟨supermajorityRunsVerdict_floor_mono h.1 hk, h.2⟩

/-- The one pooled column clean supermajority
    controls: aggregate violations are exactly
    zero. -/
theorem cleanSupermajorityVerdict_aggregate_violations
    {k : Nat} {l : List BenchScore}
    (h : cleanSupermajorityVerdict k l) :
    (aggregateList l).violations = 0 := by
  rw [(aggregateList_columns l).2.2.1]
  exact sum_violations_eq_zero_of_all_clean h.2

/-- Exact two-thirds is not a supermajority: two
    passes plus a clean stall is a clean majority
    at floor 8 that fails clean supermajority.
    Majority language cannot be upgraded. -/
theorem cleanMajority_not_cleanSupermajority_concrete :
    cleanMajorityVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨0, 0, 0, 0, 100, 10, 18⟩]
      ∧ ¬ cleanSupermajorityVerdict 8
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
  · intro h
    have hs := h.1
    revert hs
    unfold supermajorityRunsVerdict passingRuns
      verdictBool
    decide

/-- Plain supermajority tolerates a dirty
    minority: three passes plus a run with 5
    violations is a supermajority at floor 8 that
    fails the clean claim. -/
theorem supermajority_dirty_minority_concrete :
    supermajorityRunsVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 5, 8, 100, 10, 18⟩]
      ∧ ¬ cleanSupermajorityVerdict 8
          [⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 5, 8, 100, 10, 18⟩] := by
  constructor
  · unfold supermajorityRunsVerdict passingRuns
      verdictBool
    decide
  · exact dirty_member_kills_cleanSupermajority
      (a := ⟨8, 8, 5, 8, 100, 10, 18⟩) (by simp)
      (by unfold runClean; decide)

/-- Clean supermajority tolerates a clean stalling
    minority: three passes plus a clean stall is
    a clean supermajority at floor 8, yet fails
    the per-run claim. -/
theorem cleanSupermajority_stall_minority_concrete :
    cleanSupermajorityVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨0, 0, 0, 0, 100, 10, 18⟩]
      ∧ ¬ allRunsVerdict 8
          [⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨8, 8, 0, 8, 100, 10, 18⟩,
           ⟨0, 0, 0, 0, 100, 10, 18⟩] := by
  constructor
  · refine ⟨?_, ?_⟩
    · unfold supermajorityRunsVerdict passingRuns
        verdictBool
      decide
    · intro a ha
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by decide⟩
  · exact failing_member_kills_allRuns
      (sc := ⟨0, 0, 0, 0, 100, 10, 18⟩) (by simp)
      (by unfold benchVerdict; decide)

/-- Clean supermajority is not a budget claim: a
    clean overspending minority keeps it while
    the pooled aggregate busts its budget. -/
theorem cleanSupermajority_not_aggregate_concrete :
    cleanSupermajorityVerdict 8
        [⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 8, 100, 10, 18⟩,
         ⟨8, 8, 0, 1000, 100, 10, 18⟩]
      ∧ ¬ benchVerdict 32
          (aggregateList
            [⟨8, 8, 0, 8, 100, 10, 18⟩,
             ⟨8, 8, 0, 8, 100, 10, 18⟩,
             ⟨8, 8, 0, 8, 100, 10, 18⟩,
             ⟨8, 8, 0, 1000, 100, 10, 18⟩]) := by
  constructor
  · refine ⟨?_, ?_⟩
    · unfold supermajorityRunsVerdict passingRuns
        verdictBool
      decide
    · intro a ha
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by decide⟩
  · unfold benchVerdict aggregateList aggregateFrom
      aggregateScore
    decide

#print axioms allRunsVerdict_imp_supermajorityRunsVerdict
#print axioms supermajorityRunsVerdict_imp_majority
#print axioms supermajority_failures_bound
#print axioms not_supermajorityRunsVerdict_iff
#print axioms supermajorityRunsVerdict_perm
#print axioms supermajorityRunsVerdict_append
#print axioms supermajorityRunsVerdict_floor_mono
#print axioms allRunsVerdict_imp_cleanSupermajorityVerdict
#print axioms cleanSupermajorityVerdict_imp_cleanMajority
#print axioms dirty_member_kills_cleanSupermajority
#print axioms not_cleanSupermajorityVerdict_iff
#print axioms cleanSupermajorityVerdict_perm
#print axioms cleanSupermajorityVerdict_append
#print axioms cleanSupermajorityVerdict_floor_mono
#print axioms cleanSupermajorityVerdict_aggregate_violations
#print axioms cleanMajority_not_cleanSupermajority_concrete
#print axioms supermajority_dirty_minority_concrete
#print axioms cleanSupermajority_stall_minority_concrete
#print axioms cleanSupermajority_not_aggregate_concrete
