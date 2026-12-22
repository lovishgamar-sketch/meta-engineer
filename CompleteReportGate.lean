import HeterogeneousPoolGate

/-! Phase 222: Complete report gate — a reported
subset is not the complete run.

Phases 219-221 pooled listed batches honestly, but
every one of them carried the same TCB sentence:
that the batch list is complete. Phase 222 makes
that sentence a definition instead of prose. A
`CompleteReport reported omitted complete` says the
complete run is exactly the reported trials followed
by the omitted trials — nothing else ran, in this
accounting. The definition cannot prove that a real
run had no other trials; that stays benchmark TCB.
What it does prove is the bookkeeping once the split
is declared.

With no omission, the reported claim and the
complete claim are the same claim
(`pairedFraction_complete_iff_reported_of_no_omission`).
If both parts meet the same fraction and share no
accepted task, the complete run meets it
(`pairedFraction_complete_of_parts`, strict likewise
`pairedStrict_complete_of_parts`), so an omitted
part that also passes cannot hurt the headline.
Hygiene splits back out of a complete claim
(`pairedFraction_complete_hygiene_parts`): a dirty
or reusing omitted part cannot hide behind a clean
reported part. Denominator accounting is exact
(`completeReport_length`, and
`completeReport_reported_length_lt` when anything
was omitted): omitting trials always shrinks the
denominator the fraction is quoted over.

Honest limit, proved concretely: omission can
inflate. One winning trial reported alone meets
at-least 100%, while the complete run — that trial
plus one omitted clean stall — meets at-least
one-half but not 100%
(`omission_can_inflate_concrete`). So a reported
claim alone, with a non-empty omitted part, implies
nothing about the complete claim at the same
fraction; the omitted part must be judged too.
That the declared split really is every trial run,
same sealed tasks per pairing, one honest spend
unit, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- A declared split of a complete run into the
    reported trials and the omitted trials. This is
    accounting, not evidence: that a real run had
    no trials outside the split remains TCB. -/
def CompleteReport (reported omitted complete :
    List Trial) : Prop :=
  complete = reported ++ omitted

/-- Denominator accounting is exact: the complete
    denominator is the reported denominator plus
    the omitted denominator. -/
theorem completeReport_length
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete) :
    complete.length
      = reported.length + omitted.length := by
  rw [h, List.length_append]

/-- Omitting anything strictly shrinks the
    denominator a reported fraction is quoted over,
    compared with the complete run. -/
theorem completeReport_reported_length_lt
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete)
    (homitted : omitted ≠ []) :
    reported.length < complete.length := by
  rw [completeReport_length h]
  have : 0 < omitted.length := by
    cases omitted with
    | nil => exact absurd rfl homitted
    | cons _ _ => simp
  omega

/-- With no omission, reported and complete are
    the same claim, in both directions. -/
theorem pairedFraction_complete_iff_reported_of_no_omission
    {p q k : Nat} {tuning heldout : List Nat}
    {reported complete : List Trial}
    (h : CompleteReport reported [] complete) :
    pairedFractionVerdict p q k tuning heldout
        complete
      ↔ pairedFractionVerdict p q k tuning heldout
          reported := by
  rw [h]
  simp

/-- If the reported part and the omitted part both
    meet the same at-least fraction and share no
    accepted task, the complete run meets it: a
    passing omitted part cannot hurt the headline,
    and need not be hidden. -/
theorem pairedFraction_complete_of_parts
    {p q k : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete)
    (hrep : pairedFractionVerdict p q k tuning
      heldout reported)
    (homit : pairedFractionVerdict p q k tuning
      heldout omitted)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks) :
    pairedFractionVerdict p q k tuning heldout
      complete := by
  rw [h]
  exact pairedFraction_pool hrep homit hcross

/-- Strict version: both parts strictly over the
    fraction, no accepted task shared, pool to a
    strict complete claim. -/
theorem pairedStrict_complete_of_parts
    {p q k : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete)
    (hrep : pairedStrictFractionVerdict p q k tuning
      heldout reported)
    (homit : pairedStrictFractionVerdict p q k tuning
      heldout omitted)
    (hcross : ∀ x ∈ reported.flatMap
        Trial.acceptedTasks,
      x ∉ omitted.flatMap Trial.acceptedTasks) :
    pairedStrictFractionVerdict p q k tuning heldout
      complete := by
  rw [h]
  exact pairedStrictFraction_pool hrep homit hcross

/-- Hygiene splits back out of a complete claim:
    both parts are duplicate-free and clean and
    share no accepted task, so a dirty or reusing
    omitted part cannot hide behind a clean
    reported part. -/
theorem pairedFraction_complete_hygiene_parts
    {p q k : Nat} {tuning heldout : List Nat}
    {reported omitted complete : List Trial}
    (h : CompleteReport reported omitted complete)
    (hcomplete : pairedFractionVerdict p q k tuning
      heldout complete) :
    (reported.flatMap Trial.acceptedTasks).Nodup
    ∧ (omitted.flatMap Trial.acceptedTasks).Nodup
    ∧ (∀ x ∈ reported.flatMap Trial.acceptedTasks,
        x ∉ omitted.flatMap Trial.acceptedTasks)
    ∧ (∀ tr ∈ reported, runClean tr.system)
    ∧ ∀ tr ∈ omitted, runClean tr.system := by
  rw [h] at hcomplete
  exact pairedFraction_pool_hygiene_parts hcomplete

/-- Honest limit, concretely: omission can
    inflate. The reported winning trial alone
    meets at-least 100%; the complete run, with
    one omitted clean stall restored, meets
    at-least one-half but not 100%. A reported
    claim with a non-empty omitted part therefore
    implies nothing about the complete claim at
    the same fraction. -/
theorem omission_can_inflate_concrete :
    ∃ reported omitted : List Trial,
      omitted ≠ []
      ∧ pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] reported
      ∧ pairedFractionVerdict 1 2 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (reported ++ omitted)
      ∧ ¬ pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (reported ++ omitted) := by
  refine ⟨[⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩],
    [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
        ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩],
    by simp, ?_, ?_, ?_⟩
  · exact paired_imp_pairedFraction (Nat.le_refl 1)
      paired_not_pairedStrict11_concrete.1
  · have h := hetero_pool_not_upgrade_concrete.1
    simpa [poolTrials] using h
  · have h := hetero_pool_not_upgrade_concrete.2
    simpa [poolTrials] using h

#print axioms completeReport_length
#print axioms completeReport_reported_length_lt
#print axioms pairedFraction_complete_iff_reported_of_no_omission
#print axioms pairedFraction_complete_of_parts
#print axioms pairedStrict_complete_of_parts
#print axioms pairedFraction_complete_hygiene_parts
#print axioms omission_can_inflate_concrete
