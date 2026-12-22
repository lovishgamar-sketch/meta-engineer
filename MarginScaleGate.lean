import MarginAlgebraGate

/-! Phase 201: Margin scale gate — padding a record
cannot manufacture a margin.

Phases 198-200 made `exactMargin` the canonical,
sharp, composable reporting number. A reporter who
cannot beat that ceiling might instead pad the
records: replicate a trial, report the same run
`k` times over, or inflate both the accepted count
and the spend by the same factor, hoping the bigger
numbers quote a bigger factor. This phase proves
they cannot. `scaleScore k a` multiplies exactly the
two columns the margin reads — accepted and spent —
by `k`, leaving every other field untouched. For
`k > 0` the exact margin is invariant under scaling
either record or both (`exactMargin_scale_left`,
`exactMargin_scale_right`, `exactMargin_scale_both`),
the runnable checker is invariant the same way
(`marginFactorCheck_scale_left`,
`marginFactorCheck_scale_right`), and in particular
padding cannot create a positive margin where there
was none (`scale_no_positive_of_zero`) nor destroy
one that was there (`scale_positive_of_positive`).
The margin also provably reads nothing else: two
records agreeing on accepted and spent give the same
exact margin against any third record, whatever
their attempts, violations, budget, or sealed
columns say (`exactMargin_eq_of_columns_eq_left`,
`exactMargin_eq_of_columns_eq_right`) — those
columns are guarded elsewhere, but they cannot be
traded for margin here. Concretely, the Phase 200
records scaled by 10 keep exact margins 1, 3, and 7
end to end, and the checker still passes at 7 and
fails at 8 (`marginScale_concrete`).

Honest scope: bookkeeping over score records, as in
Phases 190-200. Scale invariance stops proportional
padding of the two margin columns; it does not stop
a dishonestly produced record, a cherry-picked task
set, or spend recorded in a different unit. Same
sealed tasks, one honest spend unit, faithful
counts, a real frontier baseline rather than a
strawman, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- Pad a record by a factor `k`: accepted and spent
    scale together, every other field is untouched.
    This is reporting the same run `k` times over. -/
def scaleScore (k : Nat) (a : BenchScore) : BenchScore :=
  { a with accepted := k * a.accepted,
           spent := k * a.spent }

/-- The scaled columns are what they claim to be. -/
theorem scaleScore_columns (k : Nat) (a : BenchScore) :
    (scaleScore k a).accepted = k * a.accepted
      ∧ (scaleScore k a).spent = k * a.spent :=
  ⟨rfl, rfl⟩

/-- Scaling the winner record cannot change the exact
    margin: both cross-products gain the same factor
    `k`, and integer division cancels it. -/
theorem exactMargin_scale_left
    {k : Nat} (hk : 0 < k) (a b : BenchScore) :
    exactMargin (scaleScore k a) b = exactMargin a b := by
  unfold exactMargin scaleScore
  simp only []
  have h : b.spent * (k * a.accepted)
      = k * (b.spent * a.accepted) := by ac_rfl
  have h' : k * a.spent * b.accepted
      = k * (a.spent * b.accepted) := by ac_rfl
  rw [h, h', Nat.mul_div_mul_left _ _ hk]

/-- Scaling the baseline record cannot change the
    exact margin either. -/
theorem exactMargin_scale_right
    {k : Nat} (hk : 0 < k) (a b : BenchScore) :
    exactMargin a (scaleScore k b) = exactMargin a b := by
  unfold exactMargin scaleScore
  simp only []
  have h : k * b.spent * a.accepted
      = k * (b.spent * a.accepted) := by ac_rfl
  have h' : a.spent * (k * b.accepted)
      = k * (a.spent * b.accepted) := by ac_rfl
  rw [h, h', Nat.mul_div_mul_left _ _ hk]

/-- Scaling both records, even by different factors,
    cannot change the exact margin. -/
theorem exactMargin_scale_both
    {k j : Nat} (hk : 0 < k) (hj : 0 < j)
    (a b : BenchScore) :
    exactMargin (scaleScore k a) (scaleScore j b)
      = exactMargin a b := by
  rw [exactMargin_scale_left hk,
    exactMargin_scale_right hj]

/-- The runnable checker is invariant under scaling
    the winner: padding buys no passing margin. -/
theorem marginFactorCheck_scale_left
    {k m : Nat} (hk : 0 < k) (a b : BenchScore) :
    marginFactorCheck m (scaleScore k a) b
      = marginFactorCheck m a b := by
  simp only [marginFactorCheck, decide_eq_decide]
  constructor
  · intro hle
    apply Nat.le_of_mul_le_mul_left (c := k) _ hk
    calc k * ((m + 1) * (a.spent * b.accepted))
        = (m + 1) * (k * a.spent * b.accepted) := by
          ac_rfl
      _ ≤ b.spent * (k * a.accepted) := hle
      _ = k * (b.spent * a.accepted) := by ac_rfl
  · intro hle
    calc (m + 1) * (k * a.spent * b.accepted)
        = k * ((m + 1) * (a.spent * b.accepted)) := by
          ac_rfl
      _ ≤ k * (b.spent * a.accepted) :=
          Nat.mul_le_mul_left k hle
      _ = b.spent * (k * a.accepted) := by ac_rfl

/-- The runnable checker is invariant under scaling
    the baseline too. -/
theorem marginFactorCheck_scale_right
    {k m : Nat} (hk : 0 < k) (a b : BenchScore) :
    marginFactorCheck m a (scaleScore k b)
      = marginFactorCheck m a b := by
  simp only [marginFactorCheck, decide_eq_decide]
  constructor
  · intro hle
    apply Nat.le_of_mul_le_mul_left (c := k) _ hk
    calc k * ((m + 1) * (a.spent * b.accepted))
        = (m + 1) * (a.spent * (k * b.accepted)) := by
          ac_rfl
      _ ≤ k * b.spent * a.accepted := hle
      _ = k * (b.spent * a.accepted) := by ac_rfl
  · intro hle
    calc (m + 1) * (a.spent * (k * b.accepted))
        = k * ((m + 1) * (a.spent * b.accepted)) := by
          ac_rfl
      _ ≤ k * (b.spent * a.accepted) :=
          Nat.mul_le_mul_left k hle
      _ = k * b.spent * a.accepted := by ac_rfl

/-- Padding cannot create a positive margin: if the
    exact margin was zero, every scaled version of
    either record still has exact margin zero. -/
theorem scale_no_positive_of_zero
    {k j : Nat} (hk : 0 < k) (hj : 0 < j)
    {a b : BenchScore}
    (h : exactMargin a b = 0) :
    exactMargin (scaleScore k a) (scaleScore j b) = 0 := by
  rw [exactMargin_scale_both hk hj]
  exact h

/-- Padding cannot destroy a positive margin either:
    a genuine factor survives any proportional
    replication of either record. -/
theorem scale_positive_of_positive
    {k j : Nat} (hk : 0 < k) (hj : 0 < j)
    {a b : BenchScore}
    (h : 1 ≤ exactMargin a b) :
    1 ≤ exactMargin (scaleScore k a) (scaleScore j b) := by
  rw [exactMargin_scale_both hk hj]
  exact h

/-- The margin reads only two columns: records that
    agree on accepted and spent give the same exact
    margin as winner, whatever the other columns say. -/
theorem exactMargin_eq_of_columns_eq_left
    {a a' b : BenchScore}
    (hacc : a.accepted = a'.accepted)
    (hsp : a.spent = a'.spent) :
    exactMargin a b = exactMargin a' b := by
  unfold exactMargin
  rw [hacc, hsp]

/-- The same on the baseline side. -/
theorem exactMargin_eq_of_columns_eq_right
    {a b b' : BenchScore}
    (hacc : b.accepted = b'.accepted)
    (hsp : b.spent = b'.spent) :
    exactMargin a b = exactMargin a b' := by
  unfold exactMargin
  rw [hacc, hsp]

/-- Concretely: the Phase 200 records (cost per
    accepted change 1, 2, and 8) scaled by 10 keep
    exact margins 1 and 3 on the links and 7 end to
    end, and the checker still passes at 7 and fails
    at 8. Ten times the numbers, the same factor. -/
theorem marginScale_concrete :
    exactMargin (scaleScore 10 ⟨8, 8, 0, 8, 100, 10, 18⟩)
        (scaleScore 10 ⟨4, 4, 0, 8, 100, 10, 14⟩) = 1
      ∧ exactMargin (scaleScore 10 ⟨4, 4, 0, 8, 100, 10, 14⟩)
          (scaleScore 10 ⟨1, 1, 0, 8, 100, 10, 11⟩) = 3
      ∧ exactMargin (scaleScore 10 ⟨8, 8, 0, 8, 100, 10, 18⟩)
          (scaleScore 10 ⟨1, 1, 0, 8, 100, 10, 11⟩) = 7
      ∧ marginFactorCheck 7
          (scaleScore 10 ⟨8, 8, 0, 8, 100, 10, 18⟩)
          (scaleScore 10 ⟨1, 1, 0, 8, 100, 10, 11⟩) = true
      ∧ marginFactorCheck 8
          (scaleScore 10 ⟨8, 8, 0, 8, 100, 10, 18⟩)
          (scaleScore 10 ⟨1, 1, 0, 8, 100, 10, 11⟩)
        = false := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [marginFactorCheck_scale_left (by decide)]
  exact marginFactorCheck_succ_exactMargin_false
    (a := ⟨8, 8, 0, 8, 100, 10, 18⟩)
    (b := scaleScore 10 ⟨1, 1, 0, 8, 100, 10, 11⟩)
    (by decide) (by decide)

#print axioms scaleScore_columns
#print axioms exactMargin_scale_left
#print axioms exactMargin_scale_right
#print axioms exactMargin_scale_both
#print axioms marginFactorCheck_scale_left
#print axioms marginFactorCheck_scale_right
#print axioms scale_no_positive_of_zero
#print axioms scale_positive_of_positive
#print axioms exactMargin_eq_of_columns_eq_left
#print axioms exactMargin_eq_of_columns_eq_right
#print axioms marginScale_concrete
