import ExactMarginGate

/-! Phase 199: Margin decision gate — the exact
margin decides every quotable margin, in both
directions, and a Bool checker agrees.

Phase 198 showed every quotable margin is at most
`exactMargin a b` and that ceiling is attained, but
left the converse direction implicit: given the
headline and the non-degeneracy guards, is
`m ≤ exactMargin a b` also *sufficient* for margin
`m` to be quotable? This phase makes the exact
margin a complete decision procedure for the
reporting question. Under a headline win and the
guards, `headlineMargin k m a b` holds if and only
if `m ≤ exactMargin a b`
(`headlineMargin_iff_le_exactMargin`), and the
quotable form is exactly headline plus guards plus
that one numeric comparison
(`quotableMargin_iff_le_exactMargin`): no other
reporting freedom exists. A positive exact margin
is exactly a factor of two
(`exactMargin_pos_iff_factor_two`), a record's
exact margin over itself is zero
(`exactMargin_self`), and a positive exact margin
in one direction forces zero in the reverse
(`exactMargin_rev_eq_zero_of_pos`), so the number
cannot be quoted both ways. The exact margin is
also monotone the right way: improving the winner
(lower spend, more accepted) never lowers it
(`exactMargin_mono_winner`), and worsening the
baseline (higher spend, fewer accepted) never
lowers it either (`exactMargin_mono_baseline`), so
better records cannot be punished by the reporting
rule. Finally `marginFactorCheck` is a Bool
checker for the factor inequality, proved sound
and complete against the quotable predicate
(`quotableMargin_check_iff`), so the decision can
be run, not just proved. Concretely the Phase 197
pair passes the checker at margin 7, fails it at
8, has reverse exact margin 0, and margin 8 is not
quotable (`marginDecision_concrete`).

Honest scope: bookkeeping over score records, as
in Phases 190-198. Same sealed tasks, one honest
spend unit, faithful counts, a real frontier
baseline rather than a strawman, sealing, and the
independent oracle remain benchmark TCB; deciding
a margin from two records says nothing about
whether the records were honestly produced. The
v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- The factor inequality and the exact-margin
    comparison agree, whenever the quotient is at
    least one or the margin is positive (the two
    cases where truncated subtraction does not
    conflate quotient zero with quotient one). -/
theorem le_exactMargin_iff_factor
    {m : Nat} {a b : BenchScore}
    (hs : 0 < a.spent) (ha : 0 < b.accepted)
    (hcase : 1 ≤ m
      ∨ a.spent * b.accepted ≤ b.spent * a.accepted) :
    m ≤ exactMargin a b
      ↔ (m + 1) * (a.spent * b.accepted)
          ≤ b.spent * a.accepted := by
  have hX : 0 < a.spent * b.accepted :=
    Nat.mul_pos hs ha
  have hdiv : m + 1
        ≤ (b.spent * a.accepted) / (a.spent * b.accepted)
      ↔ (m + 1) * (a.spent * b.accepted)
          ≤ b.spent * a.accepted :=
    Nat.le_div_iff_mul_le hX
  unfold exactMargin
  constructor
  · intro hm
    apply hdiv.mp
    rcases hcase with hm1 | hle
    · omega
    · have hq : 1
          ≤ (b.spent * a.accepted)
              / (a.spent * b.accepted) :=
        (Nat.le_div_iff_mul_le hX).mpr (by omega)
      omega
  · intro hf
    have := hdiv.mpr hf
    omega

/-- Under a headline win and the guards, a margin
    headline holds if and only if the margin is at
    most the exact margin: the exact margin decides
    the reporting question completely. -/
theorem headlineMargin_iff_le_exactMargin
    {k m : Nat} {a b : BenchScore}
    (hwin : headlineWin k a b)
    (hs : 0 < a.spent) (ha : 0 < b.accepted) :
    headlineMargin k m a b
      ↔ m ≤ exactMargin a b := by
  have hcost : a.spent * b.accepted
      < b.spent * a.accepted := hwin.2.2.2
  constructor
  · intro h
    exact quotableMargin_le_exactMargin ⟨h, hs, ha⟩
  · intro hm
    refine ⟨hwin, ?_⟩
    exact (le_exactMargin_iff_factor hs ha
      (Or.inr (Nat.le_of_lt hcost))).mp hm

/-- The quotable margin is exactly headline plus
    guards plus one numeric comparison against the
    exact margin. Nothing else is being decided. -/
theorem quotableMargin_iff_le_exactMargin
    {k m : Nat} {a b : BenchScore} :
    quotableMargin k m a b
      ↔ headlineWin k a b
        ∧ 0 < a.spent
        ∧ 0 < b.accepted
        ∧ m ≤ exactMargin a b := by
  constructor
  · intro h
    exact ⟨h.1.1, h.2.1, h.2.2,
      quotableMargin_le_exactMargin h⟩
  · intro h
    exact ⟨(headlineMargin_iff_le_exactMargin
      h.1 h.2.1 h.2.2.1).mpr h.2.2.2, h.2.1, h.2.2.1⟩

/-- A positive exact margin is exactly a factor of
    two in cost per accepted change. -/
theorem exactMargin_pos_iff_factor_two
    {a b : BenchScore}
    (hs : 0 < a.spent) (ha : 0 < b.accepted) :
    1 ≤ exactMargin a b
      ↔ 2 * (a.spent * b.accepted)
          ≤ b.spent * a.accepted := by
  have h := le_exactMargin_iff_factor (m := 1)
    hs ha (Or.inl (Nat.le_refl 1))
  simpa using h

/-- A record's exact margin over itself is zero:
    nothing is cheaper than itself by any factor. -/
theorem exactMargin_self
    {a : BenchScore}
    (hs : 0 < a.spent) (ha : 0 < a.accepted) :
    exactMargin a a = 0 := by
  unfold exactMargin
  rw [Nat.div_self (Nat.mul_pos hs ha)]

/-- A positive exact margin in one direction forces
    zero in the reverse: the factor cannot be
    quoted both ways between the same records. -/
theorem exactMargin_rev_eq_zero_of_pos
    {a b : BenchScore}
    (hs : 0 < a.spent) (ha : 0 < b.accepted)
    (hs' : 0 < b.spent) (ha' : 0 < a.accepted)
    (h : 1 ≤ exactMargin a b) :
    exactMargin b a = 0 := by
  have hfwd := (exactMargin_pos_iff_factor_two
    hs ha).mp h
  rcases Nat.eq_zero_or_pos (exactMargin b a) with
    h0 | hrev
  · exact h0
  · have hbwd := (exactMargin_pos_iff_factor_two
      hs' ha').mp hrev
    have hX : 0 < a.spent * b.accepted :=
      Nat.mul_pos hs ha
    have hY : 0 < b.spent * a.accepted :=
      Nat.mul_pos hs' ha'
    -- hfwd : 2 * X ≤ Y, hbwd : 2 * Y ≤ X, X Y > 0
    omega

/-- Improving the winner — spending no more and
    accepting no less — never lowers the exact
    margin against the same baseline. -/
theorem exactMargin_mono_winner
    {a a' b : BenchScore}
    (hspent : a'.spent ≤ a.spent)
    (hacc : a.accepted ≤ a'.accepted)
    (hs : 0 < a.spent) (hs' : 0 < a'.spent)
    (ha : 0 < b.accepted) :
    exactMargin a b ≤ exactMargin a' b := by
  rcases Nat.eq_zero_or_pos (exactMargin a b) with
    h0 | hpos
  · omega
  · have hfwd : (exactMargin a b + 1)
        * (a.spent * b.accepted)
        ≤ b.spent * a.accepted :=
      (le_exactMargin_iff_factor hs ha
        (Or.inl hpos)).mp (Nat.le_refl _)
    have hX : a'.spent * b.accepted
        ≤ a.spent * b.accepted :=
      Nat.mul_le_mul_right _ hspent
    have hY : b.spent * a.accepted
        ≤ b.spent * a'.accepted :=
      Nat.mul_le_mul_left _ hacc
    have hstep : (exactMargin a b + 1)
        * (a'.spent * b.accepted)
        ≤ b.spent * a'.accepted :=
      Nat.le_trans (Nat.mul_le_mul_left _ hX)
        (Nat.le_trans hfwd hY)
    exact (le_exactMargin_iff_factor hs' ha
      (Or.inl hpos)).mpr hstep

/-- Worsening the baseline — spending no less and
    accepting no more — never lowers the winner's
    exact margin against it. -/
theorem exactMargin_mono_baseline
    {a b b' : BenchScore}
    (hspent : b.spent ≤ b'.spent)
    (hacc : b'.accepted ≤ b.accepted)
    (hs : 0 < a.spent) (ha : 0 < b.accepted)
    (ha' : 0 < b'.accepted) :
    exactMargin a b ≤ exactMargin a b' := by
  rcases Nat.eq_zero_or_pos (exactMargin a b) with
    h0 | hpos
  · omega
  · have hfwd : (exactMargin a b + 1)
        * (a.spent * b.accepted)
        ≤ b.spent * a.accepted :=
      (le_exactMargin_iff_factor hs ha
        (Or.inl hpos)).mp (Nat.le_refl _)
    have hX : a.spent * b'.accepted
        ≤ a.spent * b.accepted :=
      Nat.mul_le_mul_left _ hacc
    have hY : b.spent * a.accepted
        ≤ b'.spent * a.accepted :=
      Nat.mul_le_mul_right _ hspent
    have hstep : (exactMargin a b + 1)
        * (a.spent * b'.accepted)
        ≤ b'.spent * a.accepted :=
      Nat.le_trans (Nat.mul_le_mul_left _ hX)
        (Nat.le_trans hfwd hY)
    exact (le_exactMargin_iff_factor hs ha'
      (Or.inl hpos)).mpr hstep

/-- A Bool checker for the factor inequality, so
    the margin decision can be run on records, not
    only proved about them. -/
def marginFactorCheck (m : Nat) (a b : BenchScore) :
    Bool :=
  decide ((m + 1) * (a.spent * b.accepted)
    ≤ b.spent * a.accepted)

/-- The checker agrees with the factor inequality:
    sound and complete, no gap between the run and
    the proof. -/
theorem marginFactorCheck_iff
    {m : Nat} {a b : BenchScore} :
    marginFactorCheck m a b = true
      ↔ (m + 1) * (a.spent * b.accepted)
          ≤ b.spent * a.accepted := by
  simp [marginFactorCheck]

/-- The quotable margin is exactly headline plus
    guards plus the checker returning true. -/
theorem quotableMargin_check_iff
    {k m : Nat} {a b : BenchScore} :
    quotableMargin k m a b
      ↔ headlineWin k a b
        ∧ 0 < a.spent
        ∧ 0 < b.accepted
        ∧ marginFactorCheck m a b = true := by
  constructor
  · intro h
    exact ⟨h.1.1, h.2.1, h.2.2,
      marginFactorCheck_iff.mpr h.1.2⟩
  · intro h
    exact ⟨⟨h.1, marginFactorCheck_iff.mp h.2.2.2⟩,
      h.2.1, h.2.2.1⟩

/-- Concretely: the Phase 197 pair (cost per
    accepted change 1 against 8) passes the checker
    at margin 7 and fails it at 8, its reverse exact
    margin is 0, and margin 8 is not quotable. -/
theorem marginDecision_concrete :
    marginFactorCheck 7 ⟨8, 8, 0, 8, 100, 10, 18⟩
        ⟨1, 1, 0, 8, 100, 10, 11⟩ = true
      ∧ marginFactorCheck 8 ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = false
      ∧ exactMargin ⟨1, 1, 0, 8, 100, 10, 11⟩
          ⟨8, 8, 0, 8, 100, 10, 18⟩ = 0
      ∧ ¬ quotableMargin 1 8 ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  have hle := quotableMargin_le_exactMargin h
  simp [exactMargin] at hle

#print axioms le_exactMargin_iff_factor
#print axioms headlineMargin_iff_le_exactMargin
#print axioms quotableMargin_iff_le_exactMargin
#print axioms exactMargin_pos_iff_factor_two
#print axioms exactMargin_self
#print axioms exactMargin_rev_eq_zero_of_pos
#print axioms exactMargin_mono_winner
#print axioms exactMargin_mono_baseline
#print axioms marginFactorCheck_iff
#print axioms quotableMargin_check_iff
#print axioms marginDecision_concrete
