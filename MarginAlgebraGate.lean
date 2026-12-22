import MarginDecisionGate

/-! Phase 200: Margin algebra gate — exact margins
compose multiplicatively, the checker is antitone
with a sharp boundary at the exact margin, and no
pair of records is cheaper than each other.

Phase 199 made `exactMargin` a complete decision
procedure for one pair of records and gave a Bool
checker for the factor inequality. This phase
proves the algebra a reporter implicitly assumes
when chaining such numbers. The factor inequality
itself composes through a middle record
(`factor_ineq_trans`, cancellation needs only the
middle accepted column positive), so the checker
composes (`marginFactorCheck_trans`) and, when
both links carry a genuine factor, the exact
margins compose multiplicatively:
`(exactMargin a b + 1) * (exactMargin b c + 1) - 1
≤ exactMargin a c` (`exactMargin_trans_mul`), hence
also additively (`exactMargin_trans_add`) — two
quantified links never lose factor by being
reported through the endpoints. The checker is
antitone in the margin (`marginFactorCheck_antitone`:
passing at a larger margin passes at every smaller
one), it passes exactly at the exact margin when
that margin is positive
(`marginFactorCheck_exactMargin`), and it fails one
step above it with no positivity assumption
(`marginFactorCheck_succ_exactMargin_false`), so the
runnable decision has the same sharp boundary as
the proved one. No pair of records carries a
positive exact margin in both directions
(`exactMargin_not_both_pos`), and exact margin zero
is exactly the failure of a factor of two
(`exactMargin_eq_zero_iff_not_factor_two`).
Concretely, records at cost per accepted change 1,
2, and 8 have exact margins 1 and 3 on the links
and 7 end to end: the composed bound
`(1+1)*(3+1)-1 = 7` is attained exactly
(`marginAlgebra_concrete`).

Honest scope: bookkeeping over score records, as in
Phases 190-199. Same sealed tasks, one honest spend
unit, faithful counts, a real frontier baseline
rather than a strawman, sealing, and the independent
oracle remain benchmark TCB; composing margins from
records says nothing about whether the records were
honestly produced or measured on the same tasks.
The v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- The factor inequality composes through a middle
    record: factors multiply, and the cancellation
    needs only the middle accepted column positive. -/
theorem factor_ineq_trans
    {m n : Nat} {a b c : BenchScore}
    (hb : 0 < b.accepted)
    (h₁ : (m + 1) * (a.spent * b.accepted)
      ≤ b.spent * a.accepted)
    (h₂ : (n + 1) * (b.spent * c.accepted)
      ≤ c.spent * b.accepted) :
    ((m + 1) * (n + 1)) * (a.spent * c.accepted)
      ≤ c.spent * a.accepted := by
  have step1 := Nat.mul_le_mul_right
    ((n + 1) * c.accepted) h₁
  have step2 := Nat.mul_le_mul_right
    a.accepted h₂
  have key : b.accepted
        * (((m + 1) * (n + 1)) * (a.spent * c.accepted))
      ≤ b.accepted * (c.spent * a.accepted) := by
    calc b.accepted
          * (((m + 1) * (n + 1)) * (a.spent * c.accepted))
        = ((m + 1) * (a.spent * b.accepted))
            * ((n + 1) * c.accepted) := by ac_rfl
      _ ≤ (b.spent * a.accepted)
            * ((n + 1) * c.accepted) := step1
      _ = ((n + 1) * (b.spent * c.accepted))
            * a.accepted := by ac_rfl
      _ ≤ (c.spent * b.accepted) * a.accepted := step2
      _ = b.accepted * (c.spent * a.accepted) := by
            ac_rfl
  exact Nat.le_of_mul_le_mul_left key hb

/-- The checker composes: passing at margin `m`
    over the middle record and margin `n` from it
    passes at the composed margin over the
    endpoints. -/
theorem marginFactorCheck_trans
    {m n : Nat} {a b c : BenchScore}
    (hb : 0 < b.accepted)
    (h₁ : marginFactorCheck m a b = true)
    (h₂ : marginFactorCheck n b c = true) :
    marginFactorCheck ((m + 1) * (n + 1) - 1) a c
      = true := by
  apply marginFactorCheck_iff.mpr
  have hfactor : (m + 1) * (n + 1) - 1 + 1
      = (m + 1) * (n + 1) := by
    have hpos : 0 < (m + 1) * (n + 1) :=
      Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
    omega
  rw [hfactor]
  exact factor_ineq_trans hb
    (marginFactorCheck_iff.mp h₁)
    (marginFactorCheck_iff.mp h₂)

/-- The checker is antitone in the margin: passing
    at a larger margin passes at every smaller one,
    so there is no gap in the passing range. -/
theorem marginFactorCheck_antitone
    {m n : Nat} {a b : BenchScore}
    (hmn : m ≤ n)
    (h : marginFactorCheck n a b = true) :
    marginFactorCheck m a b = true := by
  apply marginFactorCheck_iff.mpr
  exact Nat.le_trans
    (Nat.mul_le_mul_right _ (by omega : m + 1 ≤ n + 1))
    (marginFactorCheck_iff.mp h)

/-- The checker passes at the exact margin itself
    whenever that margin is positive: the runnable
    boundary is attained, not merely approached. -/
theorem marginFactorCheck_exactMargin
    {a b : BenchScore}
    (hs : 0 < a.spent) (ha : 0 < b.accepted)
    (hpos : 1 ≤ exactMargin a b) :
    marginFactorCheck (exactMargin a b) a b = true :=
  marginFactorCheck_iff.mpr
    ((le_exactMargin_iff_factor hs ha
      (Or.inl hpos)).mp (Nat.le_refl _))

/-- The checker fails one step above the exact
    margin, with no positivity assumption: the
    runnable boundary is sharp from above too. -/
theorem marginFactorCheck_succ_exactMargin_false
    {a b : BenchScore}
    (hs : 0 < a.spent) (ha : 0 < b.accepted) :
    marginFactorCheck (exactMargin a b + 1) a b
      = false := by
  rcases Bool.eq_false_or_eq_true
      (marginFactorCheck (exactMargin a b + 1) a b)
    with h | h
  · have hle := (le_exactMargin_iff_factor hs ha
        (m := exactMargin a b + 1)
        (Or.inl (Nat.le_add_left 1 _))).mpr
      (marginFactorCheck_iff.mp h)
    omega
  · exact h

/-- No pair of records carries a positive exact
    margin in both directions: neither is cheaper
    than the other by a factor of two. -/
theorem exactMargin_not_both_pos
    {a b : BenchScore}
    (hs : 0 < a.spent) (ha : 0 < b.accepted)
    (hs' : 0 < b.spent) (ha' : 0 < a.accepted) :
    ¬ (1 ≤ exactMargin a b ∧ 1 ≤ exactMargin b a) := by
  intro h
  have hrev := exactMargin_rev_eq_zero_of_pos
    hs ha hs' ha' h.1
  omega

/-- Exact margin zero is exactly the failure of a
    factor of two in cost per accepted change. -/
theorem exactMargin_eq_zero_iff_not_factor_two
    {a b : BenchScore}
    (hs : 0 < a.spent) (ha : 0 < b.accepted) :
    exactMargin a b = 0
      ↔ ¬ 2 * (a.spent * b.accepted)
          ≤ b.spent * a.accepted := by
  have h := exactMargin_pos_iff_factor_two hs ha
  constructor
  · intro h0 h2
    have := h.mpr h2
    omega
  · intro hnot
    rcases Nat.eq_zero_or_pos (exactMargin a b) with
      h0 | hpos
    · exact h0
    · exact absurd (h.mp hpos) hnot

/-- Exact margins compose multiplicatively: when
    both links carry a genuine factor, the endpoint
    exact margin is at least the composed factor
    minus one. Chaining through a middle record
    never loses factor. -/
theorem exactMargin_trans_mul
    {a b c : BenchScore}
    (hs : 0 < a.spent) (hb : 0 < b.accepted)
    (hs' : 0 < b.spent) (hc : 0 < c.accepted)
    (h₁ : 1 ≤ exactMargin a b)
    (h₂ : 1 ≤ exactMargin b c) :
    (exactMargin a b + 1) * (exactMargin b c + 1) - 1
      ≤ exactMargin a c := by
  have hf₁ : (exactMargin a b + 1)
        * (a.spent * b.accepted)
      ≤ b.spent * a.accepted :=
    (le_exactMargin_iff_factor hs hb
      (Or.inl h₁)).mp (Nat.le_refl _)
  have hf₂ : (exactMargin b c + 1)
        * (b.spent * c.accepted)
      ≤ c.spent * b.accepted :=
    (le_exactMargin_iff_factor hs' hc
      (Or.inl h₂)).mp (Nat.le_refl _)
  have hcomp := factor_ineq_trans hb hf₁ hf₂
  have hge : 1 ≤ (exactMargin a b + 1)
      * (exactMargin b c + 1) - 1 := by
    have hpos : 0 < exactMargin a b * exactMargin b c :=
      Nat.mul_pos h₁ h₂
    have hexp : (exactMargin a b + 1)
          * (exactMargin b c + 1)
        = exactMargin a b * exactMargin b c
          + exactMargin a b + exactMargin b c + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  apply (le_exactMargin_iff_factor hs hc
    (Or.inl hge)).mpr
  have hfactor : (exactMargin a b + 1)
        * (exactMargin b c + 1) - 1 + 1
      = (exactMargin a b + 1) * (exactMargin b c + 1) := by
    have hpos : 0 < (exactMargin a b + 1)
        * (exactMargin b c + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  rw [hfactor]
  exact hcomp

/-- Hence exact margins also compose additively:
    the endpoint exact margin is at least the sum
    of the link exact margins. -/
theorem exactMargin_trans_add
    {a b c : BenchScore}
    (hs : 0 < a.spent) (hb : 0 < b.accepted)
    (hs' : 0 < b.spent) (hc : 0 < c.accepted)
    (h₁ : 1 ≤ exactMargin a b)
    (h₂ : 1 ≤ exactMargin b c) :
    exactMargin a b + exactMargin b c
      ≤ exactMargin a c :=
  Nat.le_trans
    (composed_margin_ge_add _ _)
    (exactMargin_trans_mul hs hb hs' hc h₁ h₂)

/-- Concretely, and tightly: records at cost per
    accepted change 1, 2, and 8 have exact margins
    1 and 3 on the links and 7 end to end, so the
    composed bound `(1+1)*(3+1)-1 = 7` is attained
    exactly, and the checker passes at the composed
    margin over the endpoints. -/
theorem marginAlgebra_concrete :
    exactMargin ⟨8, 8, 0, 8, 100, 10, 18⟩
        ⟨4, 4, 0, 8, 100, 10, 14⟩ = 1
      ∧ exactMargin ⟨4, 4, 0, 8, 100, 10, 14⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 3
      ∧ exactMargin ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 7
      ∧ (1 + 1) * (3 + 1) - 1 = 7
      ∧ marginFactorCheck 7 ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = true
      ∧ marginFactorCheck 8 ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact marginFactorCheck_succ_exactMargin_false
    (a := ⟨8, 8, 0, 8, 100, 10, 18⟩)
    (b := ⟨1, 1, 0, 8, 100, 10, 11⟩)
    (by decide) (by decide)

#print axioms factor_ineq_trans
#print axioms marginFactorCheck_trans
#print axioms marginFactorCheck_antitone
#print axioms marginFactorCheck_exactMargin
#print axioms marginFactorCheck_succ_exactMargin_false
#print axioms exactMargin_not_both_pos
#print axioms exactMargin_eq_zero_iff_not_factor_two
#print axioms exactMargin_trans_mul
#print axioms exactMargin_trans_add
#print axioms marginAlgebra_concrete
