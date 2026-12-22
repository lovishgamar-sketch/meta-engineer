import MarginScaleGate

/-! Phase 202: Margin pool gate — pooling two runs
cannot manufacture a margin neither run had.

Phase 201 stopped proportional padding of one record.
The next reporting move is pooling: merge two runs
into one record by adding accepted and spent, hoping
the merged numbers quote a factor neither run earned
on its own — or, on the other side, merge two baseline
runs to make the baseline look worse than either was.
This phase proves pooling is trapped between its
components. The factor inequality for a pool is exactly
the sum of the component inequalities, so if both
components pass a margin the pool passes
(`marginFactorCheck_pool_of_both`), and if the pool
passes then at least one component already passed it
(`marginFactorCheck_pool_imp`) — two losing runs cannot
be pooled into a winner. The same holds pooling the
baseline (`marginFactorCheck_pool_baseline_of_both`,
`marginFactorCheck_pool_baseline_imp`). At the level of
the exact margin, the pooled margin lies between the
component margins: at most the max
(`exactMargin_pool_le_max`) and at least the min
(`exactMargin_min_le_pool`), so pooling can average a
margin down but never push it past the best component.
Pooling is also order- and grouping-free for the margin
(`exactMargin_pool_comm`, `exactMargin_pool_assoc`) and
pooling an empty record changes nothing
(`exactMargin_pool_zero_right`), so how runs are bundled
for reporting cannot be gamed either. Concretely, the
Phase 200 records at cost per accepted change 1 and 2
(margins 7 and 3 against the cost-8 baseline) pool to
margin 5 — between 3 and 7 — with the checker passing
at 5 and failing at 6 (`marginPool_concrete`).

Honest scope: bookkeeping over score records, as in
Phases 190-201. Pooling bounds stop margin manufacture
by bundling records; they do not stop cherry-picking
which runs enter the pool, a dishonestly produced
record, or spend recorded in a different unit. Same
sealed tasks, one honest spend unit, faithful counts,
a real frontier baseline rather than a strawman,
sealing, and the independent oracle remain benchmark
TCB. The v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim is
made. -/

/-- Pool two records: accepted and spent add, every
    other field is taken from the first record. Only
    the two summed columns can move the margin
    (Phase 201), so the rest is inert here. -/
def poolScore (a b : BenchScore) : BenchScore :=
  { a with accepted := a.accepted + b.accepted,
           spent := a.spent + b.spent }

/-- The pooled columns are what they claim to be. -/
theorem poolScore_columns (a b : BenchScore) :
    (poolScore a b).accepted = a.accepted + b.accepted
      ∧ (poolScore a b).spent = a.spent + b.spent :=
  ⟨rfl, rfl⟩

/-- Pooling order cannot change the exact margin. -/
theorem exactMargin_pool_comm (a b c : BenchScore) :
    exactMargin (poolScore a b) c
      = exactMargin (poolScore b a) c :=
  exactMargin_eq_of_columns_eq_left
    (Nat.add_comm _ _) (Nat.add_comm _ _)

/-- Pooling grouping cannot change the exact margin:
    bundling three runs any way quotes the same. -/
theorem exactMargin_pool_assoc (a b d c : BenchScore) :
    exactMargin (poolScore (poolScore a b) d) c
      = exactMargin (poolScore a (poolScore b d)) c :=
  exactMargin_eq_of_columns_eq_left
    (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)

/-- Pooling an empty record (no accepted, no spent)
    changes no margin: an empty run adds nothing. -/
theorem exactMargin_pool_zero_right
    {a z c : BenchScore}
    (hacc : z.accepted = 0) (hsp : z.spent = 0) :
    exactMargin (poolScore a z) c = exactMargin a c :=
  exactMargin_eq_of_columns_eq_left
    (by simp [poolScore, hacc]) (by simp [poolScore, hsp])

/-- The factor inequality for a pool is the sum of the
    component inequalities: if both components satisfy
    it at margin `m`, so does the pool. -/
theorem factor_ineq_pool_of_both
    {m : Nat} {a b c : BenchScore}
    (h1 : (m + 1) * (a.spent * c.accepted)
        ≤ c.spent * a.accepted)
    (h2 : (m + 1) * (b.spent * c.accepted)
        ≤ c.spent * b.accepted) :
    (m + 1) * ((a.spent + b.spent) * c.accepted)
      ≤ c.spent * (a.accepted + b.accepted) := by
  have h := Nat.add_le_add h1 h2
  have e1 : (m + 1) * ((a.spent + b.spent) * c.accepted)
      = (m + 1) * (a.spent * c.accepted)
        + (m + 1) * (b.spent * c.accepted) := by
    rw [Nat.add_mul a.spent b.spent c.accepted, Nat.mul_add]
  have e2 : c.spent * (a.accepted + b.accepted)
      = c.spent * a.accepted + c.spent * b.accepted :=
    Nat.mul_add _ _ _
  rw [e1, e2]
  exact h

/-- Conversely, if the pool satisfies the factor
    inequality at margin `m`, at least one component
    already did: pooling creates no new factor. -/
theorem factor_ineq_pool_imp
    {m : Nat} {a b c : BenchScore}
    (hpool : (m + 1) * ((a.spent + b.spent) * c.accepted)
        ≤ c.spent * (a.accepted + b.accepted)) :
    (m + 1) * (a.spent * c.accepted)
        ≤ c.spent * a.accepted
      ∨ (m + 1) * (b.spent * c.accepted)
        ≤ c.spent * b.accepted := by
  by_cases h1 : (m + 1) * (a.spent * c.accepted)
      ≤ c.spent * a.accepted
  · exact Or.inl h1
  · by_cases h2 : (m + 1) * (b.spent * c.accepted)
        ≤ c.spent * b.accepted
    · exact Or.inr h2
    · exfalso
      have e1 : (m + 1) * ((a.spent + b.spent) * c.accepted)
          = (m + 1) * (a.spent * c.accepted)
            + (m + 1) * (b.spent * c.accepted) := by
        rw [Nat.add_mul a.spent b.spent c.accepted, Nat.mul_add]
      have e2 : c.spent * (a.accepted + b.accepted)
          = c.spent * a.accepted + c.spent * b.accepted :=
        Nat.mul_add _ _ _
      rw [e1, e2] at hpool
      omega

/-- The factor inequality with a pooled baseline is
    likewise the sum of the component inequalities. -/
theorem factor_ineq_pool_baseline_of_both
    {m : Nat} {a b b' : BenchScore}
    (h1 : (m + 1) * (a.spent * b.accepted)
        ≤ b.spent * a.accepted)
    (h2 : (m + 1) * (a.spent * b'.accepted)
        ≤ b'.spent * a.accepted) :
    (m + 1) * (a.spent * (b.accepted + b'.accepted))
      ≤ (b.spent + b'.spent) * a.accepted := by
  have h := Nat.add_le_add h1 h2
  have e1 : (m + 1) * (a.spent * (b.accepted + b'.accepted))
      = (m + 1) * (a.spent * b.accepted)
        + (m + 1) * (a.spent * b'.accepted) := by
    rw [Nat.mul_add, Nat.mul_add]
  have e2 : (b.spent + b'.spent) * a.accepted
      = b.spent * a.accepted + b'.spent * a.accepted :=
    Nat.add_mul _ _ _
  rw [e1, e2]
  exact h

/-- Conversely, a pooled baseline satisfying the factor
    inequality means one component baseline already did:
    merging baselines cannot worsen the baseline past
    its worst component. -/
theorem factor_ineq_pool_baseline_imp
    {m : Nat} {a b b' : BenchScore}
    (hpool : (m + 1) * (a.spent * (b.accepted + b'.accepted))
        ≤ (b.spent + b'.spent) * a.accepted) :
    (m + 1) * (a.spent * b.accepted)
        ≤ b.spent * a.accepted
      ∨ (m + 1) * (a.spent * b'.accepted)
        ≤ b'.spent * a.accepted := by
  by_cases h1 : (m + 1) * (a.spent * b.accepted)
      ≤ b.spent * a.accepted
  · exact Or.inl h1
  · by_cases h2 : (m + 1) * (a.spent * b'.accepted)
        ≤ b'.spent * a.accepted
    · exact Or.inr h2
    · exfalso
      have e1 : (m + 1)
            * (a.spent * (b.accepted + b'.accepted))
          = (m + 1) * (a.spent * b.accepted)
            + (m + 1) * (a.spent * b'.accepted) := by
        rw [Nat.mul_add, Nat.mul_add]
      have e2 : (b.spent + b'.spent) * a.accepted
          = b.spent * a.accepted + b'.spent * a.accepted :=
        Nat.add_mul _ _ _
      rw [e1, e2] at hpool
      omega

/-- If both runs pass the checker at margin `m`, their
    pool passes too: pooling winners keeps the win. -/
theorem marginFactorCheck_pool_of_both
    {m : Nat} {a b c : BenchScore}
    (h1 : marginFactorCheck m a c = true)
    (h2 : marginFactorCheck m b c = true) :
    marginFactorCheck m (poolScore a b) c = true :=
  marginFactorCheck_iff.mpr
    (factor_ineq_pool_of_both
      (marginFactorCheck_iff.mp h1)
      (marginFactorCheck_iff.mp h2))

/-- If the pool passes the checker at margin `m`, one
    of the runs already passed it: two losing runs
    cannot be pooled into a winner. -/
theorem marginFactorCheck_pool_imp
    {m : Nat} {a b c : BenchScore}
    (hpool : marginFactorCheck m (poolScore a b) c
        = true) :
    marginFactorCheck m a c = true
      ∨ marginFactorCheck m b c = true := by
  rcases factor_ineq_pool_imp
      (marginFactorCheck_iff.mp hpool) with h | h
  · exact Or.inl (marginFactorCheck_iff.mpr h)
  · exact Or.inr (marginFactorCheck_iff.mpr h)

/-- If a record passes against both baselines at margin
    `m`, it passes against their pool. -/
theorem marginFactorCheck_pool_baseline_of_both
    {m : Nat} {a b b' : BenchScore}
    (h1 : marginFactorCheck m a b = true)
    (h2 : marginFactorCheck m a b' = true) :
    marginFactorCheck m a (poolScore b b') = true :=
  marginFactorCheck_iff.mpr
    (factor_ineq_pool_baseline_of_both
      (marginFactorCheck_iff.mp h1)
      (marginFactorCheck_iff.mp h2))

/-- If a record passes against a pooled baseline at
    margin `m`, it already passed against one component
    baseline: the pool is no softer a target than its
    softest component. -/
theorem marginFactorCheck_pool_baseline_imp
    {m : Nat} {a b b' : BenchScore}
    (hpool : marginFactorCheck m a (poolScore b b')
        = true) :
    marginFactorCheck m a b = true
      ∨ marginFactorCheck m a b' = true := by
  rcases factor_ineq_pool_baseline_imp
      (marginFactorCheck_iff.mp hpool) with h | h
  · exact Or.inl (marginFactorCheck_iff.mpr h)
  · exact Or.inr (marginFactorCheck_iff.mpr h)

/-- The pooled exact margin never exceeds the best
    component margin: pooling averages, it cannot
    amplify. -/
theorem exactMargin_pool_le_max
    {a b c : BenchScore}
    (ha : 0 < a.spent) (hb : 0 < b.spent)
    (hc : 0 < c.accepted) :
    exactMargin (poolScore a b) c
      ≤ max (exactMargin a c) (exactMargin b c) := by
  rcases Nat.eq_zero_or_pos
      (exactMargin (poolScore a b) c) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have hpool : (exactMargin (poolScore a b) c + 1)
          * ((a.spent + b.spent) * c.accepted)
        ≤ c.spent * (a.accepted + b.accepted) :=
      (le_exactMargin_iff_factor
        (Nat.add_pos_left ha _) hc (Or.inl hpos)).mp
        (Nat.le_refl _)
    rcases factor_ineq_pool_imp hpool with h | h
    · exact Nat.le_trans
        ((le_exactMargin_iff_factor ha hc
          (Or.inl hpos)).mpr h)
        (Nat.le_max_left _ _)
    · exact Nat.le_trans
        ((le_exactMargin_iff_factor hb hc
          (Or.inl hpos)).mpr h)
        (Nat.le_max_right _ _)

/-- The pooled exact margin is at least the worst
    component margin: pooling cannot sink a margin
    below both components either. Together with
    `exactMargin_pool_le_max`, the pooled margin is
    trapped between the two component margins. -/
theorem exactMargin_min_le_pool
    {a b c : BenchScore}
    (ha : 0 < a.spent) (hb : 0 < b.spent)
    (hc : 0 < c.accepted) :
    min (exactMargin a c) (exactMargin b c)
      ≤ exactMargin (poolScore a b) c := by
  rcases Nat.eq_zero_or_pos
      (min (exactMargin a c) (exactMargin b c))
      with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have hf1 := (le_exactMargin_iff_factor ha hc
        (Or.inl hpos)).mp (Nat.min_le_left _ _)
    have hf2 := (le_exactMargin_iff_factor hb hc
        (Or.inl hpos)).mp (Nat.min_le_right _ _)
    exact (le_exactMargin_iff_factor
      (Nat.add_pos_left ha _) hc (Or.inl hpos)).mpr
      (factor_ineq_pool_of_both hf1 hf2)

/-- Concretely: the Phase 200 records at cost per
    accepted change 1 and 2 have margins 7 and 3
    against the cost-8 baseline; pooled they quote
    margin 5 — between 3 and 7, past neither — and the
    checker passes at 5 and fails at 6. -/
theorem marginPool_concrete :
    exactMargin ⟨8, 8, 0, 8, 100, 10, 18⟩
        ⟨1, 1, 0, 8, 100, 10, 11⟩ = 7
      ∧ exactMargin ⟨4, 4, 0, 8, 100, 10, 14⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 3
      ∧ exactMargin
          (poolScore ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨4, 4, 0, 8, 100, 10, 14⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 5
      ∧ marginFactorCheck 5
          (poolScore ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨4, 4, 0, 8, 100, 10, 14⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = true
      ∧ marginFactorCheck 6
          (poolScore ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨4, 4, 0, 8, 100, 10, 14⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms poolScore_columns
#print axioms exactMargin_pool_comm
#print axioms exactMargin_pool_assoc
#print axioms exactMargin_pool_zero_right
#print axioms factor_ineq_pool_of_both
#print axioms factor_ineq_pool_imp
#print axioms factor_ineq_pool_baseline_of_both
#print axioms factor_ineq_pool_baseline_imp
#print axioms marginFactorCheck_pool_of_both
#print axioms marginFactorCheck_pool_imp
#print axioms marginFactorCheck_pool_baseline_of_both
#print axioms marginFactorCheck_pool_baseline_imp
#print axioms exactMargin_pool_le_max
#print axioms exactMargin_min_le_pool
#print axioms marginPool_concrete
