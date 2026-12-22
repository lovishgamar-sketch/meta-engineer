import CostVerdictGate

/-! Phase 195: Headline margin gate — "cheaper"
quantified, and the zero-spend degeneracy that
makes an unguarded margin meaningless.

Phase 194 fixed the headline as one predicate,
but its cost clause is a bare strict inequality:
cheaper by one part in a million headlines
exactly as loudly as cheaper by a factor of six.
Any public claim of the form "N times cheaper per
accepted change" therefore needs the factor inside
the predicate, not in the press release.
`headlineMargin k m a b` adds it: the Phase 194
headline, plus `(m+1)` times the winner's
cross-product at most the baseline's — cost per
accepted change at least `m+1` times lower, in
exact integer arithmetic, no division, no floats.

Building it exposes a degeneracy the bare
inequality hid. If the winner spent zero, or the
baseline accepted zero, the winner's cross-product
is zero and *every* margin holds at once
(`zero_spent_unbounded_margin`,
`zero_baseline_accepted_unbounded_margin`):
"a million times cheaper" would be vacuously
true of a run that spent nothing. So the quotable
form, `quotableMargin`, additionally requires
positive winner spend and positive baseline
acceptance, and then the margin is genuinely
bounded by the record itself
(`quotableMargin_bound`): no margin larger than
the baseline cross-product can ever be quoted.
Margins weaken monotonically
(`headlineMargin_mono`), every headline carries
margin zero (`headline_margin_zero`), a positive
margin is at least a factor of two
(`headlineMargin_one_factor_two`), weakening the
floor preserves a margin
(`headlineMargin_floor_mono`), and no margin
runs in reverse (`headlineMargin_not_rev`).
Concretely the Phase 194 pair headlines with
margin 5 (six times cheaper per accepted change)
and not margin 6, while its zero-spend variant
carries margin 1000 and still fails the quotable
form (`headlineMargin_concrete`).

Honest scope: bookkeeping over score records, as
in Phases 190-194. Same sealed tasks, one honest
spend unit, faithful counts, a real frontier
baseline, a complete trial list, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim
is made; this is the shape a quantified claim
would have to take, with the factor and its
non-degeneracy guards inside the predicate. -/

/-- The headline with a quantified factor: the
    Phase 194 headline, and cost per accepted
    change at least `m+1` times lower, in exact
    cross-multiplied integer form. -/
def headlineMargin (k m : Nat) (a b : BenchScore) :
    Prop :=
  headlineWin k a b
  ∧ (m + 1) * (a.spent * b.accepted)
      ≤ b.spent * a.accepted

/-- The quotable margin: a headline margin whose
    factor is not vacuous — the winner really
    spent something and the baseline really
    accepted something, so the cross-product the
    factor multiplies is positive. -/
def quotableMargin (k m : Nat) (a b : BenchScore) :
    Prop :=
  headlineMargin k m a b
  ∧ 0 < a.spent
  ∧ 0 < b.accepted

/-- A margin headline is a headline. -/
theorem headlineMargin_headline
    {k m : Nat} {a b : BenchScore}
    (h : headlineMargin k m a b) :
    headlineWin k a b :=
  h.1

/-- A margin headline carries the strict cost
    edge, inherited from Phase 194. -/
theorem headlineMargin_costBeats
    {k m : Nat} {a b : BenchScore}
    (h : headlineMargin k m a b) : costBeats a b :=
  h.1.2.2.2

/-- Every headline carries margin zero: the bare
    strict inequality is the factor-one case, so
    Phase 194 is recovered, not replaced. -/
theorem headline_margin_zero
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) :
    headlineMargin k 0 a b := by
  refine ⟨h, ?_⟩
  have hcost : a.spent * b.accepted
      < b.spent * a.accepted := h.2.2.2
  omega

/-- Margins weaken monotonically: a factor
    proved at `m` is quotable at any smaller
    factor, never at a larger one for free. -/
theorem headlineMargin_mono
    {k m m' : Nat} {a b : BenchScore}
    (hm : m' ≤ m) (h : headlineMargin k m a b) :
    headlineMargin k m' a b := by
  refine ⟨h.1, ?_⟩
  calc (m' + 1) * (a.spent * b.accepted)
      ≤ (m + 1) * (a.spent * b.accepted) :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ b.spent * a.accepted := h.2

/-- A positive margin is at least a factor of
    two: margin 1 already excludes every near-tie
    the bare headline would have quoted. -/
theorem headlineMargin_one_factor_two
    {k m : Nat} {a b : BenchScore}
    (hm : 1 ≤ m) (h : headlineMargin k m a b) :
    2 * (a.spent * b.accepted)
      ≤ b.spent * a.accepted :=
  (headlineMargin_mono hm h).2

/-- Weakening the liveness floor preserves a
    margin, as it preserved the headline. -/
theorem headlineMargin_floor_mono
    {k k' m : Nat} {a b : BenchScore}
    (hk : k ≤ k') (h : headlineMargin k' m a b) :
    headlineMargin k m a b :=
  ⟨headlineWin_floor_mono hk h.1, h.2⟩

/-- No margin runs in reverse, at any factor. -/
theorem headlineMargin_not_rev
    {k m m' : Nat} {a b : BenchScore}
    (h : headlineMargin k m a b) :
    ¬ headlineMargin k m' b a :=
  fun hrev => headlineWin_not_rev h.1 hrev.1

/-- The degeneracy, winner side: a headline whose
    winner spent zero carries every margin at
    once. An unguarded "N times cheaper" claim is
    vacuous here, however large N is. -/
theorem zero_spent_unbounded_margin
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) (hs : a.spent = 0)
    (m : Nat) : headlineMargin k m a b := by
  refine ⟨h, ?_⟩
  rw [hs]
  simp

/-- The degeneracy, baseline side: a headline
    whose baseline accepted zero likewise carries
    every margin at once. -/
theorem zero_baseline_accepted_unbounded_margin
    {k : Nat} {a b : BenchScore}
    (h : headlineWin k a b) (ha : b.accepted = 0)
    (m : Nat) : headlineMargin k m a b := by
  refine ⟨h, ?_⟩
  rw [ha]
  simp

/-- The quotable margin is bounded by the record
    itself: with positive winner spend and
    positive baseline acceptance, no margin
    reaching the baseline cross-product can be
    quoted. The factor cannot be inflated past
    what the numbers contain. -/
theorem quotableMargin_bound
    {k m : Nat} {a b : BenchScore}
    (h : quotableMargin k m a b) :
    m < b.spent * a.accepted := by
  have hX : 0 < a.spent * b.accepted :=
    Nat.mul_pos h.2.1 h.2.2
  have hle : m + 1
      ≤ (m + 1) * (a.spent * b.accepted) :=
    Nat.le_mul_of_pos_right _ hX
  have := h.1.2
  omega

/-- A quotable margin is a margin headline, and
    hence a headline: the guards only ever
    restrict the claim. -/
theorem quotableMargin_headline
    {k m : Nat} {a b : BenchScore}
    (h : quotableMargin k m a b) :
    headlineWin k a b :=
  h.1.1

/-- Zero winner spend can never be quotable, at
    any margin: the guard fences exactly the
    vacuous case. -/
theorem zero_spent_not_quotable
    {k m : Nat} {a b : BenchScore}
    (hs : a.spent = 0) :
    ¬ quotableMargin k m a b :=
  fun h => by have := h.2.1; omega

/-- Concretely, and non-vacuously: the Phase 194
    pair (winner accepted 4 spent 2, baseline
    accepted 2 spent 6, budget 10) headlines at
    floor 2 with quotable margin 5 — six times
    cheaper per accepted change — and not margin
    6. Its zero-spend variant carries margin 1000
    and is still not quotable at any margin: the
    factor alone would have quoted it loudest. -/
theorem headlineMargin_concrete :
    quotableMargin 2 5 ⟨4, 4, 0, 2, 10, 10, 14⟩
        ⟨2, 2, 0, 6, 10, 10, 12⟩
      ∧ ¬ headlineMargin 2 6 ⟨4, 4, 0, 2, 10, 10, 14⟩
          ⟨2, 2, 0, 6, 10, 10, 12⟩
      ∧ headlineMargin 2 1000 ⟨4, 4, 0, 0, 10, 10, 14⟩
          ⟨2, 2, 0, 6, 10, 10, 12⟩
      ∧ ¬ quotableMargin 2 1000 ⟨4, 4, 0, 0, 10, 10, 14⟩
          ⟨2, 2, 0, 6, 10, 10, 12⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [quotableMargin, headlineMargin,
      headlineWin, benchVerdict, costBeats]

#print axioms headlineMargin_headline
#print axioms headlineMargin_costBeats
#print axioms headline_margin_zero
#print axioms headlineMargin_mono
#print axioms headlineMargin_one_factor_two
#print axioms headlineMargin_floor_mono
#print axioms headlineMargin_not_rev
#print axioms zero_spent_unbounded_margin
#print axioms zero_baseline_accepted_unbounded_margin
#print axioms quotableMargin_bound
#print axioms quotableMargin_headline
#print axioms zero_spent_not_quotable
#print axioms headlineMargin_concrete
