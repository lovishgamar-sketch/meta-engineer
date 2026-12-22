import HeadlineMarginGate

/-! Phase 196: Margin chain gate — quotable
margins compose multiplicatively, never additively
and never by quotation alone.

Phase 195 quantified one headline: margin `m`
means cost per accepted change at least `m+1`
times lower, with non-degeneracy guards. Real
reporting chains such claims — system beats last
year's baseline by 6x, that baseline beat the
older one by 2x, so the system is "12x cheaper"
than the older one. This phase proves the only
sound version of that arithmetic and fences the
unsound ones. If `a` headlines over `b` with
margin `m` and `b` headlines over `c` with margin
`n`, at the same floor, then `a` headlines over
`c` with margin `(m+1)*(n+1)-1`
(`headlineMargin_trans`): the factors multiply,
so 6x composed with 2x is exactly margin 11, a
12x factor — not margin 7 from adding, and not
any larger factor. The cancellation that makes
this sound needs the middle accepted column
positive, and no extra hypothesis is needed for
it: `b` won its own headline against `c`, so
`b.accepted > 0` is already inside the second
predicate (`headlineWin_pos`). The quotable form
composes too (`quotableMargin_trans`): the
winner-spend guard comes from the first link and
the baseline-acceptance guard from the second, so
a chain of quotable margins is quotable at the
composed factor, and three links compose the same
way (`quotableMargin_chain3`). Composition never
loses factor against naive addition
(`composed_margin_ge_add`: composed margin is at
least `m+n`, with equality only when one link is
margin zero), so addition understates a sound
chain rather than inflating it — but the exact
composed factor is the quotable one, and
concretely it is tight: margin 5 composed with
margin 1 gives quotable margin 11 and not margin
12 (`marginChain_concrete`).

Honest scope: bookkeeping over score records, as
in Phases 190-195. Same sealed tasks across every
link, one honest spend unit, faithful counts, a
real frontier baseline rather than a strawman, a
complete trial list, sealing, and the independent
oracle remain benchmark TCB; composing margins
across different task sets or budgets would still
be quoting records the predicate cannot see. The
v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- Headlines chain: same floor, budgets equal
    through the middle record, and the strict
    cost edge transitive (Phase 192). -/
theorem headlineWin_trans
    {k : Nat} {a b c : BenchScore}
    (hab : headlineWin k a b)
    (hbc : headlineWin k b c) :
    headlineWin k a c :=
  ⟨hab.1, hbc.2.1, hab.2.2.1.trans hbc.2.2.1,
    costBeats_trans hab.2.2.2 hbc.2.2.2⟩

/-- Margins compose multiplicatively: margin `m`
    over the middle record and margin `n` from
    the middle record give margin
    `(m+1)*(n+1)-1` over the endpoints — factors
    multiply. The middle accepted column is
    positive because the middle record won its
    own headline, so the cancellation is sound
    with no extra hypothesis. -/
theorem headlineMargin_trans
    {k m n : Nat} {a b c : BenchScore}
    (hab : headlineMargin k m a b)
    (hbc : headlineMargin k n b c) :
    headlineMargin k ((m + 1) * (n + 1) - 1) a c := by
  refine ⟨headlineWin_trans hab.1 hbc.1, ?_⟩
  have hb_acc : 0 < b.accepted :=
    (headlineWin_pos hbc.1).1
  have hfactor : (m + 1) * (n + 1) - 1 + 1
      = (m + 1) * (n + 1) := by
    have hpos : 0 < (m + 1) * (n + 1) :=
      Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
    omega
  rw [hfactor]
  have step1 := Nat.mul_le_mul_right
    ((n + 1) * c.accepted) hab.2
  have step2 := Nat.mul_le_mul_right
    a.accepted hbc.2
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
  exact Nat.le_of_mul_le_mul_left key hb_acc

/-- Quotable margins compose: the winner-spend
    guard is inherited from the first link, the
    baseline-acceptance guard from the second, so
    a chain of non-vacuous factors is non-vacuous
    at the composed factor. -/
theorem quotableMargin_trans
    {k m n : Nat} {a b c : BenchScore}
    (hab : quotableMargin k m a b)
    (hbc : quotableMargin k n b c) :
    quotableMargin k ((m + 1) * (n + 1) - 1) a c :=
  ⟨headlineMargin_trans hab.1 hbc.1, hab.2.1, hbc.2.2⟩

/-- Three links compose the same way: factors
    multiply across the whole chain, so a long
    reporting chain quotes one exact endpoint
    factor instead of a product of press releases. -/
theorem quotableMargin_chain3
    {k m n p : Nat} {a b c d : BenchScore}
    (hab : quotableMargin k m a b)
    (hbc : quotableMargin k n b c)
    (hcd : quotableMargin k p c d) :
    quotableMargin k
      (((m + 1) * (n + 1) - 1 + 1) * (p + 1) - 1)
      a d :=
  quotableMargin_trans
    (quotableMargin_trans hab hbc) hcd

/-- Composition never loses against naive
    addition: the composed margin is at least
    `m + n`. Adding margins understates a sound
    chain; it is not a licence to quote more than
    the composed factor. -/
theorem composed_margin_ge_add (m n : Nat) :
    m + n ≤ (m + 1) * (n + 1) - 1 := by
  have h : (m + 1) * (n + 1) = m * n + m + n + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- The composed margin equals the naive sum only
    when one link carries no factor at all: two
    genuinely quantified links always compose to
    strictly more than their sum. -/
theorem composed_margin_gt_add
    {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    m + n < (m + 1) * (n + 1) - 1 := by
  have h : (m + 1) * (n + 1) = m * n + m + n + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  omega

/-- Concretely, and tightly: the Phase 195 pair
    (winner accepted 4 spent 2, middle accepted 2
    spent 6, budget 10) carries quotable margin 5
    at floor 1; the middle record carries quotable
    margin 1 over an older baseline (accepted 1
    spent 6). The composed endpoint claim is
    quotable margin 11 — twelve times cheaper per
    accepted change, exactly — and margin 12 does
    not hold: composition gives the factor the
    records contain, no more. -/
theorem marginChain_concrete :
    quotableMargin 1 11 ⟨4, 4, 0, 2, 10, 10, 14⟩
        ⟨1, 1, 0, 6, 10, 10, 11⟩
      ∧ ¬ headlineMargin 1 12 ⟨4, 4, 0, 2, 10, 10, 14⟩
          ⟨1, 1, 0, 6, 10, 10, 11⟩ := by
  constructor
  · have hab : quotableMargin 1 5
        ⟨4, 4, 0, 2, 10, 10, 14⟩
        ⟨2, 2, 0, 6, 10, 10, 12⟩ := by
      simp [quotableMargin, headlineMargin,
        headlineWin, benchVerdict, costBeats]
    have hbc : quotableMargin 1 1
        ⟨2, 2, 0, 6, 10, 10, 12⟩
        ⟨1, 1, 0, 6, 10, 10, 11⟩ := by
      simp [quotableMargin, headlineMargin,
        headlineWin, benchVerdict, costBeats]
    exact quotableMargin_trans hab hbc
  · intro h
    exact absurd h.2 (by decide)

#print axioms headlineWin_trans
#print axioms headlineMargin_trans
#print axioms quotableMargin_trans
#print axioms quotableMargin_chain3
#print axioms composed_margin_ge_add
#print axioms composed_margin_gt_add
#print axioms marginChain_concrete
