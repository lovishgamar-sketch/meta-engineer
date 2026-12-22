import MarginListGate

/-! Phase 198: Exact margin gate — every quotable
margin has a canonical maximum, and margin chains
cannot cycle.

Phases 195-197 bounded a quotable margin, composed
margins, and collapsed chains of any length, but a
reporter could still ask which margin between two
records is the largest quotable one, or whether a
chain of "cheaper than" links could loop back to
its start and quote a factor against itself. This
phase settles both. `exactMargin a b` is computed
directly from the records by integer division of
the cross-products, minus one: no search, no
floats. Every quotable margin is at most the exact
margin (`quotableMargin_le_exactMargin`), and if
any margin is quotable then the exact margin
itself is quotable (`exactMargin_quotable_of_quotable`),
so the exact margin is the unique maximum quotable
margin (`exactMargin_maximal`) — quoting above it
is impossible, not merely unwise, and one step
above it already fails as a bare headline margin
whenever the guards hold
(`headlineMargin_succ_exactMargin_false`). A chain
endpoint margin therefore never exceeds the exact
margin between its endpoints
(`quotableChain_compose_le_exact`): composing many
links cannot beat what the endpoint records
contain. And chains are acyclic in the strong
sense: no quotable chain runs from a record back
to itself (`quotableChain_not_self`), no pair of
chains runs both ways between two records even at
different floors (`quotableChain_no_cycle`), so a
chain's endpoints are always distinct records
(`quotableChain_endpoints_ne`). Concretely the
Phase 197 endpoints (cost per accepted change 1
against 8) have exact margin 7, quotable at floor
1, maximal among all quotable margins there, and
margin 8 is not even a headline margin
(`exactMargin_concrete`).

Honest scope: bookkeeping over score records, as
in Phases 190-197. Same sealed tasks, one honest
spend unit, faithful counts, a real frontier
baseline rather than a strawman, a complete trial
list, sealing, and the independent oracle remain
benchmark TCB; the exact margin of two records
says nothing about whether the records were
honestly produced. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost,
margin, or superiority claim is made. -/

/-- The exact margin between two records: the
    integer quotient of the cross-products, minus
    one. Computable from the records alone. -/
def exactMargin (a b : BenchScore) : Nat :=
  (b.spent * a.accepted) / (a.spent * b.accepted) - 1

/-- Every quotable margin is at most the exact
    margin: the records contain a hard ceiling,
    and no reporting choice can quote past it. -/
theorem quotableMargin_le_exactMargin
    {k m : Nat} {a b : BenchScore}
    (h : quotableMargin k m a b) :
    m ≤ exactMargin a b := by
  have hX : 0 < a.spent * b.accepted :=
    Nat.mul_pos h.2.1 h.2.2
  have hle : m + 1
      ≤ (b.spent * a.accepted) / (a.spent * b.accepted) :=
    (Nat.le_div_iff_mul_le hX).mpr h.1.2
  unfold exactMargin
  omega

/-- If any margin between the records is quotable,
    the exact margin itself is quotable: the
    ceiling is attained, not merely approached. -/
theorem exactMargin_quotable_of_quotable
    {k m : Nat} {a b : BenchScore}
    (h : quotableMargin k m a b) :
    quotableMargin k (exactMargin a b) a b := by
  have hX : 0 < a.spent * b.accepted :=
    Nat.mul_pos h.2.1 h.2.2
  have hle : m + 1
      ≤ (b.spent * a.accepted) / (a.spent * b.accepted) :=
    (Nat.le_div_iff_mul_le hX).mpr h.1.2
  have hsucc : exactMargin a b + 1
      = (b.spent * a.accepted) / (a.spent * b.accepted) := by
    unfold exactMargin
    omega
  refine ⟨⟨h.1.1, ?_⟩, h.2.1, h.2.2⟩
  rw [hsucc]
  exact Nat.div_mul_le_self _ _

/-- The exact margin is the maximum quotable
    margin: quotable itself, and every quotable
    margin is at most it. There is one canonical
    number to quote, and it is determined by the
    records, not chosen by the reporter. -/
theorem exactMargin_maximal
    {k m : Nat} {a b : BenchScore}
    (h : quotableMargin k m a b) :
    quotableMargin k (exactMargin a b) a b
      ∧ ∀ m', quotableMargin k m' a b →
          m' ≤ exactMargin a b :=
  ⟨exactMargin_quotable_of_quotable h,
    fun _ hm' => quotableMargin_le_exactMargin hm'⟩

/-- One step above the exact margin already fails
    as a bare headline margin whenever the guards
    hold, with no headline assumption needed: the
    ceiling is sharp from above as well. -/
theorem headlineMargin_succ_exactMargin_false
    {k : Nat} {a b : BenchScore}
    (hs : 0 < a.spent) (ha : 0 < b.accepted) :
    ¬ headlineMargin k (exactMargin a b + 1) a b := by
  intro h
  have hX : 0 < a.spent * b.accepted := Nat.mul_pos hs ha
  have hle : exactMargin a b + 1 + 1
      ≤ (b.spent * a.accepted) / (a.spent * b.accepted) :=
    (Nat.le_div_iff_mul_le hX).mpr h.2
  unfold exactMargin at hle
  omega

/-- A composed chain margin never exceeds the exact
    margin between the chain's endpoints: however
    many links a report composes, the endpoint
    records cap the quotable factor. -/
theorem quotableChain_compose_le_exact
    {k : Nat} {a b : BenchScore} {ms : List Nat}
    (h : QuotableChain k a ms b) :
    composeMargins ms ≤ exactMargin a b :=
  quotableMargin_le_exactMargin (quotableChain_endpoint h)

/-- No pair of quotable chains runs both ways
    between two records, even at different floors:
    "cheaper than" cannot be chained into a loop
    that quotes a factor in both directions. -/
theorem quotableChain_no_cycle
    {k₁ k₂ : Nat} {a b : BenchScore}
    {ms ns : List Nat}
    (h₁ : QuotableChain k₁ a ms b)
    (h₂ : QuotableChain k₂ b ns a) : False :=
  costBeats_asymm
    (quotableChain_endpoint h₁).1.1.2.2.2
    (quotableChain_endpoint h₂).1.1.2.2.2

/-- No quotable chain runs from a record back to
    itself: a record never headlines over itself,
    however many intermediate links are inserted. -/
theorem quotableChain_not_self
    {k : Nat} {a : BenchScore} {ms : List Nat} :
    ¬ QuotableChain k a ms a :=
  fun h => quotableChain_no_cycle h h

/-- A quotable chain's endpoints are distinct
    records. -/
theorem quotableChain_endpoints_ne
    {k : Nat} {a b : BenchScore} {ms : List Nat}
    (h : QuotableChain k a ms b) : a ≠ b :=
  fun heq => quotableChain_not_self (heq ▸ h)

/-- Concretely, and tightly: the Phase 197 endpoints
    (accepted 8 spent 8 against accepted 1 spent 8,
    budget 100) have exact margin 7 — eight times
    cheaper per accepted change. Margin 7 is
    quotable at floor 1 and maximal among quotable
    margins there, and margin 8 is not even a
    headline margin. -/
theorem exactMargin_concrete :
    exactMargin ⟨8, 8, 0, 8, 100, 10, 18⟩
        ⟨1, 1, 0, 8, 100, 10, 11⟩ = 7
      ∧ quotableMargin 1 7 ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩
      ∧ (∀ m, quotableMargin 1 m ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨1, 1, 0, 8, 100, 10, 11⟩ → m ≤ 7)
      ∧ ¬ headlineMargin 1 8 ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ := by
  have hq : quotableMargin 1 7 ⟨8, 8, 0, 8, 100, 10, 18⟩
      ⟨1, 1, 0, 8, 100, 10, 11⟩ := by
    simp [quotableMargin, headlineMargin,
      headlineWin, benchVerdict, costBeats]
  refine ⟨rfl, hq, ?_, ?_⟩
  · intro m hm
    have h := quotableMargin_le_exactMargin hm
    rwa [show exactMargin ⟨8, 8, 0, 8, 100, 10, 18⟩
        ⟨1, 1, 0, 8, 100, 10, 11⟩ = 7 from rfl] at h
  · intro h
    exact absurd h.2 (by decide)

#print axioms quotableMargin_le_exactMargin
#print axioms exactMargin_quotable_of_quotable
#print axioms exactMargin_maximal
#print axioms headlineMargin_succ_exactMargin_false
#print axioms quotableChain_compose_le_exact
#print axioms quotableChain_no_cycle
#print axioms quotableChain_not_self
#print axioms quotableChain_endpoints_ne
#print axioms exactMargin_concrete
