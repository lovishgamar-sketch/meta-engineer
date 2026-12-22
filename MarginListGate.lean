import MarginChainGate

/-! Phase 197: Margin list gate — a reporting
chain of any length collapses to one exact
endpoint factor.

Phase 196 composed two quotable margins (and, by
hand, three). Real reporting chains are not
bounded at three links: this year's system over
last year's, over the year before, over the
original baseline, and so on. This phase removes
the bound. `composeMargins` folds a list of link
margins into one margin, and its factor is
exactly the product of the link factors
(`composeMargins_succ`): no link is dropped, no
factor is invented, and regrouping a chain
changes nothing (`composeMargins_append` — the
factor of a concatenated chain is the product of
the two subchain factors). `QuotableChain` is the
chain itself as data: a nonempty sequence of
records where every adjacent pair carries a
quotable margin at one floor. Every such chain,
however long, collapses to a single quotable
margin between its endpoints at the composed
factor (`quotableChain_endpoint`), by induction
on Phase 196's two-link composition — the
winner-spend guard comes from the first link and
the baseline-acceptance guard from the last, so
length cannot launder a vacuous link into a
quotable endpoint. The composed margin dominates
every individual link (`composeMargins_mem_le`)
and the naive sum of all links
(`composeMargins_ge_sum`), and a chain whose
every link at least doubles (margin at least 1)
has factor at least `2 ^ length`
(`composeMargins_factor_ge_pow`): exponential
endpoint claims require exponentially many
genuine links, each individually quotable.
Concretely three doubling links (cost per
accepted change 1, 2, 4, 8) compose to quotable
margin 7 between the endpoints — eight times
cheaper, exactly — and margin 8 does not hold
(`marginList_concrete`).

Honest scope: bookkeeping over score records, as
in Phases 190-196. Same sealed tasks across every
link, one honest spend unit, faithful counts, a
real frontier baseline rather than a strawman, a
complete trial list, sealing, and the independent
oracle remain benchmark TCB; a long chain across
different task sets or budgets would still be
quoting records the predicate cannot see. The v1
proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim
is made. -/

/-- Compose a list of link margins into one
    margin: the empty chain is margin 0 (factor
    1), and each link multiplies the factor. -/
def composeMargins : List Nat → Nat
  | [] => 0
  | m :: ms => (m + 1) * (composeMargins ms + 1) - 1

/-- The composed factor is exactly the product of
    the link factors: composition neither drops a
    link nor invents factor. -/
theorem composeMargins_succ (ms : List Nat) :
    composeMargins ms + 1
      = (ms.map fun m => m + 1).prod := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have hpos : 0 < (m + 1) * (composeMargins ms + 1) :=
      Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos _)
    simp only [composeMargins, List.map_cons, List.prod_cons]
    rw [← ih]
    omega

/-- Regrouping a chain changes nothing: the factor
    of a concatenated chain is the product of the
    two subchain factors, so where a report draws
    its brackets cannot inflate the endpoint. -/
theorem composeMargins_append (ms ns : List Nat) :
    composeMargins (ms ++ ns) + 1
      = (composeMargins ms + 1)
        * (composeMargins ns + 1) := by
  rw [composeMargins_succ, composeMargins_succ,
    composeMargins_succ, List.map_append, List.prod_append]

/-- The composed margin dominates the naive sum of
    all link margins: adding margins understates a
    sound chain at every length, as it did for two
    links in Phase 196. -/
theorem composeMargins_ge_sum (ms : List Nat) :
    ms.sum ≤ composeMargins ms := by
  induction ms with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    have h := composed_margin_ge_add m (composeMargins ms)
    simp only [List.sum_cons, composeMargins]
    omega

/-- The composed margin dominates every individual
    link: no single link can be quoted louder than
    the whole chain that contains it. -/
theorem composeMargins_mem_le {m : Nat} {ms : List Nat}
    (hm : m ∈ ms) : m ≤ composeMargins ms := by
  induction ms with
  | nil => simp at hm
  | cons n ms ih =>
    simp only [composeMargins]
    rcases List.mem_cons.mp hm with rfl | hm'
    · have h : m + 1 ≤ (m + 1) * (composeMargins ms + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    · have h1 := ih hm'
      have h2 : composeMargins ms + 1
          ≤ (n + 1) * (composeMargins ms + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
      omega

/-- A chain whose every link at least doubles
    (margin at least 1) has endpoint factor at
    least `2 ^ length`: an exponential headline
    requires exponentially many genuine, individually
    quotable links — there is no shortcut link. -/
theorem composeMargins_factor_ge_pow {ms : List Nat}
    (h : ∀ m ∈ ms, 1 ≤ m) :
    2 ^ ms.length ≤ composeMargins ms + 1 := by
  induction ms with
  | nil => simp [composeMargins]
  | cons m ms ih =>
    have hm : 1 ≤ m := h m List.mem_cons_self
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem m hx))
    have hpos : 0 < (m + 1) * (composeMargins ms + 1) :=
      Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos _)
    simp only [List.length_cons, composeMargins]
    calc 2 ^ (ms.length + 1)
        = 2 * 2 ^ ms.length := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (m + 1) * (composeMargins ms + 1) :=
          Nat.mul_le_mul (by omega) htail
      _ = (m + 1) * (composeMargins ms + 1) - 1 + 1 := by
          omega

/-- A quotable chain: a nonempty sequence of links,
    each a quotable margin at the same floor,
    from the first record to the last. The empty
    chain is excluded by construction — a record
    does not headline over itself. -/
inductive QuotableChain (k : Nat) :
    BenchScore → List Nat → BenchScore → Prop where
  | one {m : Nat} {a b : BenchScore} :
      quotableMargin k m a b → QuotableChain k a [m] b
  | cons {m : Nat} {ms : List Nat} {a b c : BenchScore} :
      quotableMargin k m a b → QuotableChain k b ms c →
      QuotableChain k a (m :: ms) c

/-- Every quotable chain, however long, collapses
    to one quotable margin between its endpoints
    at exactly the composed factor. Length cannot
    launder a vacuous link: the guards are inherited
    from the first and last links. -/
theorem quotableChain_endpoint {k : Nat} {a b : BenchScore}
    {ms : List Nat} (h : QuotableChain k a ms b) :
    quotableMargin k (composeMargins ms) a b := by
  induction h with
  | one hlink =>
    simpa [composeMargins] using hlink
  | cons hlink _ ih =>
    exact quotableMargin_trans hlink ih

/-- A quotable chain has at least one link: there
    is no zero-link headline. -/
theorem quotableChain_nonempty {k : Nat} {a b : BenchScore}
    {ms : List Nat} (h : QuotableChain k a ms b) :
    ms ≠ [] := by
  cases h <;> simp

/-- Chains concatenate: a chain to a middle record
    followed by a chain from it is one chain whose
    margins append, so subchain reporting and
    whole-chain reporting are the same claim. -/
theorem quotableChain_append {k : Nat} {a b c : BenchScore}
    {ms ns : List Nat} (h1 : QuotableChain k a ms b)
    (h2 : QuotableChain k b ns c) :
    QuotableChain k a (ms ++ ns) c := by
  induction h1 with
  | one hlink => exact QuotableChain.cons hlink h2
  | cons hlink _ ih => exact QuotableChain.cons hlink (ih h2)

/-- Concretely, and tightly: four records with cost
    per accepted change 1, 2, 4, 8 (accepted 8/4/2/1,
    each spent 8, budget 100) form three doubling
    links, each quotable margin 1 at floor 1. The
    chain collapses to quotable margin 7 between
    the endpoints — eight times cheaper per accepted
    change, exactly the product of the three link
    factors — and margin 8 does not hold. -/
theorem marginList_concrete :
    QuotableChain 1 ⟨8, 8, 0, 8, 100, 10, 18⟩ [1, 1, 1]
        ⟨1, 1, 0, 8, 100, 10, 11⟩
      ∧ composeMargins [1, 1, 1] = 7
      ∧ quotableMargin 1 7 ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩
      ∧ ¬ headlineMargin 1 8 ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ := by
  have h1 : quotableMargin 1 1 ⟨8, 8, 0, 8, 100, 10, 18⟩
      ⟨4, 4, 0, 8, 100, 10, 14⟩ := by
    simp [quotableMargin, headlineMargin,
      headlineWin, benchVerdict, costBeats]
  have h2 : quotableMargin 1 1 ⟨4, 4, 0, 8, 100, 10, 14⟩
      ⟨2, 2, 0, 8, 100, 10, 12⟩ := by
    simp [quotableMargin, headlineMargin,
      headlineWin, benchVerdict, costBeats]
  have h3 : quotableMargin 1 1 ⟨2, 2, 0, 8, 100, 10, 12⟩
      ⟨1, 1, 0, 8, 100, 10, 11⟩ := by
    simp [quotableMargin, headlineMargin,
      headlineWin, benchVerdict, costBeats]
  have hchain : QuotableChain 1 ⟨8, 8, 0, 8, 100, 10, 18⟩
      [1, 1, 1] ⟨1, 1, 0, 8, 100, 10, 11⟩ :=
    QuotableChain.cons h1
      (QuotableChain.cons h2 (QuotableChain.one h3))
  refine ⟨hchain, rfl, ?_, ?_⟩
  · have h := quotableChain_endpoint hchain
    rwa [show composeMargins [1, 1, 1] = 7 from rfl] at h
  · intro h
    exact absurd h.2 (by decide)

#print axioms composeMargins_succ
#print axioms composeMargins_append
#print axioms composeMargins_ge_sum
#print axioms composeMargins_mem_le
#print axioms composeMargins_factor_ge_pow
#print axioms quotableChain_endpoint
#print axioms quotableChain_nonempty
#print axioms quotableChain_append
#print axioms marginList_concrete
