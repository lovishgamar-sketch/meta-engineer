import RunCompositionGate

/-! Phase 127: Segment chain gate — the two-segment
composition of Phase 126, scaled by induction to any
number of consecutive segments.

The measurable claim is 1,000 consecutive dependent
changes, but Phase 126 only composes two segments.
Quoting a long run from a two-segment lemma alone
would leave the actual aggregation — the place where
segments get dropped, reordered, reset, or quoted
against one segment's budget — outside the proof.

This phase defines the quotable N-segment aggregate.
`chainScore s l` folds Phase 126's `composeScore`
over the segment list starting from the empty run at
sealed value `s`, so every counted column is the sum
over all segments (`chain_accepted`,
`chain_violations`, `chain_budget`) and the sealed
start is `s` (`chain_sealedStart`). `chainLinked s l`
requires the first segment to start at `s` and every
later segment to start exactly where its predecessor
ended on the sealed measure — no resets anywhere in
the chain, not just between one pair.

Headline: if every segment in a linked chain passes
floor `k`, the whole chain passes floor
`l.length * k` (`chain_verdict`, by induction on the
list through `verdict_compose`), with the claim's own
shape as a corollary: 1,000 linked segments each
passing floor 1 compose to a floor-1000 pass
(`chain_1000`). A violation in any single segment,
anywhere in the list, fails the chain at every floor
(`chain_violation_fails`) — violations cannot be
buried mid-chain. The empty chain passes no positive
floor (`chain_empty_fails`), so length cannot be
padded with empty segments to reach the floor.

Honest scope, proved not just stated: the linkage
hypothesis is load-bearing at N scale too — an
unlinked two-segment list whose first segment
regressed the sealed measure still passes the
aggregate verdict (`unlinked_chain_hides_regression`),
so an aggregate pass without `chainLinked` plus
every segment's own verdict is unquotable, exactly as
Phase 126 warned for one pair. This phase proves the
aggregation arithmetic only: that the segments really
ran consecutively on dependent state, that the sealed
measure and tasks were sealed and rotated, and that
an independent oracle graded them, all remain TCB.
The v1 proposer is still synthetic, not a frontier
LLM; `chain_1000` is the shape of the claim, not a
claim that 1,000 such segments have been run, and no
lower-cost or superiority claim is made.
-/

/-- Every segment starts where its predecessor ended
    on the sealed measure, and the first starts at
    `s`. No resets anywhere in the chain. -/
def chainLinked (s : Nat) : List BenchScore → Prop
  | [] => True
  | a :: rest =>
      s = a.sealedStart ∧ chainLinked a.sealedFinal rest

/-- The N-segment aggregate: fold Phase 126
    composition over the list from the empty run at
    sealed value `s`. -/
def chainScore (s : Nat) (l : List BenchScore) :
    BenchScore :=
  l.foldl composeScore (emptyScore s)

/-- Summed accepted work over a segment list. -/
def totalAccepted (l : List BenchScore) : Nat :=
  (l.map BenchScore.accepted).sum

/-- Summed violations over a segment list. -/
def totalViolations (l : List BenchScore) : Nat :=
  (l.map BenchScore.violations).sum

/-- Summed budget over a segment list. -/
def totalBudget (l : List BenchScore) : Nat :=
  (l.map BenchScore.budget).sum

/-- The empty run passes floor 0: the base case every
    chain is built from, and nothing more. -/
theorem emptyScore_verdict (s : Nat) :
    benchVerdict 0 (emptyScore s) := by
  exact ⟨Nat.zero_le _, rfl, Nat.zero_le _,
    Nat.zero_le _, Nat.le_refl _⟩

/-- Induction engine: a passing accumulator extended
    by a linked list of passing segments passes the
    summed floor. Each step is exactly Phase 126's
    `verdict_compose`. -/
theorem foldl_chain_verdict {kAcc k : Nat}
    {acc : BenchScore} {l : List BenchScore}
    (hacc : benchVerdict kAcc acc)
    (hlink : chainLinked acc.sealedFinal l)
    (hall : ∀ a ∈ l, benchVerdict k a) :
    benchVerdict (kAcc + l.length * k)
      (l.foldl composeScore acc) := by
  induction l generalizing acc kAcc with
  | nil => simpa using hacc
  | cons a rest ih =>
    obtain ⟨hlink1, hlink2⟩ := hlink
    have ha : benchVerdict k a := hall a (by simp)
    have hcomp : benchVerdict (kAcc + k)
        (composeScore acc a) :=
      verdict_compose hacc ha hlink1
    have hrest := ih hcomp hlink2
      (fun b hb => hall b (List.mem_cons_of_mem a hb))
    simp only [List.length_cons, List.foldl_cons]
    have heq : kAcc + (rest.length + 1) * k
        = kAcc + k + rest.length * k := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    rw [heq]
    exact hrest

/-- Headline: a linked chain whose every segment
    passes floor `k` passes floor `l.length * k` as
    one aggregate — summed accepted work, summed
    budget, zero violations, sealed measure never
    reset and not regressed end to end. -/
theorem chain_verdict {k s : Nat}
    {l : List BenchScore}
    (hlink : chainLinked s l)
    (hall : ∀ a ∈ l, benchVerdict k a) :
    benchVerdict (l.length * k) (chainScore s l) := by
  have h := foldl_chain_verdict
    (emptyScore_verdict s) hlink hall
  simpa [chainScore] using h

/-- The measurable claim's shape: 1,000 linked
    segments, each passing floor 1 on its own,
    compose to a single floor-1000 pass. This is the
    form a real run must take; it does not assert
    such a run has happened. -/
theorem chain_1000 {s : Nat} {l : List BenchScore}
    (hlen : l.length = 1000)
    (hlink : chainLinked s l)
    (hall : ∀ a ∈ l, benchVerdict 1 a) :
    benchVerdict 1000 (chainScore s l) := by
  have h := chain_verdict hlink hall
  simpa [hlen] using h

/-- Any additive column of the fold is the
    accumulator's column plus the sum over the list:
    aggregation invents nothing and drops nothing. -/
theorem foldl_field (f : BenchScore → Nat)
    (hf : ∀ a b, f (composeScore a b) = f a + f b)
    (acc : BenchScore) (l : List BenchScore) :
    f (l.foldl composeScore acc)
      = f acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons,
      List.sum_cons]
    rw [ih, hf]
    omega

/-- Chain accepted work is exactly the sum over
    segments: no segment counted twice, none invented
    by aggregation. -/
theorem chain_accepted (s : Nat)
    (l : List BenchScore) :
    (chainScore s l).accepted = totalAccepted l := by
  have h := foldl_field BenchScore.accepted
    (fun a b => rfl) (emptyScore s) l
  simpa [chainScore, totalAccepted, emptyScore] using h

/-- Chain violations are exactly the sum over
    segments. -/
theorem chain_violations (s : Nat)
    (l : List BenchScore) :
    (chainScore s l).violations
      = totalViolations l := by
  have h := foldl_field BenchScore.violations
    (fun a b => rfl) (emptyScore s) l
  simpa [chainScore, totalViolations, emptyScore]
    using h

/-- Chain budget is exactly the sum over segments:
    summed work may not be quoted against a single
    segment's budget, however long the chain. -/
theorem chain_budget (s : Nat)
    (l : List BenchScore) :
    (chainScore s l).budget = totalBudget l := by
  have h := foldl_field BenchScore.budget
    (fun a b => rfl) (emptyScore s) l
  simpa [chainScore, totalBudget, emptyScore] using h

/-- The chain's sealed start is the declared start
    `s`, however many segments follow. -/
theorem chain_sealedStart (s : Nat)
    (l : List BenchScore) :
    (chainScore s l).sealedStart = s := by
  have h : ∀ (acc : BenchScore) (l : List BenchScore),
      (l.foldl composeScore acc).sealedStart
        = acc.sealedStart := by
    intro acc l
    induction l generalizing acc with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      exact rfl
  have := h (emptyScore s) l

  simpa [chainScore, emptyScore] using this

/-- One member's column never exceeds the summed
    column: nothing is averaged away in a long list. -/
theorem member_le_total (f : BenchScore → Nat)
    {a : BenchScore} {l : List BenchScore}
    (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have := ih hmem
      omega

/-- A violation in any one segment, anywhere in the
    chain, fails the whole chain at every floor. A
    bad segment cannot be buried in a long list. -/
theorem chain_violation_fails {k s : Nat}
    {a : BenchScore} {l : List BenchScore}
    (ha : a ∈ l) (hv : 0 < a.violations) :
    ¬ benchVerdict k (chainScore s l) := by
  intro hpass
  have h1 : (chainScore s l).violations = 0 := hpass.2.1
  rw [chain_violations] at h1
  have h2 := member_le_total BenchScore.violations ha
  unfold totalViolations at h1
  omega

/-- The empty chain is the empty run. -/
theorem chain_empty (s : Nat) :
    chainScore s [] = emptyScore s := rfl

/-- Padding with no segments reaches no positive
    floor: chain length alone is not work. -/
theorem chain_empty_fails (k s : Nat) :
    ¬ benchVerdict (k + 1) (chainScore s []) := by
  intro hpass
  have h1 : k + 1 ≤ (chainScore s []).accepted :=
    hpass.1
  simp [chainScore, emptyScore] at h1

/-- Why linkage is a hypothesis, not decoration, at
    list scale: without it, a first segment that
    regressed the sealed measure 10 → 5 followed by a
    segment reset to start at 0 passes the aggregate
    floor-2 verdict. The reset hides the regression,
    so an unlinked aggregate is unquotable. -/
theorem unlinked_chain_hides_regression :
    ¬ chainLinked 10
        [⟨1, 1, 0, 1, 5, 10, 5⟩, ⟨1, 1, 0, 1, 5, 0, 10⟩]
    ∧ benchVerdict 2
        (chainScore 10
          [⟨1, 1, 0, 1, 5, 10, 5⟩,
           ⟨1, 1, 0, 1, 5, 0, 10⟩]) := by
  constructor
  · simp [chainLinked]
  · unfold benchVerdict chainScore composeScore
      emptyScore
    decide

/-- Concrete: three linked segments, sealed
    10 → 15 → 20 → 25, each passing floor 1, compose
    to a floor-3 pass with accepted 3 against summed
    budget 15 — the consecutive-changes claim at toy
    scale, through the same induction `chain_1000`
    uses. -/
theorem chain_concrete :
    chainLinked 10
        [⟨1, 1, 0, 2, 5, 10, 15⟩, ⟨1, 1, 0, 2, 5, 15, 20⟩,
         ⟨1, 1, 0, 2, 5, 20, 25⟩]
    ∧ benchVerdict 3
        (chainScore 10
          [⟨1, 1, 0, 2, 5, 10, 15⟩,
           ⟨1, 1, 0, 2, 5, 15, 20⟩,
           ⟨1, 1, 0, 2, 5, 20, 25⟩])
    ∧ (chainScore 10
          [⟨1, 1, 0, 2, 5, 10, 15⟩,
           ⟨1, 1, 0, 2, 5, 15, 20⟩,
           ⟨1, 1, 0, 2, 5, 20, 25⟩]).budget = 15 := by
  refine ⟨by simp [chainLinked], ?_, by
    unfold chainScore composeScore emptyScore; decide⟩
  have h := chain_verdict (k := 1) (s := 10)
    (l := [⟨1, 1, 0, 2, 5, 10, 15⟩,
           ⟨1, 1, 0, 2, 5, 15, 20⟩,
           ⟨1, 1, 0, 2, 5, 20, 25⟩])
    (by simp [chainLinked])
    (by intro a ha
        simp only [List.mem_cons, List.not_mem_nil,
          or_false]
          at ha
        rcases ha with rfl | rfl | rfl <;>
          unfold benchVerdict <;> decide)
  simpa using h
