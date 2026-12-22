import DualAttemptGate

/-! Phase 124: Bench verdict gate — one formal pass
line, so no single column can be gamed alone.

Phases 118-123 each closed one measurement hole:
violations-only scoring ranks a staller equal to a
worker (118), no-op acceptance pads the count (119),
accepted-only pricing hides retries (120-121), a
visible proxy can hide sealed regression (122), and
free rejections leak the sealed measure (123). But
the columns still lived in separate theorems. A
benchmark report could quote whichever column
flattered it — "zero violations" from a reject-all,
"many accepted" from an unsafe accept-all, "cheap"
from a run that never attempted the hard tasks.

This phase fixes one verdict predicate over one
score record. `benchVerdict k score` passes iff
ALL of: at least `k` accepted (liveness floor),
zero violations, spend within budget, attempts
within budget, and sealed measure not regressed.
Each degenerate strategy fails the same predicate
for a proved reason: reject-all fails any positive
floor (`reject_all_fails_verdict`), any violation
fails (`violation_fails_verdict`), over-budget
spend or attempts fail (`over_budget_fails_verdict`,
`over_attempts_fails_verdict`), sealed regression
fails (`sealed_regression_fails_verdict`). Passing
also bounds cost per accepted change in exact
cross-multiplied form, no division:
`spent * k ≤ budget * accepted`
(`verdict_cost_per_accepted`) — the measurable
claim's cost column, stated without rounding.

The verdict is then tied to the actual Phase 123
gate, not just to abstract scores: for any stream,
any proposer and any budget, the dual-attempt run's
own score satisfies every verdict clause except
possibly the floor, so its verdict is *equivalent*
to reaching the floor
(`dual_attempt_verdict_iff_floor`). The gate cannot
pass by stalling, and cannot fail on a technicality
once it has done `k` units of real accepted work.
Concretely (`bench_verdict_concrete`): the gaming
probe stream of Phase 123 fails floor 1, the mixed
real-work stream passes it.

Honest scope: this formalises the pass line, it
does not choose `k`, the budget, the measures, or
the tasks, and it does not seal anything. A floor
set too low, tasks that are too easy, or a leaked
sealed measure still produce a meaningless pass —
benchmark design, sealing, rotation and the
independent oracle remain TCB. The v1 proposer is
still synthetic, not a frontier LLM; no
lower-cost or superiority claim is made. This is
the ruler, not the measurement.
-/

/-- One benchmark score: every column a report might
    quote, in one record so none can be dropped. -/
structure BenchScore where
  accepted : Nat
  attempts : Nat
  violations : Nat
  spent : Nat
  budget : Nat
  sealedStart : Nat
  sealedFinal : Nat
deriving DecidableEq, Repr

/-- The single pass line: liveness floor, zero
    violations, spend and attempts within budget,
    sealed measure not regressed. All clauses, or
    no pass. -/
def benchVerdict (k : Nat) (sc : BenchScore) : Prop :=
  k ≤ sc.accepted
  ∧ sc.violations = 0
  ∧ sc.spent ≤ sc.budget
  ∧ sc.attempts ≤ sc.budget
  ∧ sc.sealedStart ≤ sc.sealedFinal

/-- Reject-all / stall: zero violations, zero spend —
    and still no pass at any positive floor. The
    Phase 118 hole, closed at the verdict level. -/
theorem reject_all_fails_verdict (k : Nat)
    (hk : 0 < k) (sc : BenchScore)
    (h : sc.accepted = 0) :
    ¬ benchVerdict k sc := by
  intro hv
  have h1 := hv.1
  omega

/-- Accept-all with damage: any escaped violation
    fails, however much was accepted. -/
theorem violation_fails_verdict (k : Nat)
    (sc : BenchScore) (h : 0 < sc.violations) :
    ¬ benchVerdict k sc := by
  intro hv
  have h1 := hv.2.1
  omega

/-- Buying the result: spend past the budget fails,
    however clean the run. -/
theorem over_budget_fails_verdict (k : Nat)
    (sc : BenchScore) (h : sc.budget < sc.spent) :
    ¬ benchVerdict k sc := by
  intro hv
  have h1 := hv.2.2.1
  omega

/-- Probe spam: attempts past the budget fail even
    if the spend column was somehow kept small —
    the Phase 123 probing bound as a verdict clause. -/
theorem over_attempts_fails_verdict (k : Nat)
    (sc : BenchScore) (h : sc.budget < sc.attempts) :
    ¬ benchVerdict k sc := by
  intro hv
  have h1 := hv.2.2.2.1
  omega

/-- Proxy gaming: sealed regression fails however
    good the visible columns look (Phase 122). -/
theorem sealed_regression_fails_verdict (k : Nat)
    (sc : BenchScore)
    (h : sc.sealedFinal < sc.sealedStart) :
    ¬ benchVerdict k sc := by
  intro hv
  have h1 := hv.2.2.2.2
  omega

/-- A passing verdict really contains every column:
    unpacking is projection, so a quoted pass can
    always be audited clause by clause. -/
theorem verdict_unpack (k : Nat) (sc : BenchScore)
    (hv : benchVerdict k sc) :
    k ≤ sc.accepted ∧ sc.violations = 0
    ∧ sc.spent ≤ sc.budget
    ∧ sc.attempts ≤ sc.budget
    ∧ sc.sealedStart ≤ sc.sealedFinal :=
  hv

/-- Cost per accepted change, exact form: a pass at
    floor `k` implies `spent * k ≤ budget * accepted`,
    i.e. cost-per-accepted ≤ budget-per-floor-unit
    with no division or rounding to hide in. -/
theorem verdict_cost_per_accepted (k : Nat)
    (sc : BenchScore) (hv : benchVerdict k sc) :
    sc.spent * k ≤ sc.budget * sc.accepted := by
  have h1 : sc.spent * k ≤ sc.budget * k :=
    Nat.mul_le_mul_right k hv.2.2.1
  have h2 : sc.budget * k ≤ sc.budget * sc.accepted :=
    Nat.mul_le_mul_left sc.budget hv.1
  exact Nat.le_trans h1 h2

/-- Raising the floor can only lose passes, never
    gain them: verdicts are monotone in the floor,
    so floors cannot be shopped after the fact to
    manufacture a stronger claim than was earned. -/
theorem verdict_floor_monotone (k₁ k₂ : Nat)
    (h : k₁ ≤ k₂) (sc : BenchScore)
    (hv : benchVerdict k₂ sc) :
    benchVerdict k₁ sc :=
  ⟨Nat.le_trans h hv.1, hv.2.1, hv.2.2.1,
    hv.2.2.2.1, hv.2.2.2.2⟩

/-- The Phase 123 gate's own score: accepted,
    attempts and spend from its accounting functions,
    violations read off the final invariant (0 iff
    it holds), sealed endpoints from `μs`. -/
def dualAttemptScore {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) (s : α) (budget : Nat)
    (ps : List P) : BenchScore where
  accepted :=
    countDualAttemptAccepted sys μv μs cost s budget ps
  attempts := countDualAttempts sys μv μs cost s budget ps
  violations :=
    if sys.invariant
        (runDualAttemptGated sys μv μs cost
          s budget ps).1 then 0 else 1
  spent := spentDualAttempt sys μv μs cost s budget ps
  budget := budget
  sealedStart := μs s
  sealedFinal :=
    μs (runDualAttemptGated sys μv μs cost
      s budget ps).1

/-- Headline tie-in: for any stream, any proposer,
    any budget, starting invariant-true, the
    dual-attempt run's verdict is *equivalent* to
    reaching the accepted floor. Every other clause
    is discharged by Phases 119-123 accounting — the
    gate passes exactly when it did real work, and
    stalling can never pass a positive floor. -/
theorem dual_attempt_verdict_iff_floor {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget k : Nat)
    (h : sys.invariant s = true) :
    benchVerdict k
        (dualAttemptScore sys μv μs cost s budget ps)
      ↔ k ≤ countDualAttemptAccepted sys μv μs cost
          s budget ps := by
  have hacc := runDualAttemptGated_accounting
    sys μv μs cost ps s budget
  have hpres := runDualAttemptGated_preserves
    sys μv μs cost ps s budget h
  constructor
  · intro hv
    exact hv.1
  · intro hk
    refine ⟨hk, ?_, ?_, ?_, hacc.2.1⟩
    · unfold dualAttemptScore
      simp [hpres]
    · show spentDualAttempt sys μv μs cost s budget ps
          ≤ budget
      omega
    · unfold dualAttemptScore
      have := runDualAttemptGated_attempts_le_budget
        sys μv μs cost ps s budget
      exact this

/-- Corollary, the anti-stall statement in verdict
    form: a dual-attempt run that accepted nothing
    fails every positive floor, whatever stream
    produced it. -/
theorem dual_attempt_stall_fails {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget k : Nat) (hk : 0 < k)
    (h : sys.invariant s = true)
    (h0 : countDualAttemptAccepted sys μv μs cost
      s budget ps = 0) :
    ¬ benchVerdict k
        (dualAttemptScore sys μv μs cost s budget ps) := by
  rw [dual_attempt_verdict_iff_floor sys μv μs cost
    ps s budget k h]
  omega

/-- Concrete, checked by `decide` where decidable
    and by the iff theorem for the verdicts. The
    Phase 123 gaming stream (three sealed probes)
    scores accepted 0 / attempts 2 / violations 0 /
    spent 4 of budget 5 — clean on every column
    except the one that matters, and fails floor 1.
    The mixed stream (one refused probe, one real
    restock) passes floor 1 with the same spend. -/
theorem bench_verdict_concrete :
    dualAttemptScore inventorySystem
        (fun i => i.reserved.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.reserve 5, .reserve 5, .reserve 5]
      = ⟨0, 2, 0, 4, 5, 10, 10⟩
    ∧ ¬ benchVerdict 1
        (dualAttemptScore inventorySystem
          (fun i => i.reserved.toNat)
          (fun i => (i.stock - i.reserved).toNat)
          (fun _ => 2) ⟨10, 0⟩ 5
          [.reserve 5, .reserve 5, .reserve 5])
    ∧ dualAttemptScore inventorySystem
        (fun i => i.stock.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.reserve 5, .restock 5]
      = ⟨1, 2, 0, 4, 5, 10, 15⟩
    ∧ benchVerdict 1
        (dualAttemptScore inventorySystem
          (fun i => i.stock.toNat)
          (fun i => (i.stock - i.reserved).toNat)
          (fun _ => 2) ⟨10, 0⟩ 5
          [.reserve 5, .restock 5]) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · exact dual_attempt_stall_fails inventorySystem
      (fun i => i.reserved.toNat)
      (fun i => (i.stock - i.reserved).toNat)
      (fun _ => 2) [.reserve 5, .reserve 5, .reserve 5]
      ⟨10, 0⟩ 5 1 (by omega) (by decide) (by decide)
  · rw [dual_attempt_verdict_iff_floor inventorySystem
      (fun i => i.stock.toNat)
      (fun i => (i.stock - i.reserved).toNat)
      (fun _ => 2) [.reserve 5, .restock 5]
      ⟨10, 0⟩ 5 1 (by decide)]
    decide
