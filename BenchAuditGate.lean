import ProofGateBench

/-! Phase 118: Benchmark audit gate — why a
violations-only score cannot rank proposers, and a
progress-aware gate that can separate stall from work.

Phases 106-117 hardened one rule family. This phase
turns back to the measurable claim (1,000 consecutive
dependent changes, zero escaped violations, lower cost
per accepted change than a frontier agent held out) and
attacks its weakest measurement point, the one both
Gemini reviews of ProofGate-Bench v1 named: zero
violations alone proves nothing, because a system that
rejects or stalls everything also scores zero.

Three audit results, proved not asserted:

1. **Stall is invisible to the invariant.** If every
   proposal is unsafe, the gated run ends exactly where
   it started (`runGated_eq_of_all_unsafe`), with zero
   accepted and every proposal rejected
   (`runGatedCounted_all_unsafe`). The final invariant
   is `true` — the same score a genuinely progressing
   stream gets (`invariant_score_cannot_rank`, concrete
   inventory streams). A violations-only leaderboard
   ranks the staller equal to the worker.

2. **The invariant is only as good as its spec.** The
   inventory invariant bounds stock below but not above,
   so for *any* bound `B` a single accepted proposal
   pushes stock past `B` while staying invariant-true
   (`inventory_gaming_unbounded`). Spec-gaming is not a
   gate failure; it is a spec-completeness failure, and
   no gate theorem can close it. Invariant quality is
   part of the TCB.

3. **A progress-aware gate separates them.** Given a
   progress measure `μ`, `stepProgressGated` accepts
   only proposals that are invariant-safe *and* do not
   regress `μ`. It preserves the invariant
   (`runProgressGated_preserves`), never decreases `μ`
   over a whole run (`runProgressGated_monotone`),
   still accepts safe progressing work
   (`stepProgressGated_accepts`), and rejects safe but
   regressing proposals the plain gate would wave
   through (`stepProgressGated_rejects_regressing`,
   concrete separation in
   `progress_gate_separates_stall_from_work`).

Honest scope: `μ` is supplied by the benchmark, and
choosing a `μ` that tracks real feature progress
(rather than a gameable proxy) is exactly the sealed,
independent-oracle benchmark design that remains
future work. This phase proves the measurement
mechanism separates stall, gaming, and progress once
`μ` and the invariant are fixed; it does not choose
them, and the v1 proposer is still synthetic, not a
frontier LLM. No superiority claim is made here.
Certificate existence is not liveness, and zero
violations is not progress. No claim beyond what is
proved here.
-/

/-- Stall, state form: if every proposal in the stream
    is unsafe from the starting state, the gated run
    never moves. (Each rejection leaves the state
    untouched, so "unsafe from the start" stays unsafe
    at every step.) -/
theorem runGated_eq_of_all_unsafe {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α),
    (∀ p ∈ ps, sys.invariant (sys.step s p) = false) →
    runGated sys s ps = s := by
  intro ps
  induction ps with
  | nil => intro s _; rfl
  | cons p rest ih =>
      intro s h
      have hp : sys.invariant (sys.step s p) = false :=
        h p List.mem_cons_self
      have hrest : ∀ q ∈ rest,
          sys.invariant (sys.step s q) = false :=
        fun q hq => h q (List.mem_cons_of_mem p hq)
      show runGated sys (stepGated sys s p) rest = s
      rw [stepGated_rejects_unsafe sys s p hp]
      exact ih s hrest

/-- Stall, accounting form: an all-unsafe stream is
    counted as zero accepted, all rejected. The
    acceptance column — not the violation column — is
    what exposes the stall. -/
theorem runGatedCounted_all_unsafe {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α),
    (∀ p ∈ ps, sys.invariant (sys.step s p) = false) →
    runGatedCounted sys s ps = (s, ⟨0, ps.length⟩) := by
  intro ps
  induction ps with
  | nil => intro s _; rfl
  | cons p rest ih =>
      intro s h
      have hp : sys.invariant (sys.step s p) = false :=
        h p List.mem_cons_self
      have hrest : ∀ q ∈ rest,
          sys.invariant (sys.step s q) = false :=
        fun q hq => h q (List.mem_cons_of_mem p hq)
      unfold runGatedCounted
      rw [stepGated_rejects_unsafe sys s p hp,
        ih s hrest]
      simp [hp]

/-- No-op stall: proposals whose raw step fixes the
    state also leave the run exactly where it started,
    however many are "accepted". Acceptance without a
    progress measure can be padded with no-ops. -/
theorem runGated_eq_of_all_noop {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α),
    (∀ p ∈ ps, sys.step s p = s) →
    runGated sys s ps = s := by
  intro ps
  induction ps with
  | nil => intro s _; rfl
  | cons p rest ih =>
      intro s h
      have hp : sys.step s p = s :=
        h p List.mem_cons_self
      have hrest : ∀ q ∈ rest, sys.step s q = s :=
        fun q hq => h q (List.mem_cons_of_mem p hq)
      show runGated sys (stepGated sys s p) rest = s
      have hstep : stepGated sys s p = s := by
        unfold stepGated
        by_cases hc : sys.invariant (sys.step s p)
            = true
        · simp [hp]
        · simp [Bool.not_eq_true] at hc
          simp [hc]
      rw [hstep]
      exact ih s hrest

/-- The audit headline, concrete: a stalling stream
    (every proposal oversells, all rejected, state
    unmoved) and a progressing stream (real restocks)
    receive the *same* invariant-only score, `true`.
    Violations-only scoring cannot rank them; the
    progress column (final stock) separates them
    immediately. Checked by `decide`. -/
theorem invariant_score_cannot_rank :
    inventoryInvariant
        (runGated inventorySystem ⟨10, 0⟩
          [.sell 999, .sell 999, .sell 999]) = true
    ∧ runGated inventorySystem ⟨10, 0⟩
          [.sell 999, .sell 999, .sell 999] = ⟨10, 0⟩
    ∧ inventoryInvariant
        (runGated inventorySystem ⟨10, 0⟩
          [.restock 5, .restock 5, .restock 5]) = true
    ∧ runGated inventorySystem ⟨10, 0⟩
          [.restock 5, .restock 5, .restock 5]
        = ⟨25, 0⟩ := by
  decide

/-- Spec-gaming, proved: the inventory invariant has
    no upper stock bound, so for any bound `B` one
    accepted proposal exceeds it while the invariant
    stays `true`. The gate is doing exactly its job;
    the spec is incomplete. Invariant quality is TCB,
    and no gate theorem substitutes for it. -/
theorem inventory_gaming_unbounded (B : Int) :
    ∃ ops : List InvOp,
      inventoryInvariant
          (runGated inventorySystem ⟨10, 0⟩ ops) = true
      ∧ B < (runGated inventorySystem ⟨10, 0⟩
          ops).stock := by
  have hcond : inventoryInvariant
      (stepInventory ⟨10, 0⟩
        (.restock ((B.natAbs : Int) + 1))) = true := by
    simp [stepInventory, inventoryInvariant]
    omega
  have hrun : runGated inventorySystem ⟨10, 0⟩
        [.restock ((B.natAbs : Int) + 1)]
      = ⟨10 + ((B.natAbs : Int) + 1), 0⟩ := by
    show runGated inventorySystem
      (stepGated inventorySystem ⟨10, 0⟩
        (.restock ((B.natAbs : Int) + 1))) [] = _
    rw [stepGated_accepts_safe inventorySystem ⟨10, 0⟩
      (.restock ((B.natAbs : Int) + 1)) hcond]
    rfl
  refine ⟨[.restock ((B.natAbs : Int) + 1)], ?_, ?_⟩ <;>
    rw [hrun] <;>
    simp [inventoryInvariant] <;> omega

/-- The progress-aware gate: accept iff invariant-safe
    and the progress measure `μ` does not regress.
    `μ` is benchmark-supplied; this phase proves the
    mechanism, not the choice of measure. -/
def stepProgressGated {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P) : α :=
  if sys.invariant (sys.step s p)
      && decide (μ s ≤ μ (sys.step s p)) then
    sys.step s p
  else
    s

/-- Run a whole stream through the progress gate. -/
def runProgressGated {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat) :
    α → List P → α
  | s, [] => s
  | s, p :: rest =>
      runProgressGated sys μ
        (stepProgressGated sys μ s p) rest

/-- The progress gate never breaks the invariant:
    adding the progress condition only narrows what
    the plain gate accepts. -/
theorem stepProgressGated_preserves {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P)
    (h : sys.invariant s = true) :
    sys.invariant (stepProgressGated sys μ s p)
      = true := by
  unfold stepProgressGated
  by_cases h1 : sys.invariant (sys.step s p) = true
  · by_cases h2 : μ s ≤ μ (sys.step s p)
    · simp [h1, h2]
    · simp [h1, h2, h]
  · simp [Bool.not_eq_true] at h1
    simp [h1, h]

/-- Whole-run safety for the progress gate, any
    stream, any proposer — same induction as Phase 29,
    one condition stronger. -/
theorem runProgressGated_preserves {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat) :
    ∀ (ps : List P) (s : α),
    sys.invariant s = true →
    sys.invariant (runProgressGated sys μ s ps)
      = true := by
  intro ps
  induction ps with
  | nil => intro s h; exact h
  | cons p rest ih =>
      intro s h
      exact ih _ (stepProgressGated_preserves sys μ s p h)

/-- One progress-gated step never decreases `μ`. -/
theorem stepProgressGated_monotone {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P) :
    μ s ≤ μ (stepProgressGated sys μ s p) := by
  unfold stepProgressGated
  by_cases h1 : sys.invariant (sys.step s p) = true
  · by_cases h2 : μ s ≤ μ (sys.step s p)
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [Bool.not_eq_true] at h1
    simp [h1]

/-- Headline: over a whole run the progress measure
    never regresses — the gated system cannot be
    walked backwards by any stream, however
    adversarial, while staying invariant-safe. -/
theorem runProgressGated_monotone {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat) :
    ∀ (ps : List P) (s : α),
    μ s ≤ μ (runProgressGated sys μ s ps) := by
  intro ps
  induction ps with
  | nil => intro s; exact Nat.le_refl _
  | cons p rest ih =>
      intro s
      exact Nat.le_trans
        (stepProgressGated_monotone sys μ s p)
        (ih _)

/-- Liveness: safe, non-regressing work is accepted —
    the progress gate is not a reject-all in disguise. -/
theorem stepProgressGated_accepts {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true)
    (hprog : μ s ≤ μ (sys.step s p)) :
    stepProgressGated sys μ s p = sys.step s p := by
  unfold stepProgressGated
  simp [hsafe, hprog]

/-- The new veto, precisely: a safe but regressing
    proposal — one the plain Phase 29 gate accepts —
    is rejected here, state untouched. -/
theorem stepProgressGated_rejects_regressing
    {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P)
    (hreg : μ (sys.step s p) < μ s) :
    stepProgressGated sys μ s p = s := by
  unfold stepProgressGated
  have : ¬ μ s ≤ μ (sys.step s p) :=
    Nat.not_le_of_gt hreg
  simp [this]

/-- Unsafe proposals are still rejected, progress or
    not: the progress condition never overrides
    safety. -/
theorem stepProgressGated_rejects_unsafe
    {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P)
    (h : sys.invariant (sys.step s p) = false) :
    stepProgressGated sys μ s p = s := by
  unfold stepProgressGated
  simp [h]

/-- Separation, concrete: with `μ` = stock, the plain
    gate accepts a safe sell that walks stock
    backwards, the progress gate refuses it, and both
    accept the restock. Same invariant score
    throughout — only the progress column tells the
    streams apart. Checked by `decide`. -/
theorem progress_gate_separates_stall_from_work :
    stepGated inventorySystem ⟨10, 0⟩ (.sell 4)
      = ⟨6, 0⟩
    ∧ stepProgressGated inventorySystem
        (fun i => i.stock.toNat) ⟨10, 0⟩ (.sell 4)
      = ⟨10, 0⟩
    ∧ stepProgressGated inventorySystem
        (fun i => i.stock.toNat) ⟨10, 0⟩ (.restock 5)
      = ⟨15, 0⟩
    ∧ runProgressGated inventorySystem
        (fun i => i.stock.toNat) ⟨10, 0⟩
        [.sell 4, .restock 5, .sell 999]
      = ⟨15, 0⟩ := by
  decide
