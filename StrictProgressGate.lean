import BenchAuditGate

/-! Phase 119: Strict progress gate — accepted-count
cannot be padded.

Phase 118 proved a violations-only score cannot rank
proposers and added a progress-aware gate: accept iff
invariant-safe and `μ` does not regress. That gate has
one remaining measurement hole, proved here by
construction: non-regression allows *equality*, so
no-op proposals are accepted, and an accepted-count
(or cost-per-accepted-change) column can be padded
with arbitrarily many accepted no-ops — or with
restock/sell cycles that return to the starting state
— without any progress at all
(`progress_gate_accepts_noop_padding`).

The repair is strictness. `stepStrictGated` accepts
iff invariant-safe and `μ` *strictly* increases.
Then every accepted proposal buys at least one unit
of `μ`, which gives the accounting bound the
measurable claim needs:

  `μ s + accepted ≤ μ final`
  (`runStrict_progress_bound`)

for any stream and any proposer. Consequences, all
proved: accepted work can never cycle back to the
starting state (`runStrict_no_return`), any positive
accepted count means real `μ` progress
(`runStrict_accepted_pos_imp_progress`), and if the
benchmark caps `μ` at `B` then accepted is at most
`B - μ s` (`runStrict_accepted_le_of_mu_bound`) — an
acceptance column under this gate cannot be inflated
past the progress actually made. No-ops, equal-`μ`
moves and regressing moves are all rejected
(`stepStrict_rejects_nonincreasing`), while safe
strictly-progressing work is still accepted
(`stepStrict_accepts`): this is not reject-all.

Honest scope: strictness moves the gaming surface, it
does not remove it. A proposer can still chase `μ`
itself — Phase 118's spec-gaming result applies to
`μ` exactly as to the invariant — so `μ` must be a
sealed, independent-oracle measure of real feature
progress, which remains benchmark-design future work,
and the v1 proposer is still synthetic, not a
frontier LLM. A strict gate can also reject
legitimate equal-`μ` refactoring steps; whether the
benchmark's `μ` should credit those is a design
choice this phase does not make. This phase proves
the accounting mechanism: under a fixed `μ`,
accepted-count and progress can no longer come
apart. No superiority claim is made here. Zero
violations is not progress, and accepted is not
progress either — unless the gate makes it so.
-/

/-- Strict acceptance test: invariant-safe and the
    progress measure strictly increases. -/
def strictOk {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P) : Bool :=
  sys.invariant (sys.step s p)
    && decide (μ s < μ (sys.step s p))

/-- The strict progress gate. -/
def stepStrictGated {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P) : α :=
  if strictOk sys μ s p then sys.step s p else s

/-- Run a whole stream through the strict gate. -/
def runStrictGated {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat) :
    α → List P → α
  | s, [] => s
  | s, p :: rest =>
      runStrictGated sys μ
        (stepStrictGated sys μ s p) rest

/-- Count accepted proposals under the strict gate,
    recursing on exactly the states the run visits. -/
def countStrictAccepted {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat) :
    α → List P → Nat
  | _, [] => 0
  | s, p :: rest =>
      (if strictOk sys μ s p then 1 else 0)
        + countStrictAccepted sys μ
            (stepStrictGated sys μ s p) rest

/-- The strict gate never breaks the invariant:
    strictness only narrows Phase 118's gate. -/
theorem stepStrictGated_preserves {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P)
    (h : sys.invariant s = true) :
    sys.invariant (stepStrictGated sys μ s p)
      = true := by
  unfold stepStrictGated strictOk
  by_cases h1 : sys.invariant (sys.step s p) = true
  · by_cases h2 : μ s < μ (sys.step s p)
    · simp [h1, h2]
    · simp [h1, h2, h]
  · simp [Bool.not_eq_true] at h1
    simp [h1, h]

/-- Whole-run safety for the strict gate, any stream,
    any proposer. -/
theorem runStrictGated_preserves {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat) :
    ∀ (ps : List P) (s : α),
    sys.invariant s = true →
    sys.invariant (runStrictGated sys μ s ps)
      = true := by
  intro ps
  induction ps with
  | nil => intro s h; exact h
  | cons p rest ih =>
      intro s h
      exact ih _ (stepStrictGated_preserves sys μ s p h)

/-- Liveness: safe, strictly-progressing work is
    accepted — the strict gate is not reject-all. -/
theorem stepStrictGated_accepts {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true)
    (hprog : μ s < μ (sys.step s p)) :
    stepStrictGated sys μ s p = sys.step s p := by
  unfold stepStrictGated strictOk
  simp [hsafe, hprog]

/-- Unsafe proposals are rejected however much `μ`
    they promise: progress never overrides safety. -/
theorem stepStrictGated_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P)
    (h : sys.invariant (sys.step s p) = false) :
    stepStrictGated sys μ s p = s := by
  unfold stepStrictGated strictOk
  simp [h]

/-- The new veto, precisely: any proposal that does
    not strictly increase `μ` — regressing, equal, or
    no-op — is rejected, state untouched. Phase 118's
    gate waves the equal case through. -/
theorem stepStrictGated_rejects_nonincreasing
    {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P)
    (h : μ (sys.step s p) ≤ μ s) :
    stepStrictGated sys μ s p = s := by
  unfold stepStrictGated strictOk
  have : ¬ μ s < μ (sys.step s p) :=
    Nat.not_lt_of_ge h
  simp [this]

/-- No-op padding is refused: a proposal whose raw
    step fixes the state is never accepted, so it can
    never inflate the accepted column. -/
theorem stepStrictGated_rejects_noop {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (s : α) (p : P)
    (h : sys.step s p = s) :
    stepStrictGated sys μ s p = s :=
  stepStrictGated_rejects_nonincreasing sys μ s p
    (by rw [h]; exact Nat.le_refl _)

/-- Accepted count never exceeds the stream length:
    accounting stays honest. -/
theorem countStrictAccepted_le_length {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat) :
    ∀ (ps : List P) (s : α),
    countStrictAccepted sys μ s ps ≤ ps.length := by
  intro ps
  induction ps with
  | nil => intro s; exact Nat.zero_le _
  | cons p rest ih =>
      intro s
      have h := ih (stepStrictGated sys μ s p)
      unfold countStrictAccepted
      by_cases hc : strictOk sys μ s p = true <;>
        simp [hc] <;> omega

/-- Headline accounting bound: every accepted
    proposal buys at least one unit of `μ`, so
    `μ s + accepted ≤ μ final` for any stream and
    any proposer. Accepted-count and progress cannot
    come apart under this gate. -/
theorem runStrictGated_progress_bound {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat) :
    ∀ (ps : List P) (s : α),
    μ s + countStrictAccepted sys μ s ps
      ≤ μ (runStrictGated sys μ s ps) := by
  intro ps
  induction ps with
  | nil => intro s; simp [runStrictGated,
      countStrictAccepted]
  | cons p rest ih =>
      intro s
      have h := ih (stepStrictGated sys μ s p)
      by_cases hc : strictOk sys μ s p = true
      · have hlt : μ s < μ (sys.step s p) := by
          unfold strictOk at hc
          simp at hc
          exact hc.2
        have hstep : stepStrictGated sys μ s p
            = sys.step s p := by
          unfold stepStrictGated
          simp [hc]
        show μ s + countStrictAccepted sys μ s
              (p :: rest)
            ≤ μ (runStrictGated sys μ s (p :: rest))
        unfold countStrictAccepted runStrictGated
        simp [hc, hstep] at h ⊢
        omega
      · have hstep : stepStrictGated sys μ s p = s := by
          unfold stepStrictGated
          simp [Bool.not_eq_true] at hc
          simp [hc]
        show μ s + countStrictAccepted sys μ s
              (p :: rest)
            ≤ μ (runStrictGated sys μ s (p :: rest))
        unfold countStrictAccepted runStrictGated
        simp [Bool.not_eq_true] at hc
        simp [hc, hstep] at h ⊢
        omega

/-- `μ` never regresses over a strict run (the bound
    with the accepted term dropped). -/
theorem runStrictGated_monotone {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (ps : List P) (s : α) :
    μ s ≤ μ (runStrictGated sys μ s ps) := by
  have h := runStrictGated_progress_bound sys μ ps s
  omega

/-- Positive accepted count means real progress:
    under the strict gate, "we accepted N changes"
    with `N > 0` cannot describe a stall. -/
theorem runStrictGated_accepted_pos_imp_progress
    {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (ps : List P) (s : α)
    (h : 0 < countStrictAccepted sys μ s ps) :
    μ s < μ (runStrictGated sys μ s ps) := by
  have hb := runStrictGated_progress_bound sys μ ps s
  omega

/-- No cycles: a strict run that ends where it
    started accepted nothing. Restock/sell-style
    round trips cannot be counted as work. -/
theorem runStrictGated_no_return {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (ps : List P) (s : α)
    (h : runStrictGated sys μ s ps = s) :
    countStrictAccepted sys μ s ps = 0 := by
  have hb := runStrictGated_progress_bound sys μ ps s
  rw [h] at hb
  omega

/-- Capped-`μ` form for benchmark design: if the
    measure is bounded by `B` at the end of the run,
    accepted is at most `B - μ s`. Padding past the
    progress actually made is impossible, not merely
    detectable. -/
theorem runStrictGated_accepted_le_of_mu_bound
    {α P : Type}
    (sys : GateSystem α P) (μ : α → Nat)
    (ps : List P) (s : α) (B : Nat)
    (h : μ (runStrictGated sys μ s ps) ≤ B) :
    countStrictAccepted sys μ s ps ≤ B - μ s := by
  have hb := runStrictGated_progress_bound sys μ ps s
  omega

/-- The hole and its repair, concrete. With
    `μ` = stock: Phase 118's progress gate accepts
    the no-op `restock 0` (equal `μ`), the plain gate
    counts three accepted on a stream with one real
    change, and a restock/sell cycle counts two
    accepted while returning to the start. The strict
    gate counts exactly the real progress in both
    streams. Checked by `decide`. -/
theorem progress_gate_accepts_noop_padding :
    stepProgressGated inventorySystem
        (fun i => i.stock.toNat) ⟨10, 0⟩ (.restock 0)
      = ⟨10, 0⟩
    ∧ runGatedCounted inventorySystem ⟨10, 0⟩
        [.restock 0, .restock 0, .restock 5]
      = (⟨15, 0⟩, ⟨3, 0⟩)
    ∧ countStrictAccepted inventorySystem
        (fun i => i.stock.toNat) ⟨10, 0⟩
        [.restock 0, .restock 0, .restock 5] = 1
    ∧ runStrictGated inventorySystem
        (fun i => i.stock.toNat) ⟨10, 0⟩
        [.restock 0, .restock 0, .restock 5]
      = ⟨15, 0⟩
    ∧ runGatedCounted inventorySystem ⟨10, 0⟩
        [.restock 5, .sell 5]
      = (⟨10, 0⟩, ⟨2, 0⟩)
    ∧ countStrictAccepted inventorySystem
        (fun i => i.stock.toNat) ⟨10, 0⟩
        [.restock 5, .sell 5] = 1
    ∧ runStrictGated inventorySystem
        (fun i => i.stock.toNat) ⟨10, 0⟩
        [.restock 5, .sell 5]
      = ⟨15, 0⟩ := by
  decide
