import AttemptCostGate

/-! Phase 122: Dual-measure gate — visible progress
cannot hide sealed regression (the Goodhart hole).

Phases 119-121 made accepted-count, cost and attempts
honest against one progress measure `μ`, and each named
the same remaining hole: a proposer can chase `μ`
itself. If the measure it can see (`μv`, visible) is a
proxy for the measure that matters (`μs`, sealed /
held-out), strict visible progress is compatible with
sealed regression — proved here by construction, not
asserted: on inventory, `reserve 5` strictly increases
visible `reserved` (0 → 5) while sealed available stock
`stock - reserved` falls (10 → 5), and Phase 119's
strict gate on the visible measure alone accepts it
(`visible_gate_accepts_sealed_regression`).

The repair is a second veto, not a better proxy:
`stepDualGated` accepts iff invariant-safe, `μv`
strictly increases, and `μs` does not regress. Then for
any stream and any proposer, sealed progress never
regresses over the whole run
(`runDualGated_sealed_monotone`), the Phase 119
accounting bound holds on the visible measure
(`runDualGated_visible_bound`), and positive accepted
count means visible progress with no sealed loss
(`runDualGated_accepted_pos_imp`). Safe work that
progresses visibly without sealed regression is still
accepted (`stepDualGated_accepts`) — not reject-all —
while visible-progressing sealed-regressing work is
refused however good it looks
(`stepDualGated_rejects_sealed_regression`).

Honest scope: this does not choose `μs`, seal it, or
stop a proposer that learns it — if `μs` leaks it
becomes another visible proxy and the same gaming
applies one level up. Sealing, rotation and independent
oracle design remain benchmark TCB. Non-regression (not
strict increase) is required of `μs` because legitimate
steps may hold sealed progress flat; whether a given
benchmark should demand strict sealed progress is not
decided here. The v1 proposer is still synthetic, not a
frontier LLM, and no superiority claim is made.
-/

/-- Dual acceptance: Phase 119 strict visible progress
    plus sealed non-regression. -/
def dualOk {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (s : α) (p : P) : Bool :=
  strictOk sys μv s p
    && decide (μs s ≤ μs (sys.step s p))

/-- The dual-measure gate. -/
def stepDualGated {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (s : α) (p : P) : α :=
  if dualOk sys μv μs s p then sys.step s p else s

/-- Run a stream through the dual-measure gate. -/
def runDualGated {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat) :
    α → List P → α
  | s, [] => s
  | s, p :: rest =>
      runDualGated sys μv μs
        (stepDualGated sys μv μs s p) rest

/-- Count accepted proposals under the dual gate. -/
def countDualAccepted {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat) :
    α → List P → Nat
  | _, [] => 0
  | s, p :: rest =>
      (if dualOk sys μv μs s p then 1 else 0)
        + countDualAccepted sys μv μs
            (stepDualGated sys μv μs s p) rest

/-- Safety: the sealed veto only narrows Phase 119. -/
theorem stepDualGated_preserves {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (s : α) (p : P)
    (h : sys.invariant s = true) :
    sys.invariant (stepDualGated sys μv μs s p)
      = true := by
  unfold stepDualGated dualOk strictOk
  by_cases h1 : sys.invariant (sys.step s p) = true
  · by_cases h2 : μv s < μv (sys.step s p)
    · by_cases h3 : μs s ≤ μs (sys.step s p)
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, h]
    · simp [h1, h2, h]
  · simp [Bool.not_eq_true] at h1
    simp [h1, h]

/-- Whole-run safety, any stream, any proposer. -/
theorem runDualGated_preserves {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat) :
    ∀ (ps : List P) (s : α),
    sys.invariant s = true →
    sys.invariant (runDualGated sys μv μs s ps)
      = true := by
  intro ps
  induction ps with
  | nil => intro s h; exact h
  | cons p rest ih =>
      intro s h
      exact ih _
        (stepDualGated_preserves sys μv μs s p h)

/-- Liveness: safe, visibly-progressing work with no
    sealed regression is accepted. Not reject-all. -/
theorem stepDualGated_accepts {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (s : α) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true)
    (hprog : μv s < μv (sys.step s p))
    (hsealed : μs s ≤ μs (sys.step s p)) :
    stepDualGated sys μv μs s p = sys.step s p := by
  unfold stepDualGated dualOk strictOk
  simp [hsafe, hprog, hsealed]

/-- The new veto: sealed regression is refused however
    much visible progress the proposal promises. -/
theorem stepDualGated_rejects_sealed_regression
    {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (s : α) (p : P)
    (h : μs (sys.step s p) < μs s) :
    stepDualGated sys μv μs s p = s := by
  unfold stepDualGated dualOk
  have : ¬ μs s ≤ μs (sys.step s p) :=
    Nat.not_le_of_gt h
  simp [this]

/-- Headline 1: sealed progress never regresses over a
    whole run, any stream, any proposer — visible
    gaming cannot be paid for out of the sealed
    measure. -/
theorem runDualGated_sealed_monotone {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat) :
    ∀ (ps : List P) (s : α),
    μs s ≤ μs (runDualGated sys μv μs s ps) := by
  intro ps
  induction ps with
  | nil => intro s; exact Nat.le_refl _
  | cons p rest ih =>
      intro s
      have hstep : μs s
          ≤ μs (stepDualGated sys μv μs s p) := by
        by_cases hc : dualOk sys μv μs s p = true
        · have hle : μs s ≤ μs (sys.step s p) := by
            unfold dualOk at hc
            simp at hc
            exact hc.2
          have heq : stepDualGated sys μv μs s p
              = sys.step s p := by
            unfold stepDualGated
            simp [hc]
          rw [heq]
          exact hle
        · have heq : stepDualGated sys μv μs s p
              = s := by
            unfold stepDualGated
            simp [Bool.not_eq_true] at hc
            simp [hc]
          rw [heq]
          exact Nat.le_refl _
      exact Nat.le_trans hstep
        (ih (stepDualGated sys μv μs s p))

/-- Headline 2: Phase 119 accounting survives the
    second veto — every accepted proposal still buys
    at least one unit of visible progress. -/
theorem runDualGated_visible_bound {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat) :
    ∀ (ps : List P) (s : α),
    μv s + countDualAccepted sys μv μs s ps
      ≤ μv (runDualGated sys μv μs s ps) := by
  intro ps
  induction ps with
  | nil => intro s; simp [runDualGated,
      countDualAccepted]
  | cons p rest ih =>
      intro s
      by_cases hc : dualOk sys μv μs s p = true
      · have hlt : μv s < μv (sys.step s p) := by
          unfold dualOk strictOk at hc
          simp at hc
          exact hc.1.2
        have hstep : stepDualGated sys μv μs s p
            = sys.step s p := by
          unfold stepDualGated
          simp [hc]
        have h := ih (sys.step s p)
        unfold countDualAccepted runDualGated
        simp [hc, hstep] at h ⊢
        omega
      · have hstep : stepDualGated sys μv μs s p
            = s := by
          unfold stepDualGated
          simp [Bool.not_eq_true] at hc
          simp [hc]
        have h := ih s
        unfold countDualAccepted runDualGated
        simp [Bool.not_eq_true] at hc
        simp [hc, hstep] at h ⊢
        omega

/-- Positive accepted count means real visible
    progress and no sealed loss, together. -/
theorem runDualGated_accepted_pos_imp {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (ps : List P) (s : α)
    (h : 0 < countDualAccepted sys μv μs s ps) :
    μv s < μv (runDualGated sys μv μs s ps)
    ∧ μs s ≤ μs (runDualGated sys μv μs s ps) := by
  have hb := runDualGated_visible_bound sys μv μs ps s
  exact ⟨by omega,
    runDualGated_sealed_monotone sys μv μs ps s⟩

/-- Concrete Goodhart separation, checked by `decide`.
    Visible measure `reserved`, sealed measure available
    stock `stock - reserved`. `reserve 5` is strict
    visible progress (0 → 5) with sealed regression
    (10 → 5): Phase 119's visible-only gate accepts it,
    the dual gate refuses it. `restock 5` progresses on
    both and is accepted. Over the gaming stream
    `[reserve 5, reserve 5]` the visible-only run ends
    at reserved 10 / available 0, while the dual run
    never moves and accepts nothing. -/
theorem visible_gate_accepts_sealed_regression :
    stepStrictGated inventorySystem
        (fun i => i.reserved.toNat) ⟨10, 0⟩ (.reserve 5)
      = ⟨10, 5⟩
    ∧ stepDualGated inventorySystem
        (fun i => i.reserved.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        ⟨10, 0⟩ (.reserve 5)
      = ⟨10, 0⟩
    ∧ stepDualGated inventorySystem
        (fun i => i.stock.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        ⟨10, 0⟩ (.restock 5)
      = ⟨15, 0⟩
    ∧ runStrictGated inventorySystem
        (fun i => i.reserved.toNat) ⟨10, 0⟩
        [.reserve 5, .reserve 5]
      = ⟨10, 10⟩
    ∧ runDualGated inventorySystem
        (fun i => i.reserved.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        ⟨10, 0⟩ [.reserve 5, .reserve 5]
      = ⟨10, 0⟩
    ∧ countDualAccepted inventorySystem
        (fun i => i.reserved.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        ⟨10, 0⟩ [.reserve 5, .reserve 5]
      = 0 := by
  decide
