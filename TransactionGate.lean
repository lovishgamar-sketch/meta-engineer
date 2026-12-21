import ProductGate

/-! Phase 39: atomic transaction gate — all of a batch, or none of it.

The plain gate (Phase 29) judges proposals one at a time, so a
multi-step change can half-apply: `sell 5` goes through, `sell 999`
is rejected, and the state keeps the first half. For coupled
changes — the debit-plus-credit case Phase 38 explicitly left open —
half-application is exactly the failure mode: the debit lands, the
credit does not (or the reverse), and no single-domain invariant
notices.

This phase adds batches. A batch is checked as a whole first
(`batchSafe`: *every* intermediate raw state must satisfy the
invariant), and only then applied (`stepBatch`); if any step in the
batch would break the invariant, the batch is rolled back entire —
the state is bit-for-bit what it was before the batch, including
the steps that would individually have been safe. Headlines:

* `stepBatch_of_unsafe`: an unsafe batch is a no-op. No partial
  application, however many safe steps precede the unsafe one.
* `stepBatch_of_safe` + `runGated_eq_runRaw_of_batchSafe`: a safe
  batch applies exactly as the raw steps, which is also exactly
  what the plain gate would have done step by step — batching a
  safe change changes nothing.
* `stepBatch_singleton`: a one-proposal batch *is* the plain gate,
  so transactions extend the frozen gate rather than replacing it.
* `runBatches_preserves`: any list of batches, from any proposer,
  preserves the invariant.
* `batchSafe_append` + `stepBatch_append_of_safe`: batches compose
  — checking `ps ++ qs` is checking `ps` then `qs` from where `ps`
  lands, and applying the concatenation of two sequentially-safe
  batches equals applying them one after the other.

Concrete instance: a coupled transfer across the Phase 38 product
of two inventories. Selling 15 from a stock of 10 to restock the
other side rolls back entire (the credit never lands); selling 10
transfers exactly. Both checked by `decide`.

Honest scope: atomicity here is semantic, in the model — the batch
either transforms the state by all its raw steps or not at all. It
is not durability, crash recovery, concurrency control, or
isolation between simultaneous batches; nothing here proves what a
killed process or a second writer would observe. `batchSafe` is
also deliberately stricter than a final-state-only check: a batch
whose intermediate state breaks the invariant is rejected even if
a later step would restore it (temporary overdraft repaid inside
the same batch does not pass). That is a policy choice, stated
plainly; a final-only variant would need its own phase and would
give up the every-intermediate-state-safe guarantee.
-/

/-- Raw run: apply every proposal unchecked. This is what a batch
    *would* do; the transaction gate decides whether it may. -/
def runRaw {α P : Type} (sys : GateSystem α P) : α -> List P -> α
  | s, [] => s
  | s, p :: rest => runRaw sys (sys.step s p) rest

/-- A batch is safe iff every intermediate raw state satisfies the
    invariant — not just the final one. -/
def batchSafe {α P : Type} (sys : GateSystem α P) : α -> List P -> Bool
  | _, [] => true
  | s, p :: rest =>
      sys.invariant (sys.step s p) && batchSafe sys (sys.step s p) rest

/-- The transaction gate: apply the whole batch raw if it is safe,
    otherwise roll back entire — the state is untouched. -/
def stepBatch {α P : Type} (sys : GateSystem α P) (s : α)
    (ps : List P) : α :=
  if batchSafe sys s ps then runRaw sys s ps else s

/-- A safe batch applies exactly as its raw steps. -/
theorem stepBatch_of_safe {α P : Type} (sys : GateSystem α P)
    (s : α) (ps : List P) (h : batchSafe sys s ps = true) :
    stepBatch sys s ps = runRaw sys s ps := by
  simp [stepBatch, h]

/-- Atomicity: an unsafe batch is a no-op. The safe prefix of the
    batch does not half-apply; rollback is total. -/
theorem stepBatch_of_unsafe {α P : Type} (sys : GateSystem α P)
    (s : α) (ps : List P) (h : batchSafe sys s ps = false) :
    stepBatch sys s ps = s := by
  simp [stepBatch, h]

/-- The empty batch is a no-op. -/
theorem stepBatch_nil {α P : Type} (sys : GateSystem α P) (s : α) :
    stepBatch sys s [] = s := rfl

/-- A one-proposal batch is exactly the plain Phase 29 gate:
    transactions extend the frozen gate, they do not replace it. -/
theorem stepBatch_singleton {α P : Type} (sys : GateSystem α P)
    (s : α) (p : P) :
    stepBatch sys s [p] = stepGated sys s p := by
  by_cases h : sys.invariant (sys.step s p) = true <;>
    simp [stepBatch, stepGated, batchSafe, runRaw, h]

/-- Raw runs compose over concatenation. -/
theorem runRaw_append {α P : Type} (sys : GateSystem α P) :
    ∀ (ps qs : List P) (s : α),
    runRaw sys s (ps ++ qs) = runRaw sys (runRaw sys s ps) qs := by
  intro ps
  induction ps with
  | nil => intro qs s; rfl
  | cons p ps ih =>
      intro qs s
      simp only [List.cons_append, runRaw]
      exact ih qs (sys.step s p)

/-- Batch safety composes: `ps ++ qs` is safe from `s` iff `ps` is
    safe from `s` and `qs` is safe from where `ps` lands. -/
theorem batchSafe_append {α P : Type} (sys : GateSystem α P) :
    ∀ (ps qs : List P) (s : α),
    batchSafe sys s (ps ++ qs)
      = (batchSafe sys s ps && batchSafe sys (runRaw sys s ps) qs) := by
  intro ps
  induction ps with
  | nil => intro qs s; simp [batchSafe, runRaw]
  | cons p ps ih =>
      intro qs s
      simp only [List.cons_append, batchSafe, runRaw]
      rw [ih qs (sys.step s p), Bool.and_assoc]

/-- A safe batch lands in a safe state (given a safe start; the
    empty batch needs the hypothesis, a non-empty one does not). -/
theorem runRaw_preserves_of_batchSafe {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α), sys.invariant s = true ->
    batchSafe sys s ps = true ->
    sys.invariant (runRaw sys s ps) = true := by
  intro ps
  induction ps with
  | nil => intro s h _; exact h
  | cons p ps ih =>
      intro s _ h
      simp only [batchSafe, Bool.and_eq_true] at h
      exact ih (sys.step s p) h.1 h.2

/-- One batch through the transaction gate never breaks the
    invariant, safe batch or not. -/
theorem stepBatch_preserves {α P : Type} (sys : GateSystem α P)
    (s : α) (ps : List P) (h : sys.invariant s = true) :
    sys.invariant (stepBatch sys s ps) = true := by
  by_cases hb : batchSafe sys s ps = true
  · rw [stepBatch_of_safe sys s ps hb]
    exact runRaw_preserves_of_batchSafe sys ps s h hb
  · rw [stepBatch_of_unsafe sys s ps (Bool.not_eq_true _ |>.mp hb)]
    exact h

/-- Batching a safe change changes nothing: on a safe batch the
    plain step-by-step gate and the raw run coincide, so the
    transaction gate accepts exactly the work the plain gate would
    have accepted anyway — it only refuses to half-apply. -/
theorem runGated_eq_runRaw_of_batchSafe {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α), batchSafe sys s ps = true ->
    runGated sys s ps = runRaw sys s ps := by
  intro ps
  induction ps with
  | nil => intro s _; rfl
  | cons p ps ih =>
      intro s h
      simp only [batchSafe, Bool.and_eq_true] at h
      simp only [runGated, runRaw]
      rw [stepGated_accepts_safe sys s p h.1]
      exact ih (sys.step s p) h.2

/-- Sequentially-safe batches compose: applying `ps ++ qs` as one
    transaction equals applying `ps` then `qs` as two. -/
theorem stepBatch_append_of_safe {α P : Type} (sys : GateSystem α P)
    (s : α) (ps qs : List P)
    (h₁ : batchSafe sys s ps = true)
    (h₂ : batchSafe sys (runRaw sys s ps) qs = true) :
    stepBatch sys s (ps ++ qs)
      = stepBatch sys (stepBatch sys s ps) qs := by
  rw [stepBatch_of_safe sys s (ps ++ qs) (by
        rw [batchSafe_append]; simp [h₁, h₂]),
      stepBatch_of_safe sys s ps h₁,
      stepBatch_of_safe sys (runRaw sys s ps) qs h₂,
      runRaw_append]

/-- Run a list of batches through the transaction gate. -/
def runBatches {α P : Type} (sys : GateSystem α P) :
    α -> List (List P) -> α
  | s, [] => s
  | s, ps :: rest => runBatches sys (stepBatch sys s ps) rest

/-- Headline: any list of batches, however adversarial, preserves
    the invariant. Each batch applies whole or not at all. -/
theorem runBatches_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (batches : List (List P)) (s : α),
    sys.invariant s = true ->
    sys.invariant (runBatches sys s batches) = true := by
  intro batches
  induction batches with
  | nil => intro s h; exact h
  | cons ps rest ih =>
      intro s h
      exact ih _ (stepBatch_preserves sys s ps h)

/-- Batch streams compose over concatenation, like every other
    stream in this project (Phases 31/36): running `bs ++ cs` is
    resuming from the state after `bs` with `cs`. -/
theorem runBatches_append {α P : Type} (sys : GateSystem α P) :
    ∀ (bs cs : List (List P)) (s : α),
    runBatches sys s (bs ++ cs)
      = runBatches sys (runBatches sys s bs) cs := by
  intro bs
  induction bs with
  | nil => intro cs s; rfl
  | cons ps bs ih =>
      intro cs s
      simp only [List.cons_append, runBatches]
      exact ih cs (stepBatch sys s ps)

/-- The failure mode this phase exists for, concretely: the plain
    gate half-applies `sell 5; sell 999` (stock 10 → 5, second step
    rejected), while the same proposals as one batch roll back
    entire (stock stays 10). -/
example :
    runGated inventorySystem ⟨10, 0⟩ [.sell 5, .sell 999] = ⟨5, 0⟩ ∧
    stepBatch inventorySystem ⟨10, 0⟩ [.sell 5, .sell 999] = ⟨10, 0⟩ := by
  decide

/-- Coupled transfer across the Phase 38 product of two
    inventories, as one batch: debit left, credit right. A
    transfer of 15 against a stock of 10 rolls back entire — the
    credit never lands on the right. A transfer of 10 lands
    exactly on both sides. This is the atomic debit-plus-credit
    Phase 38 said a bare product could not express. -/
example :
    stepBatch (productSystem inventorySystem inventorySystem)
        (⟨10, 0⟩, ⟨0, 0⟩)
        [.inl (.sell 15), .inr (.restock 15)]
      = (⟨10, 0⟩, ⟨0, 0⟩) ∧
    stepBatch (productSystem inventorySystem inventorySystem)
        (⟨10, 0⟩, ⟨0, 0⟩)
        [.inl (.sell 10), .inr (.restock 10)]
      = (⟨0, 0⟩, ⟨10, 0⟩) := by
  decide

#check stepBatch_of_unsafe
#check stepBatch_singleton
#check runBatches_preserves
#check runGated_eq_runRaw_of_batchSafe
