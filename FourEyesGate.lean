import BudgetedRepairGate

/-! Phase 43: four-eyes gate — no self-approval.

Every gate so far decides on the proposal alone: safety
(Phase 29), repair (Phase 34), atomicity (Phase 39), budget
(Phases 40-42). None of them asks *who* proposed and *who*
approved, so a single proposer could submit and rubber-stamp
its own work — the exact failure mode separation of duties
exists to prevent. This phase adds the governance check inside
the gate, composed with (never replacing) the invariant check:

* proposer = approver                    -> total no-op, however
  safe the proposal (`stepFourEyes_self`);
* proposer ≠ approver and result safe    -> accepted verbatim
  (`stepFourEyes_accepts`);
* result unsafe                          -> total no-op, however
  distinct the approver (`stepFourEyes_rejects_unsafe`):
  a second pair of eyes cannot approve an invariant violation
  into existence.

Stream consequences: any signed stream preserves the invariant
(`runFourEyes_preserves`); a stream where every proposal is
self-approved changes nothing at all, at any length
(`runFourEyes_self_stream` — one actor alone cannot move the
state through this gate); a stream where every approval is
genuinely distinct is exactly the Phase 29 gate on the unsigned
proposals (`runFourEyes_eq_runGated_of_distinct`), so the
four-eyes rule costs nothing when it is honestly followed; and
streams compose over concatenation (`runFourEyes_append`,
checkpoint shape).

Honest scope: proposer/approver IDs are caller-supplied
numbers. This proves the separation rule over those IDs — it
does not prove the IDs belong to distinct humans or models
(Sybil identities and collusion between two IDs are outside
the model), and it does not prove the approver actually
reviewed anything. Approval *quality* is policy, not a
theorem; what is proved is that self-approval can never land
and distinct approval can never override the invariant.
-/

/-- A proposal carrying who proposed it and who approved it. -/
structure SignedProposal (P : Type) where
  proposer : Nat
  approver : Nat
  proposal : P
deriving Repr, DecidableEq

/-- The four-eyes gate, one step: accept iff the approver is
    distinct from the proposer AND the resulting state
    satisfies the invariant. -/
def stepFourEyes {α P : Type} (sys : GateSystem α P)
    (s : α) (q : SignedProposal P) : α :=
  if decide (q.proposer ≠ q.approver) &&
      sys.invariant (sys.step s q.proposal) then
    sys.step s q.proposal
  else
    s

/-- Self-approval is a total no-op, however safe the proposal:
    one actor cannot move the state through this gate alone. -/
theorem stepFourEyes_self {α P : Type} (sys : GateSystem α P)
    (s : α) (q : SignedProposal P)
    (hself : q.proposer = q.approver) :
    stepFourEyes sys s q = s := by
  simp [stepFourEyes, hself]

/-- Distinct approval of safe work is accepted exactly as
    proposed — the governance check never blocks honest,
    separated work. -/
theorem stepFourEyes_accepts {α P : Type} (sys : GateSystem α P)
    (s : α) (q : SignedProposal P)
    (hdistinct : q.proposer ≠ q.approver)
    (hsafe : sys.invariant (sys.step s q.proposal) = true) :
    stepFourEyes sys s q = sys.step s q.proposal := by
  simp [stepFourEyes, hdistinct, hsafe]

/-- Unsafe work is a total no-op whoever approved it: a second
    pair of eyes cannot approve an invariant violation into
    existence. -/
theorem stepFourEyes_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (s : α) (q : SignedProposal P)
    (hunsafe : sys.invariant (sys.step s q.proposal) = false) :
    stepFourEyes sys s q = s := by
  simp [stepFourEyes, hunsafe]

/-- One four-eyes step never breaks the invariant. -/
theorem stepFourEyes_preserves {α P : Type} (sys : GateSystem α P)
    (s : α) (q : SignedProposal P)
    (h : sys.invariant s = true) :
    sys.invariant (stepFourEyes sys s q) = true := by
  by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
  · by_cases hdistinct : q.proposer ≠ q.approver
    · rw [stepFourEyes_accepts sys s q hdistinct hsafe]; exact hsafe
    · rw [stepFourEyes_self sys s q (by omega)]; exact h
  · rw [stepFourEyes_rejects_unsafe sys s q
      (by simpa [Bool.not_eq_true] using hsafe)]; exact h

/-- Run a whole signed proposal list through the gate. -/
def runFourEyes {α P : Type} (sys : GateSystem α P) :
    α -> List (SignedProposal P) -> α
  | s, [] => s
  | s, q :: rest => runFourEyes sys (stepFourEyes sys s q) rest

/-- Headline: ANY signed stream, however adversarial,
    preserves the invariant. -/
theorem runFourEyes_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (SignedProposal P)) (s : α),
    sys.invariant s = true ->
    sys.invariant (runFourEyes sys s qs) = true := by
  intro qs
  induction qs with
  | nil => intro s h; exact h
  | cons q rest ih =>
      intro s h
      exact ih _ (stepFourEyes_preserves sys s q h)

/-- A stream where every proposal is self-approved changes
    nothing at all, at any length: no single actor, submitting
    and approving its own work, can move the state. -/
theorem runFourEyes_self_stream {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (SignedProposal P)) (s : α),
    (∀ q ∈ qs, q.proposer = q.approver) ->
    runFourEyes sys s qs = s := by
  intro qs
  induction qs with
  | nil => intro s _; rfl
  | cons q rest ih =>
      intro s hall
      have hq : q.proposer = q.approver := hall q (by simp)
      have hrest : ∀ q' ∈ rest, q'.proposer = q'.approver :=
        fun q' hq' => hall q' (by simp [hq'])
      show runFourEyes sys (stepFourEyes sys s q) rest = s
      rw [stepFourEyes_self sys s q hq]
      exact ih s hrest

/-- When every approval is genuinely distinct, the four-eyes
    gate is exactly the Phase 29 gate on the unsigned
    proposals: honest separation of duties costs nothing. -/
theorem runFourEyes_eq_runGated_of_distinct {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (SignedProposal P)) (s : α),
    (∀ q ∈ qs, q.proposer ≠ q.approver) ->
    runFourEyes sys s qs
      = runGated sys s (qs.map SignedProposal.proposal) := by
  intro qs
  induction qs with
  | nil => intro s _; rfl
  | cons q rest ih =>
      intro s hall
      have hq : q.proposer ≠ q.approver := hall q (by simp)
      have hrest : ∀ q' ∈ rest, q'.proposer ≠ q'.approver :=
        fun q' hq' => hall q' (by simp [hq'])
      have hstep : stepFourEyes sys s q
          = stepGated sys s q.proposal := by
        by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
        · rw [stepFourEyes_accepts sys s q hq hsafe,
            stepGated_accepts_safe sys s q.proposal hsafe]
        · have hfalse :
              sys.invariant (sys.step s q.proposal) = false := by
            simpa [Bool.not_eq_true] using hsafe
          rw [stepFourEyes_rejects_unsafe sys s q hfalse,
            stepGated_rejects_unsafe sys s q.proposal hfalse]
      show runFourEyes sys (stepFourEyes sys s q) rest
        = runGated sys s ((q :: rest).map SignedProposal.proposal)
      rw [hstep]
      exact ih (stepGated sys s q.proposal) hrest

/-- Streams compose over concatenation (checkpoint shape). -/
theorem runFourEyes_append {α P : Type} (sys : GateSystem α P) :
    ∀ (qs₁ qs₂ : List (SignedProposal P)) (s : α),
    runFourEyes sys s (qs₁ ++ qs₂)
      = runFourEyes sys (runFourEyes sys s qs₁) qs₂ := by
  intro qs₁
  induction qs₁ with
  | nil => intro qs₂ s; rfl
  | cons q rest ih =>
      intro qs₂ s
      show runFourEyes sys (stepFourEyes sys s q) (rest ++ qs₂)
        = runFourEyes sys (runFourEyes sys (stepFourEyes sys s q) rest) qs₂
      exact ih qs₂ (stepFourEyes sys s q)

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    a self-approved sale is refused, the same sale distinctly
    approved lands, a distinctly approved oversell is still
    refused by the invariant, and a distinctly approved restock
    lands — ending at stock 7. A purely self-approved stream
    leaves the stock untouched. Checked by `decide`. -/

example :
    runFourEyes inventorySystem ⟨10, 0⟩
      [⟨1, 1, InvOp.sell 5⟩,      -- self-approved: refused
       ⟨1, 2, InvOp.sell 5⟩,      -- distinct + safe: lands (5)
       ⟨2, 1, InvOp.sell 999⟩,    -- distinct but unsafe: refused
       ⟨2, 3, InvOp.restock 2⟩]   -- distinct + safe: lands (7)
      = ⟨7, 0⟩ := by decide

example :
    runFourEyes inventorySystem ⟨10, 0⟩
      [⟨1, 1, InvOp.sell 5⟩, ⟨1, 1, InvOp.restock 100⟩]
      = ⟨10, 0⟩ := by decide
