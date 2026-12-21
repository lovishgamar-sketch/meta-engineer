import TwoPhaseGate

/-! Phase 53: rollback gate — proof-gated history with undo.

Every earlier gate decides whether a proposal lands, but none of
them can take a landed proposal back. Agent workflows need that:
a change that passed the invariant can still turn out to be the
wrong change, and the operator (or a later proposer) wants the
previous state back, exactly, not an approximate inverse computed
by an untrusted proposer.

This phase keeps the history inside the gate. An accepted proposal
pushes the state it replaced onto a past-stack; a rejected proposal
pushes nothing (`stepHistory_rejects` — the whole history state is
unchanged, so a later undo steps over the rejection as if it never
arrived, and cannot be tricked into "undoing" a rejection instead
of the last real change). Undo pops the stack and restores the
popped state bit-for-bit (`stepHistory_undo_pop`), so undoing
immediately after an acceptance returns the exact pre-proposal
history (`stepHistory_undo_after_accept`) — no inverse operation
is ever computed or trusted. Undo on an empty stack is inert
(`stepHistory_undo_empty`), not an error and not a jump to some
default state.

Safety needs one hypothesis earlier gates did not: every state on
the stack must itself satisfy the invariant (`HistoryValid`),
because undo can make any of them current again. That hypothesis
is preserved by every event (`stepHistory_valid`,
`runHistory_valid`) — accepted proposals push a state that was
current-and-valid, and undo only moves a valid stack head into the
current slot — so starting from a valid history, no interleaving
of proposals and undos, from any proposer, ever makes an unsafe
state current (`runHistory_current_safe`). Undoing as many times
as the stack is deep empties it (`runHistory_undo_all`), the stack
can grow by at most one per event (`runHistory_past_length_le`),
streams compose over concatenation (`runHistory_append` — a
checkpoint must carry the stack, or resume would silently lose
undo depth), and a propose-only stream is exactly the plain
Phase 29 gate on the current state
(`runHistory_propose_eq_runGated`), so rollback strictly
generalises it.

Honest scope: undo restores the modelled state only — side
effects a landed proposal had outside the model (sent mail, spent
money, a published post) are not recalled, and no theorem here
claims otherwise. There is no redo: undo discards the abandoned
state, and a proposal accepted after an undo pushes the restored
state, so the abandoned branch is gone for good. The stack is
unbounded in the model (bounded only by the length theorem);
capping it would need a policy for which entries to drop, and
dropping the oldest entry would break `runHistory_undo_all` as
stated. Who may send undo is the caller's authorisation problem
(Phases 43/44/49 compose, but that composition is not proved
here), and undo restores safety, not desirability — the restored
state is a previous safe state, not a proved-good one.
-/

/-- History state: the current state plus a stack of previous
    states, most recent first. -/
structure HistoryState (α : Type) where
  current : α
  past : List α
deriving DecidableEq

/-- Events of the rollback gate: propose a change, or undo the
    last accepted change. -/
inductive HistoryEvent (P : Type) where
  | propose (p : P)
  | undo
deriving DecidableEq

/-- A history is valid when the current state and every state on
    the stack satisfy the invariant — undo can make any of them
    current, so all of them must be safe, not just the head. -/
def HistoryValid {α P : Type} (sys : GateSystem α P)
    (h : HistoryState α) : Prop :=
  sys.invariant h.current = true ∧
    ∀ s ∈ h.past, sys.invariant s = true

/-- The rollback gate, one step. A safe proposal lands and pushes
    the state it replaced; an unsafe proposal changes nothing at
    all, history included; undo pops and restores the stack head,
    and is inert on an empty stack. -/
def stepHistory {α P : Type} (sys : GateSystem α P)
    (h : HistoryState α) : HistoryEvent P -> HistoryState α
  | .propose p =>
      if sys.invariant (sys.step h.current p) then
        ⟨sys.step h.current p, h.current :: h.past⟩
      else
        h
  | .undo =>
      match h.past with
      | [] => h
      | prev :: rest => ⟨prev, rest⟩

/-- A safe proposal lands verbatim and pushes the state it
    replaced onto the stack. -/
theorem stepHistory_accepts {α P : Type} (sys : GateSystem α P)
    (h : HistoryState α) (p : P)
    (hsafe : sys.invariant (sys.step h.current p) = true) :
    stepHistory sys h (.propose p)
      = ⟨sys.step h.current p, h.current :: h.past⟩ := by
  simp [stepHistory, hsafe]

/-- An unsafe proposal changes nothing — not the current state,
    and not the history either. A rejection leaves no entry for a
    later undo to trip over. -/
theorem stepHistory_rejects {α P : Type} (sys : GateSystem α P)
    (h : HistoryState α) (p : P)
    (hunsafe : sys.invariant (sys.step h.current p) = false) :
    stepHistory sys h (.propose p) = h := by
  simp [stepHistory, hunsafe]

/-- Undo on an empty stack is inert: no error, no jump to a
    default state. -/
theorem stepHistory_undo_empty {α P : Type} (sys : GateSystem α P)
    (s : α) :
    stepHistory sys ⟨s, []⟩ .undo = ⟨s, []⟩ := rfl

/-- Undo pops the stack head and restores it bit-for-bit. No
    inverse operation is computed or trusted. -/
theorem stepHistory_undo_pop {α P : Type} (sys : GateSystem α P)
    (s prev : α) (rest : List α) :
    stepHistory sys ⟨s, prev :: rest⟩ .undo = ⟨prev, rest⟩ := rfl

/-- Undo immediately after an acceptance returns the exact
    pre-proposal history — current state and stack alike. -/
theorem stepHistory_undo_after_accept {α P : Type}
    (sys : GateSystem α P) (s : α) (past : List α) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true) :
    stepHistory sys
        (stepHistory sys ⟨s, past⟩ (.propose p)) .undo
      = ⟨s, past⟩ := by
  rw [stepHistory_accepts sys ⟨s, past⟩ p hsafe]
  rfl

/-- Undo after a rejection undoes the last *accepted* change:
    the rejection is invisible to the history, so it cannot shield
    a real change from being undone, nor be "undone" itself. -/
theorem stepHistory_undo_after_reject {α P : Type}
    (sys : GateSystem α P) (h : HistoryState α) (p : P)
    (hunsafe : sys.invariant (sys.step h.current p) = false) :
    stepHistory sys (stepHistory sys h (.propose p)) .undo
      = stepHistory sys h .undo := by
  rw [stepHistory_rejects sys h p hunsafe]

/-- One rollback step preserves validity, whichever event
    arrives: an acceptance pushes a state that was current (hence
    valid), and undo promotes a stack head that validity already
    covers. -/
theorem stepHistory_valid {α P : Type} (sys : GateSystem α P)
    (h : HistoryState α) (e : HistoryEvent P)
    (hv : HistoryValid sys h) :
    HistoryValid sys (stepHistory sys h e) := by
  obtain ⟨cur, past⟩ := h
  obtain ⟨hcur, hpast⟩ := hv
  cases e with
  | propose p =>
      by_cases hsafe : sys.invariant (sys.step cur p) = true
      · rw [stepHistory_accepts sys ⟨cur, past⟩ p hsafe]
        refine ⟨hsafe, ?_⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact hcur
        · exact hpast s hs
      · have hfalse : sys.invariant (sys.step cur p) = false := by
          simpa [Bool.not_eq_true] using hsafe
        rw [stepHistory_rejects sys ⟨cur, past⟩ p hfalse]
        exact ⟨hcur, hpast⟩
  | undo =>
      cases past with
      | nil => exact ⟨hcur, hpast⟩
      | cons prev rest =>
          show sys.invariant prev = true ∧
            ∀ s ∈ rest, sys.invariant s = true
          refine ⟨hpast prev (by simp), ?_⟩
          intro s hs
          exact hpast s (by simp [hs])

/-- The stack grows by at most one entry per event. -/
theorem stepHistory_past_length_le {α P : Type}
    (sys : GateSystem α P) (h : HistoryState α)
    (e : HistoryEvent P) :
    (stepHistory sys h e).past.length ≤ h.past.length + 1 := by
  obtain ⟨cur, past⟩ := h
  cases e with
  | propose p =>
      by_cases hsafe : sys.invariant (sys.step cur p) = true
      · rw [stepHistory_accepts sys ⟨cur, past⟩ p hsafe]
        simp
      · have hfalse : sys.invariant (sys.step cur p) = false := by
          simpa [Bool.not_eq_true] using hsafe
        rw [stepHistory_rejects sys ⟨cur, past⟩ p hfalse]
        simp
  | undo =>
      cases past with
      | nil =>
          show ([] : List α).length ≤ ([] : List α).length + 1
          simp
      | cons prev rest =>
          show rest.length ≤ (prev :: rest).length + 1
          simp only [List.length_cons]
          omega

/-- Run a whole event list through the rollback gate, threading
    the history. -/
def runHistory {α P : Type} (sys : GateSystem α P) :
    HistoryState α -> List (HistoryEvent P) -> HistoryState α
  | h, [] => h
  | h, e :: rest => runHistory sys (stepHistory sys h e) rest

/-- Headline: ANY event stream — proposals and undos in any
    order, from any proposer — preserves validity. -/
theorem runHistory_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (es : List (HistoryEvent P)) (h : HistoryState α),
    HistoryValid sys h -> HistoryValid sys (runHistory sys h es) := by
  intro es
  induction es with
  | nil => intro h hv; exact hv
  | cons e rest ih =>
      intro h hv
      show HistoryValid sys
        (runHistory sys (stepHistory sys h e) rest)
      exact ih _ (stepHistory_valid sys h e hv)

/-- Corollary in the usual gate shape: starting from a valid
    history, the current state after any stream is safe. -/
theorem runHistory_current_safe {α P : Type}
    (sys : GateSystem α P) (es : List (HistoryEvent P))
    (h : HistoryState α) (hv : HistoryValid sys h) :
    sys.invariant (runHistory sys h es).current = true :=
  (runHistory_valid sys es h hv).1

/-- Undoing as many times as the stack is deep empties the stack:
    every accepted change can be taken back, all the way. -/
theorem runHistory_undo_all {α P : Type} (sys : GateSystem α P) :
    ∀ (past : List α) (s : α),
    (runHistory sys ⟨s, past⟩
      (List.replicate past.length HistoryEvent.undo)).past = [] := by
  intro past
  induction past with
  | nil => intro s; rfl
  | cons prev rest ih =>
      intro s
      show (runHistory sys ⟨prev, rest⟩
        (List.replicate rest.length HistoryEvent.undo)).past = []
      exact ih prev

/-- The stack after a stream is at most the initial depth plus
    the number of events: history cannot grow faster than work
    arrives. -/
theorem runHistory_past_length_le {α P : Type}
    (sys : GateSystem α P) :
    ∀ (es : List (HistoryEvent P)) (h : HistoryState α),
    (runHistory sys h es).past.length
      ≤ h.past.length + es.length := by
  intro es
  induction es with
  | nil => intro h; show h.past.length ≤ h.past.length + 0; omega
  | cons e rest ih =>
      intro h
      have hstep := stepHistory_past_length_le sys h e
      have hrest := ih (stepHistory sys h e)
      show (runHistory sys (stepHistory sys h e) rest).past.length
        ≤ h.past.length + (rest.length + 1)
      omega

/-- The plain Phase 29 gate is the special case with no undos: a
    propose-only stream lands on exactly the gated run's state,
    whatever stack it started with. Rollback strictly
    generalises the one-step gate. -/
theorem runHistory_propose_eq_runGated {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α) (past : List α),
    (runHistory sys ⟨s, past⟩
      (ps.map HistoryEvent.propose)).current
      = runGated sys s ps := by
  intro ps
  induction ps with
  | nil => intro s past; rfl
  | cons p rest ih =>
      intro s past
      show (runHistory sys
          (stepHistory sys ⟨s, past⟩ (.propose p))
          (rest.map HistoryEvent.propose)).current
        = runGated sys (stepGated sys s p) rest
      by_cases hsafe : sys.invariant (sys.step s p) = true
      · rw [stepHistory_accepts sys ⟨s, past⟩ p hsafe,
          stepGated_accepts_safe sys s p hsafe]
        exact ih (sys.step s p) (s :: past)
      · have hfalse : sys.invariant (sys.step s p) = false := by
          simpa [Bool.not_eq_true] using hsafe
        rw [stepHistory_rejects sys ⟨s, past⟩ p hfalse,
          stepGated_rejects_unsafe sys s p hfalse]
        exact ih s past

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint carries the stack, so resuming cannot silently
    lose undo depth or resurrect an undone change. -/
theorem runHistory_append {α P : Type} (sys : GateSystem α P) :
    ∀ (es₁ es₂ : List (HistoryEvent P)) (h : HistoryState α),
    runHistory sys h (es₁ ++ es₂)
      = runHistory sys (runHistory sys h es₁) es₂ := by
  intro es₁
  induction es₁ with
  | nil => intro es₂ h; rfl
  | cons e rest ih =>
      intro es₂ h
      show runHistory sys (stepHistory sys h e) (rest ++ es₂)
        = runHistory sys
            (runHistory sys (stepHistory sys h e) rest) es₂
      exact ih es₂ (stepHistory sys h e)

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    sell 4 lands (stock 6), an oversell is rejected and leaves no
    history entry, so the next undo takes back the sale of 4
    itself (stock 10 again) — the rejection cannot shield it.
    Sell 3 and restock 5 land (stock 12), two undos walk back to
    10, a third undo on the empty stack is inert, and a final
    sale of 10 lands. Ends at stock 0 with one history entry,
    checked by `decide`. -/

example :
    runHistory inventorySystem ⟨⟨10, 0⟩, []⟩
      [.propose (InvOp.sell 4),     -- lands, stock 6
       .propose (InvOp.sell 999),   -- rejected, no history entry
       .undo,                       -- undoes sell 4, stock 10
       .propose (InvOp.sell 3),     -- lands, stock 7
       .propose (InvOp.restock 5),  -- lands, stock 12
       .undo,                       -- back to stock 7
       .undo,                       -- back to stock 10
       .undo,                       -- empty stack: inert
       .propose (InvOp.sell 10)]    -- lands, stock 0
      = ⟨⟨0, 0⟩, [⟨10, 0⟩]⟩ := by decide

/-- No redo: after undoing a sale and landing a different one,
    the abandoned branch is gone — undo returns to the restored
    state, never to the abandoned sale's result. -/
example :
    runHistory inventorySystem ⟨⟨10, 0⟩, []⟩
      [.propose (InvOp.sell 4),  -- stock 6
       .undo,                    -- stock 10, branch abandoned
       .propose (InvOp.sell 1),  -- stock 9
       .undo]                    -- stock 10, not 6: no redo
      = ⟨⟨10, 0⟩, []⟩ := by decide
