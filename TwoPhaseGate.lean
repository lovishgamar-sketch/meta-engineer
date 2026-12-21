import CircuitBreakerGate

/-! Phase 52: two-phase gate — prepare / commit / abort inside the
gate.

Every earlier gate decides a proposal in the same step it arrives.
Real agent workflows often split that decision: a proposer first
*prepares* a change (plan, dry-run, human review), and only later
*commits* it — or aborts. That split opens three classic holes,
and this phase closes each by proof:

* preparing must not itself change anything
  (`stepTwoPhase_prepare_state`) — a plan is not an application;
* a second prepare cannot hijack the pending slot
  (`stepTwoPhase_prepare_first_wins`) — the first prepared
  proposal is the one a later commit will judge;
* commit re-validates against the invariant *at commit time*,
  on the state as it stands then (`stepTwoPhase_commit_accepts`,
  `stepTwoPhase_commit_rejects_unsafe`) — being safe when
  prepared earns a proposal nothing, so a stale plan cannot land
  on a state that has since moved (the check-then-act / TOCTOU
  hole). The theorems quantify over whatever state the commit
  meets, which is exactly the composition case: other gates,
  other domains, or a resumed checkpoint may have moved it.

Commit always clears the pending slot, accepted or rejected
(`stepTwoPhase_commit_clears`), so a double commit is inert the
second time (`stepTwoPhase_double_commit`) and a rejected
proposal cannot be retried by committing again. Abort discards
the pending proposal and never touches the state
(`stepTwoPhase_abort`). A stream containing no commit at all —
any number of prepares and aborts — changes nothing
(`runTwoPhase_no_commit_inert`). And the plain Phase 29 gate is
the special case where every proposal is prepared and immediately
committed (`runTwoPhase_prepare_commit_eq_runGated`), so the
two-phase discipline strictly generalises it.

Honest scope: one pending slot, not a set of concurrent
transactions — two proposers preparing at once contend for the
single slot and the loser is silently ignored, which is safe but
not fair (Phase 31 fairness is not claimed here). There is no
durability or crash-recovery claim: the pending slot lives in the
model state, and `runTwoPhase_append` only says a checkpoint that
carries it resumes exactly. Who may send prepare/commit/abort is
the caller's authorisation problem (Phases 43/44/49 compose, but
that composition is not proved here), and a prepared proposal
that is never committed simply never lands — no liveness claim.
-/

/-- Events of the two-phase gate: prepare a proposal into the
    pending slot, commit whatever is pending, or abort it. -/
inductive TwoPhaseEvent (P : Type) where
  | prepare (p : P)
  | commit
  | abort

/-- Is this event a commit? (Used to state the no-commit inertness
    theorem without needing decidable equality on proposals.) -/
def TwoPhaseEvent.isCommit {P : Type} : TwoPhaseEvent P -> Bool
  | .commit => true
  | _ => false

/-- The two-phase gate, one step. Prepare fills an empty pending
    slot and is ignored while one is occupied (first wins); commit
    re-checks the invariant on the current state and always clears
    the slot; abort discards the pending proposal. Prepare and
    abort never touch the state. -/
def stepTwoPhase {α P : Type} (sys : GateSystem α P)
    (pending : Option P) (s : α) :
    TwoPhaseEvent P -> Option P × α
  | .prepare p =>
      match pending with
      | none => (some p, s)
      | some q => (some q, s)
  | .commit =>
      match pending with
      | none => (none, s)
      | some p =>
          if sys.invariant (sys.step s p) then
            (none, sys.step s p)
          else
            (none, s)
  | .abort => (none, s)

/-- Preparing into an empty slot stores the proposal and changes
    nothing else. -/
theorem stepTwoPhase_prepare_none {α P : Type}
    (sys : GateSystem α P) (s : α) (p : P) :
    stepTwoPhase sys none s (.prepare p) = (some p, s) := rfl

/-- First wins: preparing while a proposal is already pending is
    ignored, so a later proposer cannot swap out the proposal a
    commit will judge. -/
theorem stepTwoPhase_prepare_first_wins {α P : Type}
    (sys : GateSystem α P) (s : α) (q p : P) :
    stepTwoPhase sys (some q) s (.prepare p) = (some q, s) := rfl

/-- Prepare never applies: whatever the pending slot holds, a
    prepare event leaves the state bit-for-bit untouched. A plan
    is not an application. -/
theorem stepTwoPhase_prepare_state {α P : Type}
    (sys : GateSystem α P) (pending : Option P) (s : α) (p : P) :
    (stepTwoPhase sys pending s (.prepare p)).2 = s := by
  cases pending <;> rfl

/-- Abort discards the pending proposal and never touches the
    state, whether or not anything was pending. -/
theorem stepTwoPhase_abort {α P : Type} (sys : GateSystem α P)
    (pending : Option P) (s : α) :
    stepTwoPhase sys pending s .abort = (none, s) := rfl

/-- Committing with nothing pending is a total no-op. -/
theorem stepTwoPhase_commit_none {α P : Type}
    (sys : GateSystem α P) (s : α) :
    stepTwoPhase sys none s .commit = (none, s) := rfl

/-- Commit accepts exactly when the prepared proposal is safe on
    the state as it stands at commit time, and applies it
    verbatim. -/
theorem stepTwoPhase_commit_accepts {α P : Type}
    (sys : GateSystem α P) (s : α) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true) :
    stepTwoPhase sys (some p) s .commit = (none, sys.step s p) := by
  simp [stepTwoPhase, hsafe]

/-- Commit re-validates: a prepared proposal that is unsafe on the
    commit-time state is refused whole, however safe it may have
    been when prepared. Preparation earns no credit — this is the
    check-then-act hole, closed. -/
theorem stepTwoPhase_commit_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (s : α) (p : P)
    (hunsafe : sys.invariant (sys.step s p) = false) :
    stepTwoPhase sys (some p) s .commit = (none, s) := by
  simp [stepTwoPhase, hunsafe]

/-- Commit always clears the pending slot, accepted or rejected:
    a rejected proposal cannot be retried by committing again,
    and an accepted one cannot be applied twice. -/
theorem stepTwoPhase_commit_clears {α P : Type}
    (sys : GateSystem α P) (pending : Option P) (s : α) :
    (stepTwoPhase sys pending s .commit).1 = none := by
  cases pending with
  | none => rfl
  | some p =>
      by_cases hsafe : sys.invariant (sys.step s p) = true
      · rw [stepTwoPhase_commit_accepts sys s p hsafe]
      · have hfalse : sys.invariant (sys.step s p) = false := by
          simpa [Bool.not_eq_true] using hsafe
        rw [stepTwoPhase_commit_rejects_unsafe sys s p hfalse]

/-- Double commit is inert the second time: committing an
    already-committed (or already-rejected) proposal changes
    nothing further. -/
theorem stepTwoPhase_double_commit {α P : Type}
    (sys : GateSystem α P) (pending : Option P) (s : α) :
    stepTwoPhase sys (stepTwoPhase sys pending s .commit).1
        (stepTwoPhase sys pending s .commit).2 .commit
      = (none, (stepTwoPhase sys pending s .commit).2) := by
  rw [stepTwoPhase_commit_clears sys pending s]
  exact stepTwoPhase_commit_none sys _

/-- One two-phase step never breaks the invariant, whichever event
    arrives. -/
theorem stepTwoPhase_preserves {α P : Type} (sys : GateSystem α P)
    (pending : Option P) (s : α) (e : TwoPhaseEvent P)
    (h : sys.invariant s = true) :
    sys.invariant (stepTwoPhase sys pending s e).2 = true := by
  cases e with
  | prepare p =>
      rw [stepTwoPhase_prepare_state sys pending s p]
      exact h
  | abort =>
      rw [stepTwoPhase_abort sys pending s]
      exact h
  | commit =>
      cases pending with
      | none =>
          rw [stepTwoPhase_commit_none sys s]
          exact h
      | some p =>
          by_cases hsafe : sys.invariant (sys.step s p) = true
          · rw [stepTwoPhase_commit_accepts sys s p hsafe]
            exact hsafe
          · have hfalse : sys.invariant (sys.step s p) = false := by
              simpa [Bool.not_eq_true] using hsafe
            rw [stepTwoPhase_commit_rejects_unsafe sys s p hfalse]
            exact h

/-- Run a whole event list through the two-phase gate, threading
    the pending slot. -/
def runTwoPhase {α P : Type} (sys : GateSystem α P) :
    Option P -> α -> List (TwoPhaseEvent P) -> Option P × α
  | pending, s, [] => (pending, s)
  | pending, s, e :: rest =>
      runTwoPhase sys (stepTwoPhase sys pending s e).1
        (stepTwoPhase sys pending s e).2 rest

/-- Headline: ANY event stream — prepares, commits and aborts in
    any order, from any proposer — preserves the invariant. -/
theorem runTwoPhase_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (es : List (TwoPhaseEvent P)) (pending : Option P) (s : α),
    sys.invariant s = true ->
    sys.invariant (runTwoPhase sys pending s es).2 = true := by
  intro es
  induction es with
  | nil => intro pending s h; exact h
  | cons e rest ih =>
      intro pending s h
      show sys.invariant
        (runTwoPhase sys (stepTwoPhase sys pending s e).1
          (stepTwoPhase sys pending s e).2 rest).2 = true
      exact ih _ _ (stepTwoPhase_preserves sys pending s e h)

/-- A stream with no commit in it changes nothing at all, however
    many proposals are prepared and aborted: only commit can move
    the state, so planning and cancelling are free of side
    effects. -/
theorem runTwoPhase_no_commit_inert {α P : Type}
    (sys : GateSystem α P) :
    ∀ (es : List (TwoPhaseEvent P)) (pending : Option P) (s : α),
    (∀ e ∈ es, e.isCommit = false) ->
    (runTwoPhase sys pending s es).2 = s := by
  intro es
  induction es with
  | nil => intro pending s _; rfl
  | cons e rest ih =>
      intro pending s hnone
      have hhead : e.isCommit = false :=
        hnone e (by simp)
      have htail : ∀ e' ∈ rest, e'.isCommit = false :=
        fun e' he' => hnone e' (by simp [he'])
      show (runTwoPhase sys (stepTwoPhase sys pending s e).1
          (stepTwoPhase sys pending s e).2 rest).2 = s
      rw [ih _ _ htail]
      cases e with
      | prepare p =>
          exact stepTwoPhase_prepare_state sys pending s p
      | abort =>
          rw [stepTwoPhase_abort sys pending s]
      | commit =>
          simp [TwoPhaseEvent.isCommit] at hhead

/-- The plain Phase 29 gate is the special case where every
    proposal is prepared and immediately committed: same final
    state, pending slot empty at the end. The two-phase discipline
    strictly generalises the one-step gate. -/
theorem runTwoPhase_prepare_commit_eq_runGated {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α),
    runTwoPhase sys none s
        (ps.flatMap fun p => [.prepare p, .commit])
      = (none, runGated sys s ps) := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      have hflat : (p :: rest).flatMap
            (fun q => [TwoPhaseEvent.prepare q, .commit])
          = .prepare p :: .commit ::
              rest.flatMap (fun q => [.prepare q, .commit]) := rfl
      rw [hflat]
      show runTwoPhase sys
            (stepTwoPhase sys (some p) s .commit).1
            (stepTwoPhase sys (some p) s .commit).2
            (rest.flatMap fun q => [.prepare q, .commit])
          = (none, runGated sys (stepGated sys s p) rest)
      by_cases hsafe : sys.invariant (sys.step s p) = true
      · rw [stepTwoPhase_commit_accepts sys s p hsafe,
          stepGated_accepts_safe sys s p hsafe]
        exact ih (sys.step s p)
      · have hfalse : sys.invariant (sys.step s p) = false := by
          simpa [Bool.not_eq_true] using hsafe
        rw [stepTwoPhase_commit_rejects_unsafe sys s p hfalse,
          stepGated_rejects_unsafe sys s p hfalse]
        exact ih s

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint carries the pending slot, so resuming cannot drop
    a prepared proposal or resurrect a committed one. -/
theorem runTwoPhase_append {α P : Type} (sys : GateSystem α P) :
    ∀ (es₁ es₂ : List (TwoPhaseEvent P)) (pending : Option P)
      (s : α),
    runTwoPhase sys pending s (es₁ ++ es₂)
      = runTwoPhase sys (runTwoPhase sys pending s es₁).1
          (runTwoPhase sys pending s es₁).2 es₂ := by
  intro es₁
  induction es₁ with
  | nil => intro es₂ pending s; rfl
  | cons e rest ih =>
      intro es₂ pending s
      show runTwoPhase sys (stepTwoPhase sys pending s e).1
            (stepTwoPhase sys pending s e).2 (rest ++ es₂)
          = runTwoPhase sys
              (runTwoPhase sys (stepTwoPhase sys pending s e).1
                (stepTwoPhase sys pending s e).2 rest).1
              (runTwoPhase sys (stepTwoPhase sys pending s e).1
                (stepTwoPhase sys pending s e).2 rest).2 es₂
      exact ih es₂ (stepTwoPhase sys pending s e).1
        (stepTwoPhase sys pending s e).2

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    a prepared sale of 4 cannot be hijacked by a second prepare of
    an oversell, the commit lands the 4, a double commit is inert,
    an aborted oversell never lands, a committed oversell is
    refused at commit-time re-validation and cleared, and a final
    prepared sale of the remaining 6 lands. Ends with an empty
    pending slot, stock 0, checked by `decide`. -/

example :
    runTwoPhase inventorySystem none ⟨10, 0⟩
      [.prepare (InvOp.sell 4),    -- pending: sell 4, stock 10
       .prepare (InvOp.sell 999),  -- first wins: ignored
       .commit,                    -- lands sell 4, stock 6
       .commit,                    -- double commit: inert
       .prepare (InvOp.sell 999),  -- pending: oversell
       .abort,                     -- discarded, stock 6
       .commit,                    -- nothing pending: inert
       .prepare (InvOp.sell 999),  -- pending: oversell again
       .commit,                    -- re-validation refuses, cleared
       .prepare (InvOp.sell 6),    -- pending: sell 6
       .commit]                    -- lands, stock 0
      = (none, ⟨0, 0⟩) := by decide

example :
    runTwoPhase inventorySystem none ⟨10, 0⟩
      [.prepare (InvOp.sell 999),  -- plan only: stock untouched
       .prepare (InvOp.sell 1),    -- first wins: still the oversell
       .abort]                     -- cancelled: stock untouched
      = (none, ⟨10, 0⟩) := by decide
