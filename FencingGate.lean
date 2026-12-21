import QueueGate

/-! Phase 56: fencing gate — a stale holder can never write again.

Phase 54's lease answers "who may write now", but a lease alone has
a classic hole: holder A pauses (GC stall, network partition, a
slow model call), its lease expires, holder B takes over and writes
— then A wakes up still believing it holds the lease and writes on
top of B's work. Expiry cannot retract a belief.

The standard fix is a fencing token: every takeover issues a
strictly larger epoch number, and the gate itself — the frozen
root of trust, not the holders — remembers the current epoch and
only accepts proposals carrying exactly that token. Phase 56 puts
that check inside the gate:

* `advance` (a takeover) increments the epoch by exactly one and
  never touches the state (`stepFenced_advance`);
* a proposal carrying the current epoch goes through the plain
  Phase 29 gate (`stepFenced_propose_current`), so safe current
  work lands verbatim (`stepFenced_accepts`) and unsafe current
  work is still refused (`stepFenced_rejects_unsafe`) — holding
  the current token does not override the invariant;
* a proposal carrying any other token — stale (`stepFenced_stale`,
  token below the epoch) or from the future
  (`stepFenced_future`, token above it) — is a total no-op,
  however safe it would have been (`stepFenced_wrong_token`).
  In particular, after one `advance`, the previous holder's whole
  remaining stream is inert (`runFenced_advance_stale_stream`):
  waking up late earns nothing;
* the epoch never decreases and grows by exactly the number of
  advances in the stream (`runFenced_epoch_eq`), so no event
  sequence can rewind the fence and resurrect an old token;
* a stream that never advances and always carries the current
  token is exactly the Phase 29 gated run
  (`runFenced_current_eq_runGated`) — fencing honest, current
  work costs it nothing;
* any event stream preserves the invariant
  (`runFenced_preserves`) and streams compose over concatenation
  (`runFenced_append` — the checkpoint must carry the epoch, or
  resume would silently re-admit every stale holder).

Honest scope: tokens are caller-supplied numbers. This proves the
gate's arithmetic over them — monotonic epoch, exact-token
acceptance — not that a token was issued to the right holder, that
holders cannot forge or guess the current epoch (that is the
authorisation problem of Phases 43/44/49), or that `advance` is
only sent on a genuine takeover. Who may send `advance` is the
caller's problem; what is proved is that once it is sent, every
older token is dead forever, with no cooperation from its holder.
-/

/-- Fenced state: the current state and the current epoch. Only
    proposals carrying exactly this epoch are considered. -/
structure FencedState (α : Type) where
  current : α
  epoch : Nat
deriving DecidableEq

/-- Events of the fencing gate: advance the epoch (a takeover,
    fencing out every older token), or propose work carrying the
    token the proposer believes is current. -/
inductive FencingEvent (P : Type) where
  | advance
  | propose (token : Nat) (proposal : P)
deriving DecidableEq

/-- The fencing gate, one step. `advance` increments the epoch
    and leaves the state untouched; a proposal is gated exactly
    as in Phase 29 iff its token is the current epoch, and is a
    total no-op otherwise. -/
def stepFenced {α P : Type} (sys : GateSystem α P)
    (st : FencedState α) : FencingEvent P -> FencedState α
  | .advance => ⟨st.current, st.epoch + 1⟩
  | .propose token p =>
      if token = st.epoch then ⟨stepGated sys st.current p, st.epoch⟩
      else st

/-- Advancing increments the epoch by exactly one and never
    touches the state: a takeover is not itself a write. -/
theorem stepFenced_advance {α P : Type} (sys : GateSystem α P)
    (s : α) (epoch : Nat) :
    stepFenced sys ⟨s, epoch⟩ FencingEvent.advance
      = ⟨s, epoch + 1⟩ := rfl

/-- A proposal carrying the current epoch is judged by exactly
    the Phase 29 gate, epoch unchanged. -/
theorem stepFenced_propose_current {α P : Type}
    (sys : GateSystem α P) (s : α) (epoch : Nat) (p : P) :
    stepFenced sys ⟨s, epoch⟩ (.propose epoch p)
      = ⟨stepGated sys s p, epoch⟩ := by
  simp [stepFenced]

/-- Safe current-token work lands verbatim. -/
theorem stepFenced_accepts {α P : Type} (sys : GateSystem α P)
    (s : α) (epoch : Nat) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true) :
    stepFenced sys ⟨s, epoch⟩ (.propose epoch p)
      = ⟨sys.step s p, epoch⟩ := by
  rw [stepFenced_propose_current, stepGated_accepts_safe sys s p hsafe]

/-- Holding the current token does not override the invariant:
    unsafe current-token work is refused whole. -/
theorem stepFenced_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (s : α) (epoch : Nat) (p : P)
    (hunsafe : sys.invariant (sys.step s p) = false) :
    stepFenced sys ⟨s, epoch⟩ (.propose epoch p) = ⟨s, epoch⟩ := by
  rw [stepFenced_propose_current, stepGated_rejects_unsafe sys s p hunsafe]

/-- Any token other than the current epoch is a total no-op,
    however safe the proposal would have been. The gate does not
    even consult the invariant for a fenced-out proposer. -/
theorem stepFenced_wrong_token {α P : Type} (sys : GateSystem α P)
    (st : FencedState α) (token : Nat) (p : P)
    (h : token ≠ st.epoch) :
    stepFenced sys st (.propose token p) = st := by
  simp [stepFenced, h]

/-- A stale token (below the current epoch — the woken-up old
    holder) is inert. -/
theorem stepFenced_stale {α P : Type} (sys : GateSystem α P)
    (st : FencedState α) (token : Nat) (p : P)
    (h : token < st.epoch) :
    stepFenced sys st (.propose token p) = st :=
  stepFenced_wrong_token sys st token p (Nat.ne_of_lt h)

/-- A future token (above the current epoch — never issued, or
    guessed) is equally inert: only exact equality lands. -/
theorem stepFenced_future {α P : Type} (sys : GateSystem α P)
    (st : FencedState α) (token : Nat) (p : P)
    (h : st.epoch < token) :
    stepFenced sys st (.propose token p) = st :=
  stepFenced_wrong_token sys st token p (Nat.ne_of_gt h)

/-- One fenced step preserves the invariant. -/
theorem stepFenced_preserves {α P : Type} (sys : GateSystem α P)
    (st : FencedState α) (e : FencingEvent P)
    (h : sys.invariant st.current = true) :
    sys.invariant (stepFenced sys st e).current = true := by
  obtain ⟨s, epoch⟩ := st
  cases e with
  | advance => exact h
  | propose token p =>
      by_cases ht : token = epoch
      · subst ht
        rw [stepFenced_propose_current]
        exact stepGated_preserves sys s p h
      · rw [stepFenced_wrong_token sys ⟨s, epoch⟩ token p ht]
        exact h

/-- The epoch never decreases in one step. -/
theorem stepFenced_epoch_le {α P : Type} (sys : GateSystem α P)
    (st : FencedState α) (e : FencingEvent P) :
    st.epoch ≤ (stepFenced sys st e).epoch := by
  obtain ⟨s, epoch⟩ := st
  cases e with
  | advance => simp [stepFenced]
  | propose token p =>
      by_cases ht : token = epoch
      · subst ht; rw [stepFenced_propose_current]; exact Nat.le_refl _
      · rw [stepFenced_wrong_token sys ⟨s, epoch⟩ token p ht]
        exact Nat.le_refl _

def runFenced {α P : Type} (sys : GateSystem α P) :
    FencedState α -> List (FencingEvent P) -> FencedState α
  | st, [] => st
  | st, e :: rest => runFenced sys (stepFenced sys st e) rest

/-- Any event stream preserves the invariant: no interleaving of
    takeovers, stale writes and current writes ever lands an
    unsafe state. -/
theorem runFenced_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (es : List (FencingEvent P)) (st : FencedState α),
    sys.invariant st.current = true ->
    sys.invariant (runFenced sys st es).current = true := by
  intro es
  induction es with
  | nil => intro st h; exact h
  | cons e rest ih =>
      intro st h
      exact ih _ (stepFenced_preserves sys st e h)

/-- How many takeovers a stream contains. -/
def countAdvances {P : Type} : List (FencingEvent P) -> Nat
  | [] => 0
  | .advance :: rest => countAdvances rest + 1
  | .propose _ _ :: rest => countAdvances rest

/-- Exact epoch accounting: the final epoch is the initial epoch
    plus exactly the number of advances — proposals never move
    the fence, and nothing rewinds it. -/
theorem runFenced_epoch_eq {α P : Type} (sys : GateSystem α P) :
    ∀ (es : List (FencingEvent P)) (st : FencedState α),
    (runFenced sys st es).epoch = st.epoch + countAdvances es := by
  intro es
  induction es with
  | nil => intro st; simp [runFenced, countAdvances]
  | cons e rest ih =>
      intro st
      obtain ⟨s, epoch⟩ := st
      cases e with
      | advance =>
          show (runFenced sys (stepFenced sys ⟨s, epoch⟩ .advance) rest).epoch
            = epoch + countAdvances (FencingEvent.advance :: rest)
          rw [stepFenced_advance, ih]
          simp [countAdvances]
          omega
      | propose token p =>
          show (runFenced sys (stepFenced sys ⟨s, epoch⟩ (.propose token p)) rest).epoch
            = epoch + countAdvances (FencingEvent.propose token p :: rest)
          rw [ih]
          simp only [countAdvances]
          by_cases ht : token = epoch
          · subst ht; rw [stepFenced_propose_current]
          · rw [stepFenced_wrong_token sys ⟨s, epoch⟩ token p ht]

/-- The epoch at the end of any stream is at least the epoch at
    the start: an old token can never become current again. -/
theorem runFenced_epoch_le {α P : Type} (sys : GateSystem α P)
    (es : List (FencingEvent P)) (st : FencedState α) :
    st.epoch ≤ (runFenced sys st es).epoch := by
  rw [runFenced_epoch_eq]
  omega

/-- A whole stream carrying one wrong token changes nothing at
    any length: the fenced-out holder can retry forever for free,
    it will never land. -/
theorem runFenced_wrong_token_stream {α P : Type}
    (sys : GateSystem α P) (token : Nat) :
    ∀ (ps : List P) (st : FencedState α),
    token ≠ st.epoch ->
    runFenced sys st (ps.map (FencingEvent.propose token)) = st := by
  intro ps
  induction ps with
  | nil => intro st _; rfl
  | cons p rest ih =>
      intro st h
      show runFenced sys
          (stepFenced sys st (.propose token p))
          (rest.map (FencingEvent.propose token)) = st
      rw [stepFenced_wrong_token sys st token p h]
      exact ih st h

/-- The headline: after a single takeover, the previous holder's
    entire remaining stream — every proposal it will ever send
    with its old token — is inert. It does not matter that the
    old holder never learned it was replaced. -/
theorem runFenced_advance_stale_stream {α P : Type}
    (sys : GateSystem α P) (s : α) (epoch : Nat) (ps : List P) :
    runFenced sys ⟨s, epoch⟩
        (FencingEvent.advance
          :: ps.map (FencingEvent.propose epoch))
      = ⟨s, epoch + 1⟩ := by
  show runFenced sys
      (stepFenced sys ⟨s, epoch⟩ FencingEvent.advance)
      (ps.map (FencingEvent.propose epoch)) = ⟨s, epoch + 1⟩
  rw [stepFenced_advance]
  exact runFenced_wrong_token_stream sys epoch ps ⟨s, epoch + 1⟩
    (by simp)

/-- The plain Phase 29 gate is the special case of never
    advancing and always carrying the current token: fencing
    honest current work changes no outcome. -/
theorem runFenced_current_eq_runGated {α P : Type}
    (sys : GateSystem α P) (epoch : Nat) :
    ∀ (ps : List P) (s : α),
    runFenced sys ⟨s, epoch⟩ (ps.map (FencingEvent.propose epoch))
      = ⟨runGated sys s ps, epoch⟩ := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      show runFenced sys
          (stepFenced sys ⟨s, epoch⟩ (.propose epoch p))
          (rest.map (FencingEvent.propose epoch))
        = ⟨runGated sys (stepGated sys s p) rest, epoch⟩
      rw [stepFenced_propose_current]
      exact ih (stepGated sys s p)

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint carries the epoch, so resuming neither re-admits
    a stale holder nor fences out the current one. -/
theorem runFenced_append {α P : Type} (sys : GateSystem α P) :
    ∀ (es₁ es₂ : List (FencingEvent P)) (st : FencedState α),
    runFenced sys st (es₁ ++ es₂)
      = runFenced sys (runFenced sys st es₁) es₂ := by
  intro es₁
  induction es₁ with
  | nil => intro es₂ st; rfl
  | cons e rest ih =>
      intro es₂ st
      show runFenced sys (stepFenced sys st e) (rest ++ es₂)
        = runFenced sys (runFenced sys (stepFenced sys st e) rest) es₂
      exact ih es₂ (stepFenced sys st e)

/-! Concrete instance on the Phase 29 inventory domain, stock 10,
    epoch 1: the current holder sells 4, a takeover advances to
    epoch 2, the old holder wakes up and its sale of 6 is inert,
    a guessed future token's restock is inert, the new holder's
    oversell is refused by the invariant, and its sale of 6
    lands. Ends at stock 0, epoch 2, checked by `decide`. -/

example :
    runFenced inventorySystem ⟨⟨10, 0⟩, 1⟩
      [.propose 1 (InvOp.sell 4),       -- current: lands, stock 6
       .advance,                        -- takeover: epoch 2
       .propose 1 (InvOp.sell 6),       -- stale holder: inert
       .propose 3 (InvOp.restock 100),  -- future token: inert
       .propose 2 (InvOp.sell 999),     -- current but unsafe: refused
       .propose 2 (InvOp.sell 6)]       -- current and safe: lands
      = ⟨⟨0, 0⟩, 2⟩ := by decide

/-- Two takeovers fence out both earlier epochs: neither the
    epoch-1 nor the epoch-2 token can move the state afterwards,
    only epoch 3 can. -/
example :
    runFenced inventorySystem ⟨⟨10, 0⟩, 1⟩
      [.advance, .advance,
       .propose 1 (InvOp.sell 10),
       .propose 2 (InvOp.sell 10),
       .propose 3 (InvOp.sell 10)]
      = ⟨⟨0, 0⟩, 3⟩ := by decide
