import LeaseGate

/-! Phase 55: bounded queue gate — backpressure and FIFO order.

Every earlier gate judges a proposal the moment it arrives.
A real ensemble does not work that way: proposers produce work
faster than the gate (or the human reviewer, or the downstream
system) consumes it, so proposals wait in a queue. Two failure
modes appear that no earlier phase models: the queue grows
without bound (memory / cost blow-up under a flooding proposer),
and a later proposal overtakes an earlier one it depended on.

This phase puts a bounded FIFO queue inside the gate:

* `enqueue` appends to the back only while
  `pending.length < cap`; at capacity it is a total no-op
  (`stepQueueGate_enqueue_full`), for a whole flooding stream
  (`runQueueGate_enqueue_full_stream`) — backpressure is refusal,
  never silent growth, and a zero capacity admits nothing
  (`stepQueueGate_enqueue_zero_cap`);
* `process` removes exactly the head and puts it through the
  plain Phase 29 gate (`stepQueueGate_process_cons`), so the head
  lands iff it is safe (`stepQueueGate_process_accepts`) and an
  unsafe head is dropped, not retried forever and not allowed
  to block the queue (`stepQueueGate_process_rejects`); processing
  an empty queue is inert (`stepQueueGate_process_empty`);
* the pending length never exceeds `max cap initial`
  (`runQueueGate_length_le_max`), hence never exceeds `cap` from
  a within-capacity start (`runQueueGate_length_le_cap`) — the
  bound is a theorem about every event stream, not a hope
  about proposer behaviour;
* order is FIFO by construction: enqueues append to the back
  (`stepQueueGate_enqueue_of_room`) and only the head is ever
  processed, so nothing enqueued later can land earlier;
  draining a queue is exactly the Phase 29 gated run over the
  pending list in order (`runQueueGate_drain_eq_runGated`), and
  enqueueing a whole batch that fits and then draining is
  exactly the gated run over that batch
  (`runQueueGate_enqueue_drain_eq_runGated`) — the queue costs
  honest work nothing and changes no outcome;
* any event stream preserves the invariant
  (`runQueueGate_preserves`) and streams compose over
  concatenation (`runQueueGate_append` — a checkpoint must carry
  the pending list, or resume would silently drop queued work
  or process it twice).

Honest scope: capacity is a count of proposals, not bytes or
cost (Phase 40 prices work; composing the two is not proved
here). A refused enqueue is dropped, not signalled — telling
the proposer to retry later is the caller's protocol, and no
liveness claim is made: if nobody sends `process`, nothing
lands, and a steady stream of enqueues at capacity loses the
overflow by design. FIFO is over arrival order in the event
stream; there is no priority, deadline (Phase 45) or fairness
between proposers (Phase 31) in this phase.
-/

/-- Queue state: the current state and the pending proposals,
    head first. -/
structure BoundedQueueState (α P : Type) where
  current : α
  pending : List P
deriving DecidableEq

/-- Events of the queue gate: enqueue a proposal at the back,
    or process (gate) the head proposal. -/
inductive QueueGateEvent (P : Type) where
  | enqueue (proposal : P)
  | process
deriving DecidableEq

/-- The bounded queue gate, one step. Enqueue appends only
    while there is room under `cap`; process gates exactly
    the head proposal through the Phase 29 gate and removes
    it whether it lands or not. -/
def stepQueueGate {α P : Type} (sys : GateSystem α P) (cap : Nat)
    (st : BoundedQueueState α P) : QueueGateEvent P -> BoundedQueueState α P
  | .enqueue p =>
      if st.pending.length < cap then
        ⟨st.current, st.pending ++ [p]⟩
      else st
  | .process =>
      match st.pending with
      | [] => st
      | p :: rest => ⟨stepGated sys st.current p, rest⟩

/-- Enqueueing with room appends to the back: everything
    already pending stays ahead of the new proposal. -/
theorem stepQueueGate_enqueue_of_room {α P : Type}
    (sys : GateSystem α P) (cap : Nat) (s : α)
    (pending : List P) (p : P)
    (h : pending.length < cap) :
    stepQueueGate sys cap ⟨s, pending⟩ (.enqueue p)
      = ⟨s, pending ++ [p]⟩ := by
  simp [stepQueueGate, h]

/-- Enqueueing at (or over) capacity is a total no-op: the
    queue refuses rather than growing, and the current state
    is untouched. -/
theorem stepQueueGate_enqueue_full {α P : Type}
    (sys : GateSystem α P) (cap : Nat) (st : BoundedQueueState α P)
    (p : P) (h : cap ≤ st.pending.length) :
    stepQueueGate sys cap st (.enqueue p) = st := by
  simp [stepQueueGate, Nat.not_lt.mpr h]

/-- A zero capacity admits nothing, ever. -/
theorem stepQueueGate_enqueue_zero_cap {α P : Type}
    (sys : GateSystem α P) (st : BoundedQueueState α P) (p : P) :
    stepQueueGate sys 0 st (.enqueue p) = st :=
  stepQueueGate_enqueue_full sys 0 st p (Nat.zero_le _)

/-- Processing an empty queue is inert. -/
theorem stepQueueGate_process_empty {α P : Type}
    (sys : GateSystem α P) (cap : Nat) (s : α) :
    stepQueueGate sys cap ⟨s, []⟩ .process = ⟨s, []⟩ := by
  simp [stepQueueGate]

/-- Processing gates exactly the head through the Phase 29
    gate and leaves the rest queued in order. Nothing behind
    the head can overtake it. -/
theorem stepQueueGate_process_cons {α P : Type}
    (sys : GateSystem α P) (cap : Nat) (s : α)
    (p : P) (rest : List P) :
    stepQueueGate sys cap ⟨s, p :: rest⟩ .process
      = ⟨stepGated sys s p, rest⟩ := by
  simp [stepQueueGate]

/-- A safe head lands verbatim when processed. -/
theorem stepQueueGate_process_accepts {α P : Type}
    (sys : GateSystem α P) (cap : Nat) (s : α)
    (p : P) (rest : List P)
    (hsafe : sys.invariant (sys.step s p) = true) :
    stepQueueGate sys cap ⟨s, p :: rest⟩ .process
      = ⟨sys.step s p, rest⟩ := by
  rw [stepQueueGate_process_cons, stepGated_accepts_safe sys s p hsafe]

/-- An unsafe head is dropped and the state is untouched, so
    one bad proposal neither lands nor blocks the queue
    behind it. -/
theorem stepQueueGate_process_rejects {α P : Type}
    (sys : GateSystem α P) (cap : Nat) (s : α)
    (p : P) (rest : List P)
    (hunsafe : sys.invariant (sys.step s p) = false) :
    stepQueueGate sys cap ⟨s, p :: rest⟩ .process
      = ⟨s, rest⟩ := by
  rw [stepQueueGate_process_cons, stepGated_rejects_unsafe sys s p hunsafe]

/-- Enqueueing into an empty queue and processing immediately
    is exactly the plain gate: the queue adds no behaviour of
    its own to a single proposal. -/
theorem stepQueueGate_enqueue_process_empty {α P : Type}
    (sys : GateSystem α P) (cap : Nat) (s : α) (p : P)
    (hcap : 0 < cap) :
    stepQueueGate sys cap
        (stepQueueGate sys cap ⟨s, []⟩ (.enqueue p)) .process
      = ⟨stepGated sys s p, []⟩ := by
  rw [stepQueueGate_enqueue_of_room sys cap s [] p (by simpa using hcap)]
  simp [stepQueueGate_process_cons]

/-- One queue step never breaks the invariant: enqueue does
    not touch the state, and process is the Phase 29 gate. -/
theorem stepQueueGate_preserves {α P : Type}
    (sys : GateSystem α P) (cap : Nat) (st : BoundedQueueState α P)
    (e : QueueGateEvent P) (h : sys.invariant st.current = true) :
    sys.invariant (stepQueueGate sys cap st e).current = true := by
  obtain ⟨s, pending⟩ := st
  cases e with
  | enqueue p =>
      by_cases hr : pending.length < cap
      · rw [stepQueueGate_enqueue_of_room sys cap s pending p hr]
        exact h
      · rw [stepQueueGate_enqueue_full sys cap ⟨s, pending⟩ p
            (Nat.le_of_not_lt hr)]
        exact h
  | process =>
      cases pending with
      | nil => rw [stepQueueGate_process_empty]; exact h
      | cons p rest =>
          rw [stepQueueGate_process_cons]
          exact stepGated_preserves sys s p h

/-- One queue step grows the pending list to at most
    `max cap (previous length)`: enqueue only fires below
    `cap`, and process only shrinks the list. -/
theorem stepQueueGate_length_le_max {α P : Type}
    (sys : GateSystem α P) (cap : Nat) (st : BoundedQueueState α P)
    (e : QueueGateEvent P) :
    (stepQueueGate sys cap st e).pending.length
      ≤ max cap st.pending.length := by
  obtain ⟨s, pending⟩ := st
  cases e with
  | enqueue p =>
      by_cases hr : pending.length < cap
      · rw [stepQueueGate_enqueue_of_room sys cap s pending p hr]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [stepQueueGate_enqueue_full sys cap ⟨s, pending⟩ p
            (Nat.le_of_not_lt hr)]
        omega
  | process =>
      cases pending with
      | nil => rw [stepQueueGate_process_empty]; simp
      | cons p rest =>
          rw [stepQueueGate_process_cons]
          simp only [List.length_cons]
          omega

/-- Run a whole event list through the queue gate, threading
    the queue state. -/
def runQueueGate {α P : Type} (sys : GateSystem α P) (cap : Nat) :
    BoundedQueueState α P -> List (QueueGateEvent P) -> BoundedQueueState α P
  | st, [] => st
  | st, e :: rest => runQueueGate sys cap (stepQueueGate sys cap st e) rest

/-- Headline: ANY event stream — enqueues and processes in
    any order, from any proposers — preserves the invariant. -/
theorem runQueueGate_preserves {α P : Type}
    (sys : GateSystem α P) (cap : Nat) :
    ∀ (es : List (QueueGateEvent P)) (st : BoundedQueueState α P),
    sys.invariant st.current = true ->
    sys.invariant (runQueueGate sys cap st es).current = true := by
  intro es
  induction es with
  | nil => intro st h; exact h
  | cons e rest ih =>
      intro st h
      show sys.invariant
        (runQueueGate sys cap (stepQueueGate sys cap st e) rest).current
        = true
      exact ih _ (stepQueueGate_preserves sys cap st e h)

/-- The pending length after any stream is at most
    `max cap (initial length)`: a flooding proposer cannot
    grow the queue past capacity, however long the stream. -/
theorem runQueueGate_length_le_max {α P : Type}
    (sys : GateSystem α P) (cap : Nat) :
    ∀ (es : List (QueueGateEvent P)) (st : BoundedQueueState α P),
    (runQueueGate sys cap st es).pending.length
      ≤ max cap st.pending.length := by
  intro es
  induction es with
  | nil => intro st; show st.pending.length ≤ max cap st.pending.length; omega
  | cons e rest ih =>
      intro st
      show ((runQueueGate sys cap (stepQueueGate sys cap st e) rest).pending.length
        ≤ max cap st.pending.length)
      have h1 := ih (stepQueueGate sys cap st e)
      have h2 := stepQueueGate_length_le_max sys cap st e
      omega

/-- From a within-capacity start, the pending length never
    exceeds `cap` at the end of any stream. -/
theorem runQueueGate_length_le_cap {α P : Type}
    (sys : GateSystem α P) (cap : Nat)
    (es : List (QueueGateEvent P)) (st : BoundedQueueState α P)
    (h : st.pending.length ≤ cap) :
    (runQueueGate sys cap st es).pending.length ≤ cap := by
  have := runQueueGate_length_le_max sys cap es st
  omega

/-- A full queue refuses a whole flooding stream: enqueueing
    any number of proposals at capacity changes nothing. -/
theorem runQueueGate_enqueue_full_stream {α P : Type}
    (sys : GateSystem α P) (cap : Nat) :
    ∀ (ps : List P) (st : BoundedQueueState α P),
    cap ≤ st.pending.length ->
    runQueueGate sys cap st (ps.map QueueGateEvent.enqueue) = st := by
  intro ps
  induction ps with
  | nil => intro st _; rfl
  | cons p rest ih =>
      intro st h
      show runQueueGate sys cap
          (stepQueueGate sys cap st (.enqueue p))
          (rest.map QueueGateEvent.enqueue) = st
      rw [stepQueueGate_enqueue_full sys cap st p h]
      exact ih st h

/-- Processing an empty queue any number of times is inert. -/
theorem runQueueGate_process_empty_stream {α P : Type}
    (sys : GateSystem α P) (cap : Nat) :
    ∀ (n : Nat) (s : α),
    runQueueGate sys cap ⟨s, []⟩
        (List.replicate n QueueGateEvent.process)
      = ⟨s, []⟩ := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
      intro s
      show runQueueGate sys cap
          (stepQueueGate sys cap ⟨s, []⟩ .process)
          (List.replicate n QueueGateEvent.process)
        = ⟨s, []⟩
      rw [stepQueueGate_process_empty]
      exact ih s

/-- Streams compose over concatenation (checkpoint shape).
    The checkpoint carries the pending list, so resuming
    neither drops queued work nor processes it twice. -/
theorem runQueueGate_append {α P : Type}
    (sys : GateSystem α P) (cap : Nat) :
    ∀ (es₁ es₂ : List (QueueGateEvent P)) (st : BoundedQueueState α P),
    runQueueGate sys cap st (es₁ ++ es₂)
      = runQueueGate sys cap (runQueueGate sys cap st es₁) es₂ := by
  intro es₁
  induction es₁ with
  | nil => intro es₂ st; rfl
  | cons e rest ih =>
      intro es₂ st
      show runQueueGate sys cap (stepQueueGate sys cap st e) (rest ++ es₂)
        = runQueueGate sys cap
            (runQueueGate sys cap (stepQueueGate sys cap st e) rest) es₂
      exact ih es₂ (stepQueueGate sys cap st e)

/-- Draining a queue — processing exactly as many times as
    there are pending proposals — is exactly the plain
    Phase 29 gated run over the pending list in FIFO order,
    ending with an empty queue. The queue reorders nothing. -/
theorem runQueueGate_drain_eq_runGated {α P : Type}
    (sys : GateSystem α P) (cap : Nat) :
    ∀ (ps : List P) (s : α),
    runQueueGate sys cap ⟨s, ps⟩
        (List.replicate ps.length QueueGateEvent.process)
      = ⟨runGated sys s ps, []⟩ := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      show runQueueGate sys cap
          (stepQueueGate sys cap ⟨s, p :: rest⟩ .process)
          (List.replicate rest.length QueueGateEvent.process)
        = ⟨runGated sys (stepGated sys s p) rest, []⟩
      rw [stepQueueGate_process_cons]
      exact ih (stepGated sys s p)

/-- Enqueueing a batch that fits appends it whole, in order,
    behind whatever is already pending. -/
theorem runQueueGate_enqueue_all {α P : Type}
    (sys : GateSystem α P) (cap : Nat) :
    ∀ (ps : List P) (s : α) (pending : List P),
    pending.length + ps.length ≤ cap ->
    runQueueGate sys cap ⟨s, pending⟩ (ps.map QueueGateEvent.enqueue)
      = ⟨s, pending ++ ps⟩ := by
  intro ps
  induction ps with
  | nil => intro s pending _; simp [runQueueGate]
  | cons p rest ih =>
      intro s pending h
      show runQueueGate sys cap
          (stepQueueGate sys cap ⟨s, pending⟩ (.enqueue p))
          (rest.map QueueGateEvent.enqueue)
        = ⟨s, pending ++ (p :: rest)⟩
      have hroom : pending.length < cap := by
        simp only [List.length_cons] at h; omega
      rw [stepQueueGate_enqueue_of_room sys cap s pending p hroom]
      have hrest : (pending ++ [p]).length + rest.length ≤ cap := by
        have hlen : (pending ++ [p]).length = pending.length + 1 := by
          simp
        simp only [List.length_cons] at h
        omega
      rw [ih s (pending ++ [p]) hrest]
      congr 1
      simp [List.append_assoc]

/-- The plain Phase 29 gate is the special case of enqueueing
    a batch that fits and then draining it: exactly the gated
    run over the batch, in order, ending empty. Queueing
    honest work costs it nothing and changes no outcome. -/
theorem runQueueGate_enqueue_drain_eq_runGated {α P : Type}
    (sys : GateSystem α P) (cap : Nat) (ps : List P) (s : α)
    (h : ps.length ≤ cap) :
    runQueueGate sys cap ⟨s, []⟩
        (ps.map QueueGateEvent.enqueue
          ++ List.replicate ps.length QueueGateEvent.process)
      = ⟨runGated sys s ps, []⟩ := by
  rw [runQueueGate_append,
    runQueueGate_enqueue_all sys cap ps s [] (by simpa using h)]
  simpa using runQueueGate_drain_eq_runGated sys cap ps s

/-! Concrete instance on the Phase 29 inventory domain, stock
    10, capacity 2: two sales queue up, a third enqueue at
    capacity is refused (the restock never enters), the head
    sale of 4 lands, the oversell head is dropped without
    blocking, processing the empty queue is inert, and a
    final queued sale of 6 lands. Ends at stock 0 with an
    empty queue, checked by `decide`. -/

example :
    runQueueGate inventorySystem 2 ⟨⟨10, 0⟩, []⟩
      [.enqueue (InvOp.sell 4),       -- pending [sell 4]
       .enqueue (InvOp.sell 999),     -- pending [sell 4, sell 999]
       .enqueue (InvOp.restock 100),  -- full: refused, dropped
       .process,                      -- sell 4 lands, stock 6
       .process,                      -- oversell dropped, stock 6
       .process,                      -- empty: inert
       .enqueue (InvOp.sell 6),       -- pending [sell 6]
       .process]                      -- lands, stock 0
      = ⟨⟨0, 0⟩, []⟩ := by decide

/-- FIFO, no overtaking: with capacity 2, `sell 10` queued
    before `restock 5` is processed first (stock 10 -> 0,
    restock still pending). Had the restock overtaken, the
    pending head after one process would be the sale. -/
example :
    runQueueGate inventorySystem 2 ⟨⟨10, 0⟩, []⟩
      [.enqueue (InvOp.sell 10),
       .enqueue (InvOp.restock 5),
       .process]
      = ⟨⟨0, 0⟩, [InvOp.restock 5]⟩ := by decide
