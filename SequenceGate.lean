import NonceGate

/-! Phase 47: sequence gate — proposals land only in order.

Phase 46 stops a nonce landing twice and Phase 45 stops stale
work, but neither stops *reordering*: proposal 7 can land
before proposal 6, so a dependent change can be applied to a
state its author never saw. This phase puts a sequence number
inside the gate:

* each proposal carries a `seq`; the gate remembers the next
  expected sequence number, and a proposal whose `seq` is not
  exactly that number is a total no-op
  (`stepSeq_out_of_order`) — too early (a gap ahead of it),
  too late (already consumed, so a replay), it makes no
  difference, and crucially it does not move the expected
  counter, so the genuinely-next proposal can still land
  afterwards;
* an in-sequence proposal is consumed whether it lands
  (`stepSeq_accepts`) or is refused as unsafe
  (`stepSeq_rejects_unsafe` still advances the counter), so
  one bad proposal cannot deadlock the stream behind it —
  the next sequence number is always the way forward;
* ordering never overrides the invariant: in-sequence but
  unsafe work is refused, and in-sequence safe work lands
  verbatim;
* a stream in which no proposal carries the expected number
  changes nothing and consumes nothing
  (`runSeq_all_out_of_order`) — a shuffled or foreign stream
  is inert until its missing head arrives;
* the expected counter never rewinds and advances by at most
  one per proposal (`runSeq_expected_bounds`);
* when the sequence numbers are exactly consecutive from the
  expected start, the sequence gate is exactly the Phase 29
  gate on state, with the counter advanced by the stream
  length (`runSeq_eq_runGated_of_consecutive`), so honest
  in-order work costs nothing;
* any sequenced stream preserves the invariant
  (`runSeq_preserves`) and streams compose over concatenation
  (`runSeq_append`, checkpoint shape — the checkpoint carries
  the expected counter, so resuming cannot rewind it and let
  an old proposal land again).

Honest scope: sequence numbers are caller-supplied and there
is no buffering — an early proposal is refused, not held, so
the sender must resubmit it once its turn comes; a missing
sequence number blocks everything behind it until it arrives
(or is consumed by an unsafe in-sequence proposal). This
proves the ordering rule over those numbers, not that senders
assign them honestly, and no liveness (the missing proposal
ever arriving) is claimed.
-/

/-- A proposal carrying its position in the stream. -/
structure SeqProposal (P : Type) where
  seq : Nat
  proposal : P
deriving Repr, DecidableEq

/-- The sequence gate, one step: only the exact next sequence
    number is considered, and it is consumed either way; the
    proposal itself lands iff the resulting state satisfies
    the invariant. Any other sequence number is a total
    no-op that does not move the counter. -/
def stepSeq {α P : Type} (sys : GateSystem α P)
    (expected : Nat) (s : α) (q : SeqProposal P) : Nat × α :=
  if q.seq = expected then
    if sys.invariant (sys.step s q.proposal) then
      (expected + 1, sys.step s q.proposal)
    else
      (expected + 1, s)
  else
    (expected, s)

/-- Out-of-order work is a total no-op and does not move the
    counter, however safe it would have been: too early, too
    late, or a replay of a consumed number, it cannot land,
    and the genuinely-next proposal is still next. -/
theorem stepSeq_out_of_order {α P : Type} (sys : GateSystem α P)
    (expected : Nat) (s : α) (q : SeqProposal P)
    (hseq : q.seq ≠ expected) :
    stepSeq sys expected s q = (expected, s) := by
  simp [stepSeq, hseq]

/-- A consumed sequence number can never land again: once the
    counter has moved past `q.seq`, resubmitting it is
    out-of-order by construction. -/
theorem stepSeq_consumed_replay {α P : Type}
    (sys : GateSystem α P) (s : α) (q : SeqProposal P) :
    stepSeq sys (q.seq + 1) s q = (q.seq + 1, s) :=
  stepSeq_out_of_order sys (q.seq + 1) s q (by omega)

/-- In-sequence, safe work is accepted exactly as proposed,
    and the counter advances past it. -/
theorem stepSeq_accepts {α P : Type} (sys : GateSystem α P)
    (expected : Nat) (s : α) (q : SeqProposal P)
    (hseq : q.seq = expected)
    (hsafe : sys.invariant (sys.step s q.proposal) = true) :
    stepSeq sys expected s q
      = (expected + 1, sys.step s q.proposal) := by
  simp [stepSeq, hseq, hsafe]

/-- In-sequence but unsafe work is refused — being next in
    line cannot approve an invariant violation — but its
    sequence number is still consumed, so one bad proposal
    cannot deadlock everything queued behind it. -/
theorem stepSeq_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (expected : Nat) (s : α)
    (q : SeqProposal P)
    (hseq : q.seq = expected)
    (hunsafe : sys.invariant (sys.step s q.proposal) = false) :
    stepSeq sys expected s q = (expected + 1, s) := by
  simp [stepSeq, hseq, hunsafe]

/-- One sequenced step moves the counter by at most one and
    never rewinds it. -/
theorem stepSeq_expected {α P : Type} (sys : GateSystem α P)
    (expected : Nat) (s : α) (q : SeqProposal P) :
    (stepSeq sys expected s q).1 = expected
      ∨ (stepSeq sys expected s q).1 = expected + 1 := by
  by_cases hseq : q.seq = expected
  · by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
    · rw [stepSeq_accepts sys expected s q hseq hsafe]
      exact Or.inr rfl
    · rw [stepSeq_rejects_unsafe sys expected s q hseq
        (by simpa [Bool.not_eq_true] using hsafe)]
      exact Or.inr rfl
  · rw [stepSeq_out_of_order sys expected s q hseq]
    exact Or.inl rfl

/-- One sequenced step never breaks the invariant. -/
theorem stepSeq_preserves {α P : Type} (sys : GateSystem α P)
    (expected : Nat) (s : α) (q : SeqProposal P)
    (h : sys.invariant s = true) :
    sys.invariant (stepSeq sys expected s q).2 = true := by
  by_cases hseq : q.seq = expected
  · by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
    · rw [stepSeq_accepts sys expected s q hseq hsafe]
      exact hsafe
    · rw [stepSeq_rejects_unsafe sys expected s q hseq
        (by simpa [Bool.not_eq_true] using hsafe)]
      exact h
  · rw [stepSeq_out_of_order sys expected s q hseq]; exact h

/-- Run a whole sequenced proposal list through the gate. -/
def runSeq {α P : Type} (sys : GateSystem α P) :
    Nat -> α -> List (SeqProposal P) -> Nat × α
  | expected, s, [] => (expected, s)
  | expected, s, q :: rest =>
      let r := stepSeq sys expected s q
      runSeq sys r.1 r.2 rest

/-- Headline: ANY sequenced stream, however shuffled or
    adversarial, preserves the invariant. -/
theorem runSeq_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (SeqProposal P)) (expected : Nat) (s : α),
    sys.invariant s = true ->
    sys.invariant (runSeq sys expected s qs).2 = true := by
  intro qs
  induction qs with
  | nil => intro expected s h; exact h
  | cons q rest ih =>
      intro expected s h
      show sys.invariant
        (runSeq sys (stepSeq sys expected s q).1
          (stepSeq sys expected s q).2 rest).2 = true
      exact ih _ _ (stepSeq_preserves sys expected s q h)

/-- A stream in which no proposal carries the expected number
    changes nothing and consumes nothing, at any length: the
    counter never moves, so every proposal stays out-of-order
    until the missing head of the stream arrives. -/
theorem runSeq_all_out_of_order {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (SeqProposal P)) (expected : Nat) (s : α),
    (∀ q ∈ qs, q.seq ≠ expected) ->
    runSeq sys expected s qs = (expected, s) := by
  intro qs
  induction qs with
  | nil => intro expected s _; rfl
  | cons q rest ih =>
      intro expected s hall
      have hq : q.seq ≠ expected := hall q (by simp)
      have hrest : ∀ q' ∈ rest, q'.seq ≠ expected :=
        fun q' hq' => hall q' (by simp [hq'])
      show runSeq sys (stepSeq sys expected s q).1
            (stepSeq sys expected s q).2 rest = (expected, s)
      rw [stepSeq_out_of_order sys expected s q hq]
      exact ih expected s hrest

/-- The counter never rewinds and advances by at most one per
    proposal: after any stream it lies between the start and
    start + length. -/
theorem runSeq_expected_bounds {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (SeqProposal P)) (expected : Nat) (s : α),
    expected ≤ (runSeq sys expected s qs).1
      ∧ (runSeq sys expected s qs).1
        ≤ expected + qs.length := by
  intro qs
  induction qs with
  | nil => intro expected s; exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  | cons q rest ih =>
      intro expected s
      show expected ≤ (runSeq sys (stepSeq sys expected s q).1
              (stepSeq sys expected s q).2 rest).1
            ∧ (runSeq sys (stepSeq sys expected s q).1
              (stepSeq sys expected s q).2 rest).1
              ≤ expected + (q :: rest).length
      have hstep := stepSeq_expected sys expected s q
      have hrest := ih (stepSeq sys expected s q).1
        (stepSeq sys expected s q).2
      simp only [List.length_cons]
      rcases hstep with h | h <;> omega

/-- When the sequence numbers are exactly consecutive from the
    expected start, the sequence gate is exactly the Phase 29
    gate on state, with the counter advanced by the stream
    length: honest in-order work costs nothing. -/
theorem runSeq_eq_runGated_of_consecutive {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (SeqProposal P)) (expected : Nat) (s : α),
    qs.map SeqProposal.seq = List.range' expected qs.length ->
    runSeq sys expected s qs
      = (expected + qs.length,
         runGated sys s (qs.map SeqProposal.proposal)) := by
  intro qs
  induction qs with
  | nil => intro expected s _; rfl
  | cons q rest ih =>
      intro expected s hconsec
      simp only [List.map_cons, List.length_cons,
        List.range'_succ] at hconsec
      have hq : q.seq = expected := by
        have := congrArg List.head? hconsec
        simpa using this
      have hrest : rest.map SeqProposal.seq
          = List.range' (expected + 1) rest.length := by
        have := congrArg List.tail hconsec
        simpa using this
      have hstep : stepSeq sys expected s q
          = (expected + 1, stepGated sys s q.proposal) := by
        by_cases hsafe :
            sys.invariant (sys.step s q.proposal) = true
        · rw [stepSeq_accepts sys expected s q hq hsafe,
            stepGated_accepts_safe sys s q.proposal hsafe]
        · have hfalse :
              sys.invariant (sys.step s q.proposal) = false := by
            simpa [Bool.not_eq_true] using hsafe
          rw [stepSeq_rejects_unsafe sys expected s q hq hfalse,
            stepGated_rejects_unsafe sys s q.proposal hfalse]
      show runSeq sys (stepSeq sys expected s q).1
            (stepSeq sys expected s q).2 rest
          = (expected + (q :: rest).length,
             runGated sys s ((q :: rest).map SeqProposal.proposal))
      rw [hstep]
      show runSeq sys (expected + 1)
            (stepGated sys s q.proposal) rest
          = (expected + (q :: rest).length,
             runGated sys (stepGated sys s q.proposal)
               (rest.map SeqProposal.proposal))
      rw [ih (expected + 1) (stepGated sys s q.proposal) hrest]
      simp only [List.length_cons]
      congr 1
      omega

/-- Streams compose over concatenation (checkpoint shape).
    The checkpoint carries the expected counter, so resuming
    a stream cannot rewind it and let a consumed sequence
    number land a second time. -/
theorem runSeq_append {α P : Type} (sys : GateSystem α P) :
    ∀ (qs₁ qs₂ : List (SeqProposal P)) (expected : Nat)
      (s : α),
    runSeq sys expected s (qs₁ ++ qs₂)
      = runSeq sys (runSeq sys expected s qs₁).1
          (runSeq sys expected s qs₁).2 qs₂ := by
  intro qs₁
  induction qs₁ with
  | nil => intro qs₂ expected s; rfl
  | cons q rest ih =>
      intro qs₂ expected s
      show runSeq sys (stepSeq sys expected s q).1
            (stepSeq sys expected s q).2 (rest ++ qs₂)
          = runSeq sys
              (runSeq sys (stepSeq sys expected s q).1
                (stepSeq sys expected s q).2 rest).1
              (runSeq sys (stepSeq sys expected s q).1
                (stepSeq sys expected s q).2 rest).2 qs₂
      exact ih qs₂ (stepSeq sys expected s q).1
        (stepSeq sys expected s q).2

/-! Concrete instance on the Phase 29 inventory domain, stock 10,
    expecting sequence 0: `sell 5` arriving early as sequence 1
    is refused and does not move the counter, so the same sale
    as sequence 0 then lands; a replay of sequence 0 is
    refused; an in-sequence oversell is refused by the
    invariant but consumes sequence 1, so sequence 2's restock
    lands instead of deadlocking; sequence 4 arrives over a
    gap (3 missing) and is refused — ending at expected 3,
    stock 7. Checked by `decide`. -/

example :
    runSeq inventorySystem 0 ⟨10, 0⟩
      [⟨1, InvOp.sell 5⟩,       -- early (0 missing): refused
       ⟨0, InvOp.sell 5⟩,       -- in sequence + safe: lands (5)
       ⟨0, InvOp.restock 100⟩,  -- replay of consumed 0: refused
       ⟨1, InvOp.sell 999⟩,     -- in sequence, unsafe: refused,
                                -- but consumes 1
       ⟨2, InvOp.restock 2⟩,    -- next in line: lands (7)
       ⟨4, InvOp.sell 1⟩]       -- gap (3 missing): refused
      = (3, ⟨7, 0⟩) := by decide

example :
    runSeq inventorySystem 5 ⟨10, 0⟩
      [⟨7, InvOp.sell 5⟩, ⟨6, InvOp.restock 100⟩,
       ⟨9, InvOp.sell 1⟩]
      = (5, ⟨10, 0⟩) := by decide
