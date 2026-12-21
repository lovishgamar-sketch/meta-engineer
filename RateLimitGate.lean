import CapabilityGate

/-! Phase 50: rate-limit gate — a token bucket inside the gate.

Phase 40 put a hard, non-refilling budget inside the gate: total
spend over a run is capped, but a proposer may still spend the
whole budget in one burst. Phase 31 gives ensemble proposers fair
slots, but says nothing about how *expensive* each slot's work is.
This phase adds the missing pacing rule: a token bucket.

* the gate holds `tokens`, capped at `capacity`; before each
  proposal the bucket refills by `refill`, never above capacity
  (`stepRate_tokens_le_capacity`), so idle time cannot bank an
  unbounded burst;
* a proposal lands iff its cost fits the refilled bucket AND the
  resulting state satisfies the invariant (`stepRate_accepts`);
  acceptance deducts exactly its cost;
* work that outruns the bucket is refused whole
  (`stepRate_rejects_over_rate`) however safe it would have been,
  and unsafe work is refused however many tokens are available
  (`stepRate_rejects_unsafe`) — pacing cannot buy safety, and
  safety cannot buy pacing. Neither rejection is charged beyond
  the refill that already happened;
* with `refill = 0` and a bucket within capacity this is exactly
  the Phase 40 budget gate, components swapped
  (`stepRate_zero_refill_eq_budgeted`), so the bucket is a strict
  generalisation, not a rival rule;
* any stream preserves the invariant and the capacity bound
  (`runRate_preserves`, `runRate_tokens_le`), an all-over-rate
  stream with no refill changes nothing at any length
  (`runRate_all_over_rate_no_refill`), and streams compose over
  concatenation (`runRate_append` — the checkpoint carries the
  token count, so resuming cannot mint a fresh burst).

Honest scope: `cost`, `capacity` and `refill` are caller-supplied
numbers and the refill is per proposal step, a logical tick — this
proves the bucket arithmetic over those numbers, not that costs
are measured honestly, that ticks track wall-clock time, or that
the chosen rate is wise. A rejected proposal is refused, not
queued, so no eventual-service (liveness) claim is made.
-/

/-- The rate-limit gate, one step: refill the bucket (capped at
    `capacity`), then accept iff the proposal's cost fits the
    refilled bucket and the resulting state is invariant-safe.
    Acceptance deducts the cost; every rejection keeps the
    refilled bucket and the untouched state. -/
def stepRate {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (capacity refill tokens : Nat) (s : α)
    (p : P) : Nat × α :=
  if cost p <= min capacity (tokens + refill) then
    if sys.invariant (sys.step s p) then
      (min capacity (tokens + refill) - cost p, sys.step s p)
    else
      (min capacity (tokens + refill), s)
  else
    (min capacity (tokens + refill), s)

/-- Affordable, safe work is accepted verbatim and charged
    exactly its cost from the refilled bucket. -/
theorem stepRate_accepts {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (capacity refill tokens : Nat) (s : α)
    (p : P)
    (haff : cost p <= min capacity (tokens + refill))
    (hsafe : sys.invariant (sys.step s p) = true) :
    stepRate sys cost capacity refill tokens s p
      = (min capacity (tokens + refill) - cost p, sys.step s p) := by
  simp [stepRate, haff, hsafe]

/-- Unsafe work is refused however full the bucket is: tokens
    authorise pacing, not invariant violations. The state is
    untouched and no cost is deducted. -/
theorem stepRate_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat)
    (capacity refill tokens : Nat) (s : α) (p : P)
    (hunsafe : sys.invariant (sys.step s p) = false) :
    stepRate sys cost capacity refill tokens s p
      = (min capacity (tokens + refill), s) := by
  by_cases haff : cost p <= min capacity (tokens + refill) <;>
    simp [stepRate, haff, hunsafe]

/-- Work that outruns the refilled bucket is refused whole,
    however safe it would have been: no partial application and
    no borrowing against future refills. -/
theorem stepRate_rejects_over_rate {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat)
    (capacity refill tokens : Nat) (s : α) (p : P)
    (hover : min capacity (tokens + refill) < cost p) :
    stepRate sys cost capacity refill tokens s p
      = (min capacity (tokens + refill), s) := by
  simp [stepRate, Nat.not_le.mpr hover]

/-- The bucket never exceeds capacity after a step, whatever it
    held before: refill is capped, so idle time cannot bank an
    unbounded burst. -/
theorem stepRate_tokens_le_capacity {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat)
    (capacity refill tokens : Nat) (s : α) (p : P) :
    (stepRate sys cost capacity refill tokens s p).1 <= capacity := by
  by_cases haff : cost p <= min capacity (tokens + refill)
  · by_cases hsafe : sys.invariant (sys.step s p) = true
    · rw [stepRate_accepts sys cost capacity refill tokens s p
        haff hsafe]
      exact Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_left _ _)
    · rw [stepRate_rejects_unsafe sys cost capacity refill tokens
        s p (by simpa [Bool.not_eq_true] using hsafe)]
      exact Nat.min_le_left _ _
  · rw [stepRate_rejects_over_rate sys cost capacity refill tokens
      s p (Nat.lt_of_not_le haff)]
    exact Nat.min_le_left _ _

/-- One rate-limited step never breaks the invariant. -/
theorem stepRate_preserves {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (capacity refill tokens : Nat) (s : α)
    (p : P) (h : sys.invariant s = true) :
    sys.invariant
      (stepRate sys cost capacity refill tokens s p).2 = true := by
  by_cases haff : cost p <= min capacity (tokens + refill)
  · by_cases hsafe : sys.invariant (sys.step s p) = true
    · rw [stepRate_accepts sys cost capacity refill tokens s p
        haff hsafe]
      exact hsafe
    · rw [stepRate_rejects_unsafe sys cost capacity refill tokens
        s p (by simpa [Bool.not_eq_true] using hsafe)]
      exact h
  · rw [stepRate_rejects_over_rate sys cost capacity refill tokens
      s p (Nat.lt_of_not_le haff)]
    exact h

/-- With no refill and a bucket within capacity, the token
    bucket is exactly the Phase 40 budget gate (components
    swapped): pacing with the tap turned off is a hard budget. -/
theorem stepRate_zero_refill_eq_budgeted {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat)
    (capacity tokens : Nat) (s : α) (p : P)
    (hcap : tokens <= capacity) :
    stepRate sys cost capacity 0 tokens s p
      = ((stepBudgeted sys cost s tokens p).2,
         (stepBudgeted sys cost s tokens p).1) := by
  have hmin : min capacity (tokens + 0) = tokens := by
    simp [Nat.min_eq_right hcap]
  by_cases haff : cost p <= tokens
  · by_cases hsafe : sys.invariant (sys.step s p) = true
    · rw [stepRate_accepts sys cost capacity 0 tokens s p
          (by rw [hmin]; exact haff) hsafe, hmin,
        stepBudgeted_accepts sys cost s tokens p hsafe haff]
    · have hfalse : sys.invariant (sys.step s p) = false := by
        simpa [Bool.not_eq_true] using hsafe
      rw [stepRate_rejects_unsafe sys cost capacity 0 tokens s p
          hfalse, hmin,
        stepBudgeted_rejects_unsafe sys cost s tokens p hfalse]
  · rw [stepRate_rejects_over_rate sys cost capacity 0 tokens s p
        (by rw [hmin]; exact Nat.lt_of_not_le haff), hmin,
      stepBudgeted_rejects_unaffordable sys cost s tokens p
        (Nat.lt_of_not_le haff)]

/-- Run a whole proposal list through the rate-limit gate,
    threading the bucket. -/
def runRate {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (capacity refill : Nat) :
    Nat -> α -> List P -> Nat × α
  | tokens, s, [] => (tokens, s)
  | tokens, s, p :: rest =>
      runRate sys cost capacity refill
        (stepRate sys cost capacity refill tokens s p).1
        (stepRate sys cost capacity refill tokens s p).2 rest

/-- Headline: ANY proposal stream — however bursty or
    adversarial — preserves the invariant under the bucket. -/
theorem runRate_preserves {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (capacity refill : Nat) :
    ∀ (ps : List P) (tokens : Nat) (s : α),
    sys.invariant s = true ->
    sys.invariant (runRate sys cost capacity refill tokens s ps).2
      = true := by
  intro ps
  induction ps with
  | nil => intro tokens s h; exact h
  | cons p rest ih =>
      intro tokens s h
      show sys.invariant
        (runRate sys cost capacity refill
          (stepRate sys cost capacity refill tokens s p).1
          (stepRate sys cost capacity refill tokens s p).2 rest).2
        = true
      exact ih _ _ (stepRate_preserves sys cost capacity refill
        tokens s p h)

/-- The bucket stays within capacity over any stream, so the
    burst bound holds at every checkpoint, not just at the end. -/
theorem runRate_tokens_le {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (capacity refill : Nat) :
    ∀ (ps : List P) (tokens : Nat) (s : α),
    tokens <= capacity ->
    (runRate sys cost capacity refill tokens s ps).1 <= capacity := by
  intro ps
  induction ps with
  | nil => intro tokens s h; exact h
  | cons p rest ih =>
      intro tokens s _h
      show (runRate sys cost capacity refill
          (stepRate sys cost capacity refill tokens s p).1
          (stepRate sys cost capacity refill tokens s p).2 rest).1
        <= capacity
      exact ih _ _
        (stepRate_tokens_le_capacity sys cost capacity refill
          tokens s p)

/-- With no refill, a stream whose every proposal outruns the
    bucket changes nothing and spends nothing, at any length:
    over-rate work cannot wear the gate down. -/
theorem runRate_all_over_rate_no_refill {α P : Type}
    (sys : GateSystem α P) (cost : P -> Nat) (capacity : Nat) :
    ∀ (ps : List P) (tokens : Nat) (s : α),
    tokens <= capacity ->
    (∀ p ∈ ps, tokens < cost p) ->
    runRate sys cost capacity 0 tokens s ps = (tokens, s) := by
  intro ps
  induction ps with
  | nil => intro tokens s _ _; rfl
  | cons p rest ih =>
      intro tokens s hcap hall
      have hp : tokens < cost p := hall p (by simp)
      have hrest : ∀ q ∈ rest, tokens < cost q :=
        fun q hq => hall q (by simp [hq])
      have hmin : min capacity (tokens + 0) = tokens := by
        simp [Nat.min_eq_right hcap]
      show runRate sys cost capacity 0
            (stepRate sys cost capacity 0 tokens s p).1
            (stepRate sys cost capacity 0 tokens s p).2 rest
          = (tokens, s)
      rw [stepRate_rejects_over_rate sys cost capacity 0 tokens s p
        (by rw [hmin]; exact hp), hmin]
      exact ih tokens s hcap hrest

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint carries the token count, so resuming a stream
    cannot mint a fresh burst. -/
theorem runRate_append {α P : Type} (sys : GateSystem α P)
    (cost : P -> Nat) (capacity refill : Nat) :
    ∀ (ps₁ ps₂ : List P) (tokens : Nat) (s : α),
    runRate sys cost capacity refill tokens s (ps₁ ++ ps₂)
      = runRate sys cost capacity refill
          (runRate sys cost capacity refill tokens s ps₁).1
          (runRate sys cost capacity refill tokens s ps₁).2 ps₂ := by
  intro ps₁
  induction ps₁ with
  | nil => intro ps₂ tokens s; rfl
  | cons p rest ih =>
      intro ps₂ tokens s
      show runRate sys cost capacity refill
            (stepRate sys cost capacity refill tokens s p).1
            (stepRate sys cost capacity refill tokens s p).2
            (rest ++ ps₂)
          = runRate sys cost capacity refill
              (runRate sys cost capacity refill
                (stepRate sys cost capacity refill tokens s p).1
                (stepRate sys cost capacity refill tokens s p).2
                rest).1
              (runRate sys cost capacity refill
                (stepRate sys cost capacity refill tokens s p).1
                (stepRate sys cost capacity refill tokens s p).2
                rest).2 ps₂
      exact ih ps₂ (stepRate sys cost capacity refill tokens s p).1
        (stepRate sys cost capacity refill tokens s p).2

/-! Concrete instance on the Phase 29 inventory domain, stock 10,
    capacity 5, refill 1 per step, bucket starting full, selling
    costs 3 and restocking costs 2: two sales land (stock 4,
    bucket drained), a third sale outruns the bucket and is
    refused however safe, a restock fits the refilled bucket and
    lands (stock 6), an oversell first outruns the bucket, then
    — once enough tokens have refilled — is refused by the
    invariant instead. Ends with 3 tokens, stock 6, checked by
    `decide`. A huge refill still cannot bank past capacity. -/

/-- Example pricing: selling is expensive, restocking cheaper. -/
def invRateCost : InvOp -> Nat
  | .sell _ => 3
  | .restock _ => 2
  | _ => 1

example :
    runRate inventorySystem invRateCost 5 1 5 ⟨10, 0⟩
      [InvOp.sell 5,        -- avail 5, lands, bucket 2, stock 5
       InvOp.sell 1,        -- avail 3, lands, bucket 0, stock 4
       InvOp.sell 1,        -- avail 1 < 3: over rate, refused
       InvOp.restock 2,     -- avail 2, lands, bucket 0, stock 6
       InvOp.sell 999,      -- avail 1 < 3: over rate, refused
       InvOp.sell 999,      -- avail 2 < 3: over rate, refused
       InvOp.sell 999]      -- avail 3, unsafe: refused, bucket 3
      = (3, ⟨6, 0⟩) := by decide

example :
    stepRate inventorySystem invRateCost 5 100 5 ⟨10, 0⟩
        (InvOp.sell 1)
      = (2, ⟨9, 0⟩) := by decide
