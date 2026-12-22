import BenchVerdictGate

/-! Phase 125: Baseline dominance gate — the
comparison itself, formalised.

Phase 124 fixed one pass line for one run. But the
measurable claim is comparative: lower cost per
accepted change than a frontier agent held out, on
the same tasks and the same budget. A single-run
verdict does not stop a comparison from being
rigged — give our system a bigger budget, start the
baseline from a worse sealed state, or quote our
accepted count against their spend and never the
reverse.

This phase defines the only comparison the project
may quote. `dominates a b` holds iff both runs had
the same budget and the same sealed start, `a`
accepted at least as much, spent no more, attempted
no more, had no more violations, and ended with a
sealed measure no lower. Proved: dominance is a
preorder (`dominates_refl`, `dominates_trans`), a
budget or sealed-start mismatch can never dominate
(`dominates_same_budget`,
`dominates_same_sealed_start` — unequal-budget
comparisons are unquotable, not merely discouraged),
dominating a passing baseline passes the same floor
(`dominates_verdict_transfer`), and dominance bounds
cost per accepted change head-to-head in exact
cross-multiplied form
(`dominates_cost_per_accepted`:
`a.spent * b.accepted ≤ b.spent * a.accepted`).
`strictlyBeats` adds a strict edge in accepted or
spent; it is irreflexive and acyclic
(`strictlyBeats_irrefl`, `strictlyBeats_no_cycle`),
so "A beats B beats A" is unprovable, and a strict
win over a passer still passes
(`strictlyBeats_verdict_transfer`).

Honest scope: dominance is a partial order, not a
ranking — a cheaper run that accepts less and a
pricier run that accepts more are incomparable
(`dominance_incomparable_concrete`), and this phase
refuses to manufacture a winner between them; any
total ranking needs a stated exchange rate between
accepted work and spend, which is a benchmark-design
choice, not a theorem. It also does not run the
baseline: same tasks, same budget in practice,
sealing, and the independent oracle remain TCB, and
the v1 proposer is still synthetic, not a frontier
LLM. No superiority claim is made — this is the
form a superiority claim would have to take.
-/

/-- Head-to-head dominance: same budget, same sealed
    start, no column worse. The only comparison
    shape the measurable claim may be quoted in. -/
def dominates (a b : BenchScore) : Prop :=
  a.budget = b.budget
  ∧ a.sealedStart = b.sealedStart
  ∧ b.accepted ≤ a.accepted
  ∧ a.spent ≤ b.spent
  ∧ a.attempts ≤ b.attempts
  ∧ a.violations ≤ b.violations
  ∧ b.sealedFinal ≤ a.sealedFinal

/-- A strict win: dominance plus a strict edge in
    accepted work or in spend. -/
def strictlyBeats (a b : BenchScore) : Prop :=
  dominates a b ∧ (b.accepted < a.accepted ∨ a.spent < b.spent)

theorem dominates_refl (a : BenchScore) : dominates a a :=
  ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem dominates_trans {a b c : BenchScore}
    (hab : dominates a b) (hbc : dominates b c) :
    dominates a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1,
    Nat.le_trans hbc.2.2.1 hab.2.2.1,
    Nat.le_trans hab.2.2.2.1 hbc.2.2.2.1,
    Nat.le_trans hab.2.2.2.2.1 hbc.2.2.2.2.1,
    Nat.le_trans hab.2.2.2.2.2.1 hbc.2.2.2.2.2.1,
    Nat.le_trans hbc.2.2.2.2.2.2 hab.2.2.2.2.2.2⟩

/-- Unequal budgets can never dominate: a comparison
    bought with a bigger budget is unquotable. -/
theorem dominates_same_budget {a b : BenchScore}
    (h : dominates a b) : a.budget = b.budget := h.1

/-- Unequal sealed starts can never dominate: no
    head start hidden in the initial state. -/
theorem dominates_same_sealed_start {a b : BenchScore}
    (h : dominates a b) :
    a.sealedStart = b.sealedStart := h.2.1

/-- Dominating a passing baseline passes the same
    floor: every verdict clause transfers. -/
theorem dominates_verdict_transfer {k : Nat}
    {a b : BenchScore} (h : dominates a b)
    (hv : benchVerdict k b) : benchVerdict k a := by
  refine ⟨Nat.le_trans hv.1 h.2.2.1, ?_,
    Nat.le_trans h.2.2.2.1 (by rw [h.1]; exact hv.2.2.1),
    Nat.le_trans h.2.2.2.2.1 (by rw [h.1]; exact hv.2.2.2.1),
    ?_⟩
  · have h1 := h.2.2.2.2.2.1
    have h2 := hv.2.1
    omega
  · have h1 := hv.2.2.2.2
    have h2 := h.2.2.2.2.2.2
    have h3 := h.2.1
    omega

/-- Cost per accepted change, head-to-head, exact:
    dominance implies
    `a.spent * b.accepted ≤ b.spent * a.accepted`,
    no division, no rounding. -/
theorem dominates_cost_per_accepted {a b : BenchScore}
    (h : dominates a b) :
    a.spent * b.accepted ≤ b.spent * a.accepted := by
  have h1 : a.spent * b.accepted ≤ b.spent * b.accepted :=
    Nat.mul_le_mul_right b.accepted h.2.2.2.1
  have h2 : b.spent * b.accepted ≤ b.spent * a.accepted :=
    Nat.mul_le_mul_left b.spent h.2.2.1
  exact Nat.le_trans h1 h2

theorem strictlyBeats_irrefl (a : BenchScore) :
    ¬ strictlyBeats a a := by
  intro h
  rcases h.2 with h1 | h1 <;> omega

/-- No cycles: if A strictly beats B, B does not
    even weakly dominate A. "A beats B beats A"
    cannot be quoted from these scores. -/
theorem strictlyBeats_no_cycle {a b : BenchScore}
    (h : strictlyBeats a b) : ¬ dominates b a := by
  intro hba
  rcases h.2 with h1 | h1
  · have := hba.2.2.1
    omega
  · have := hba.2.2.2.1
    omega

/-- A strict win over a passer still passes. -/
theorem strictlyBeats_verdict_transfer {k : Nat}
    {a b : BenchScore} (h : strictlyBeats a b)
    (hv : benchVerdict k b) : benchVerdict k a :=
  dominates_verdict_transfer h.1 hv

/-- Strict wins compose with weak dominance. -/
theorem strictlyBeats_trans_dominates {a b c : BenchScore}
    (hab : strictlyBeats a b) (hbc : dominates b c) :
    strictlyBeats a c := by
  refine ⟨dominates_trans hab.1 hbc, ?_⟩
  rcases hab.2 with h1 | h1
  · left
    have := hbc.2.2.1
    omega
  · right
    have := hbc.2.2.2.1
    omega

/-- Concrete: dominance is partial. Cheaper-but-less
    and pricier-but-more are incomparable in both
    directions — no winner is manufactured. And on
    the real Phase 123 gate, same measures, same
    budget, same start: one real restock strictly
    beats one refused sealed probe, while the probe
    does not dominate back. -/
theorem dominance_concrete :
    ¬ dominates ⟨1, 1, 0, 1, 5, 10, 11⟩ ⟨2, 2, 0, 4, 5, 10, 12⟩
    ∧ ¬ dominates ⟨2, 2, 0, 4, 5, 10, 12⟩ ⟨1, 1, 0, 1, 5, 10, 11⟩
    ∧ strictlyBeats
        (dualAttemptScore inventorySystem
          (fun i => i.stock.toNat)
          (fun i => (i.stock - i.reserved).toNat)
          (fun _ => 2) ⟨10, 0⟩ 5 [.restock 5])
        (dualAttemptScore inventorySystem
          (fun i => i.stock.toNat)
          (fun i => (i.stock - i.reserved).toNat)
          (fun _ => 2) ⟨10, 0⟩ 5 [.reserve 5])
    ∧ ¬ dominates
        (dualAttemptScore inventorySystem
          (fun i => i.stock.toNat)
          (fun i => (i.stock - i.reserved).toNat)
          (fun _ => 2) ⟨10, 0⟩ 5 [.reserve 5])
        (dualAttemptScore inventorySystem
          (fun i => i.stock.toNat)
          (fun i => (i.stock - i.reserved).toNat)
          (fun _ => 2) ⟨10, 0⟩ 5 [.restock 5]) := by
  refine ⟨by unfold dominates; decide, by unfold dominates; decide, ?_, ?_⟩
  · constructor
    · refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    · left
      decide
  · intro h
    have := h.2.2.1
    revert this
    decide
