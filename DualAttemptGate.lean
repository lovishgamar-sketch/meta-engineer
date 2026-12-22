import DualMeasureGate

/-! Phase 123: Dual-measure attempt gate — probing
the sealed measure is not free.

Phase 122 added the sealed veto but left every
rejection free, and a free rejection is an oracle:
each refused proposal tells the proposer something
about the sealed measure `μs` it is not supposed to
see, so unlimited free probes can extract `μs` by
binary search and turn it back into a visible proxy
— the exact leak Phase 122 named as its honest-scope
hole. Phase 121 charged attempts, but only against
one visible measure, so its accounting cannot see
sealed regression at all.

This phase composes the two. `stepDualAttemptGated`
considers an attempt only if it is positively priced
and fits the remaining budget (Phase 121's hard
wall); a considered attempt pays win or lose, and is
accepted iff Phase 122's dual test passes
(invariant-safe, `μv` strictly increases, `μs` does
not regress). Headline accounting, for any stream
and any proposer (`runDualAttemptGated_accounting`):

  `μv s + accepted ≤ μv final`
  `μs s ≤ μs final`
  `accepted ≤ attempts`
  `attempts ≤ spent`
  `spent + remaining = budget`

So considered probes of the sealed measure never
exceed the budget itself
(`runDualAttemptGated_attempts_le_budget`): learning
`μs` through rejections costs at least one unit per
bit of feedback, sealed progress still never
regresses (`runDualAttemptGated_sealed_monotone`),
and safe dual-progressing affordable work is still
accepted (`stepDualAttemptGated_accepts`) — not
reject-all, and not free probing either.

Honest scope: charging bounds probing, it does not
seal `μs`. A proposer with a large budget can still
buy many probes, and feedback from accepted steps
also leaks information; sealing, rotation and
independent-oracle design remain benchmark TCB, as
does attempt-price completeness (Phase 121). The v1
proposer is still synthetic, not a frontier LLM, and
no lower-cost or superiority claim is made.
-/

/-- The composed gate: Phase 121 affordability and
    charging, Phase 122 dual acceptance. A considered
    attempt pays whether the dual test passes or
    refuses it; an unconsidered attempt changes
    neither state nor budget. -/
def stepDualAttemptGated {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P) : α × Nat :=
  if attemptAffordable cost remaining p then
    (if dualOk sys μv μs s p then sys.step s p else s,
     remaining - cost p)
  else (s, remaining)

/-- Run a stream through the composed gate. -/
def runDualAttemptGated {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) : α → Nat → List P → α × Nat
  | s, remaining, [] => (s, remaining)
  | s, remaining, p :: rest =>
      let next :=
        stepDualAttemptGated sys μv μs cost remaining s p
      runDualAttemptGated sys μv μs cost next.1 next.2 rest

/-- Accepted count: considered and dual-ok. -/
def countDualAttemptAccepted {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) : α → Nat → List P → Nat
  | _, _, [] => 0
  | s, remaining, p :: rest =>
      let next :=
        stepDualAttemptGated sys μv μs cost remaining s p
      (if attemptAffordable cost remaining p
          && dualOk sys μv μs s p then 1 else 0)
        + countDualAttemptAccepted sys μv μs cost
            next.1 next.2 rest

/-- Charged attempts: every considered proposal,
    accepted, refused, or probing. -/
def countDualAttempts {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) : α → Nat → List P → Nat
  | _, _, [] => 0
  | s, remaining, p :: rest =>
      let next :=
        stepDualAttemptGated sys μv μs cost remaining s p
      (if attemptAffordable cost remaining p then 1 else 0)
        + countDualAttempts sys μv μs cost
            next.1 next.2 rest

/-- Total spend: prices of considered attempts. -/
def spentDualAttempt {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) : α → Nat → List P → Nat
  | _, _, [] => 0
  | s, remaining, p :: rest =>
      let next :=
        stepDualAttemptGated sys μv μs cost remaining s p
      (if attemptAffordable cost remaining p
       then cost p else 0)
        + spentDualAttempt sys μv μs cost
            next.1 next.2 rest

/-- Safety: charging and the sealed veto only narrow
    Phase 119; the invariant survives. -/
theorem stepDualAttemptGated_preserves {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (h : sys.invariant s = true) :
    sys.invariant
        (stepDualAttemptGated sys μv μs cost
          remaining s p).1
      = true := by
  unfold stepDualAttemptGated
  by_cases ha : attemptAffordable cost remaining p = true
  · by_cases hd : dualOk sys μv μs s p = true
    · have hsafe : sys.invariant (sys.step s p) = true := by
        unfold dualOk strictOk at hd
        simp at hd
        exact hd.1.1
      simp [ha, hd, hsafe]
    · simp [Bool.not_eq_true] at hd
      simp [ha, hd, h]
  · simp [Bool.not_eq_true] at ha
    simp [ha, h]

/-- Whole-run safety, any stream, any proposer,
    any budget. -/
theorem runDualAttemptGated_preserves {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) :
    ∀ (ps : List P) (s : α) (remaining : Nat),
    sys.invariant s = true →
    sys.invariant
        (runDualAttemptGated sys μv μs cost
          s remaining ps).1
      = true := by
  intro ps
  induction ps with
  | nil => intro s remaining h; exact h
  | cons p rest ih =>
      intro s remaining h
      exact ih _ _
        (stepDualAttemptGated_preserves sys μv μs cost
          remaining s p h)

/-- Liveness: safe, visibly-progressing,
    sealed-non-regressing, affordable work is
    accepted and charged. Not reject-all. -/
theorem stepDualAttemptGated_accepts {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (hsafe : sys.invariant (sys.step s p) = true)
    (hprog : μv s < μv (sys.step s p))
    (hsealed : μs s ≤ μs (sys.step s p))
    (hpos : 0 < cost p)
    (hfit : cost p ≤ remaining) :
    stepDualAttemptGated sys μv μs cost remaining s p
      = (sys.step s p, remaining - cost p) := by
  unfold stepDualAttemptGated attemptAffordable
    dualOk strictOk
  simp [hsafe, hprog, hsealed, hpos, hfit]

/-- The headline behaviour: a sealed-regressing probe
    is refused and still pays. Probing `μs` through
    rejections is not free. -/
theorem stepDualAttemptGated_rejects_sealed_but_charges
    {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) (remaining : Nat)
    (s : α) (p : P)
    (hregress : μs (sys.step s p) < μs s)
    (hpos : 0 < cost p)
    (hfit : cost p ≤ remaining) :
    stepDualAttemptGated sys μv μs cost remaining s p
      = (s, remaining - cost p) := by
  have hd : dualOk sys μv μs s p = false := by
    unfold dualOk
    have : ¬ μs s ≤ μs (sys.step s p) :=
      Nat.not_le_of_gt hregress
    simp [this]
  unfold stepDualAttemptGated attemptAffordable
  simp [hd, hpos, hfit]

/-- Headline accounting, one induction so the five
    columns cannot drift: visible progress covers
    accepted, sealed progress never regresses,
    attempts cover accepted, spend covers attempts,
    and spend plus remaining is exactly the budget. -/
theorem runDualAttemptGated_accounting {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) :
    ∀ (ps : List P) (s : α) (budget : Nat),
    μv s + countDualAttemptAccepted sys μv μs cost
        s budget ps
      ≤ μv (runDualAttemptGated sys μv μs cost
          s budget ps).1
    ∧ μs s ≤ μs (runDualAttemptGated sys μv μs cost
          s budget ps).1
    ∧ countDualAttemptAccepted sys μv μs cost
        s budget ps
      ≤ countDualAttempts sys μv μs cost s budget ps
    ∧ countDualAttempts sys μv μs cost s budget ps
      ≤ spentDualAttempt sys μv μs cost s budget ps
    ∧ spentDualAttempt sys μv μs cost s budget ps
        + (runDualAttemptGated sys μv μs cost
            s budget ps).2
      = budget := by
  intro ps
  induction ps with
  | nil =>
      intro s budget
      simp [runDualAttemptGated,
        countDualAttemptAccepted, countDualAttempts,
        spentDualAttempt]
  | cons p rest ih =>
      intro s budget
      by_cases ha :
          attemptAffordable cost budget p = true
      · have hpos : 0 < cost p := by
          unfold attemptAffordable at ha
          simp at ha
          exact ha.1
        have hfit : cost p ≤ budget := by
          unfold attemptAffordable at ha
          simp at ha
          exact ha.2
        by_cases hd : dualOk sys μv μs s p = true
        · have hlt : μv s < μv (sys.step s p) := by
            unfold dualOk strictOk at hd
            simp at hd
            exact hd.1.2
          have hle : μs s ≤ μs (sys.step s p) := by
            unfold dualOk strictOk at hd
            simp at hd
            exact hd.2
          have hstep :
              stepDualAttemptGated sys μv μs cost
                  budget s p
                = (sys.step s p, budget - cost p) := by
            unfold stepDualAttemptGated
            simp [ha, hd]
          have h := ih (sys.step s p) (budget - cost p)
          unfold countDualAttemptAccepted
            countDualAttempts spentDualAttempt
            runDualAttemptGated
          simp [ha, hd, hstep] at h ⊢
          omega
        · have hstep :
              stepDualAttemptGated sys μv μs cost
                  budget s p
                = (s, budget - cost p) := by
            unfold stepDualAttemptGated
            simp [Bool.not_eq_true] at hd
            simp [ha, hd]
          have h := ih s (budget - cost p)
          unfold countDualAttemptAccepted
            countDualAttempts spentDualAttempt
            runDualAttemptGated
          simp [Bool.not_eq_true] at hd
          simp [ha, hd, hstep] at h ⊢
          omega
      · have hstep :
            stepDualAttemptGated sys μv μs cost
                budget s p
              = (s, budget) := by
          unfold stepDualAttemptGated
          simp [Bool.not_eq_true] at ha
          simp [ha]
        have h := ih s budget
        unfold countDualAttemptAccepted
          countDualAttempts spentDualAttempt
          runDualAttemptGated
        simp [Bool.not_eq_true] at ha
        simp [ha, hstep] at h ⊢
        omega

/-- Considered attempts — including sealed probes —
    never exceed the budget: a budget of `B` buys at
    most `B` looks at the sealed measure. -/
theorem runDualAttemptGated_attempts_le_budget
    {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget : Nat) :
    countDualAttempts sys μv μs cost s budget ps
      ≤ budget := by
  have h := runDualAttemptGated_accounting
    sys μv μs cost ps s budget
  omega

/-- Sealed progress never regresses over the whole
    run, now with charging composed in. -/
theorem runDualAttemptGated_sealed_monotone
    {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget : Nat) :
    μs s ≤ μs (runDualAttemptGated sys μv μs cost
      s budget ps).1 :=
  (runDualAttemptGated_accounting
    sys μv μs cost ps s budget).2.1

/-- Positive accepted count means real visible
    progress with no sealed loss, together, under
    attempt pricing. -/
theorem runDualAttemptGated_accepted_pos_imp
    {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) (ps : List P) (s : α)
    (budget : Nat)
    (h : 0 < countDualAttemptAccepted sys μv μs cost
      s budget ps) :
    μv s < μv (runDualAttemptGated sys μv μs cost
        s budget ps).1
    ∧ μs s ≤ μs (runDualAttemptGated sys μv μs cost
        s budget ps).1 := by
  have hb := runDualAttemptGated_accounting
    sys μv μs cost ps s budget
  exact ⟨by omega, hb.2.1⟩

/-- Zero budget considers nothing: no probes, no
    spend, state unmoved. -/
theorem runDualAttemptGated_zero_budget {α P : Type}
    (sys : GateSystem α P) (μv μs : α → Nat)
    (cost : P → Nat) :
    ∀ (ps : List P) (s : α),
    runDualAttemptGated sys μv μs cost s 0 ps = (s, 0)
    ∧ countDualAttemptAccepted sys μv μs cost s 0 ps
      = 0
    ∧ countDualAttempts sys μv μs cost s 0 ps = 0
    ∧ spentDualAttempt sys μv μs cost s 0 ps = 0 := by
  intro ps
  induction ps with
  | nil => intro s; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons p rest ih =>
      intro s
      have ha : attemptAffordable cost 0 p = false := by
        unfold attemptAffordable
        by_cases hpos : 0 < cost p
        · have : ¬ cost p ≤ 0 := by omega
          simp [hpos, this]
        · simp [hpos]
      have hstep :
          stepDualAttemptGated sys μv μs cost 0 s p
            = (s, 0) := by
        unfold stepDualAttemptGated
        simp [ha]
      have h := ih s
      unfold runDualAttemptGated
        countDualAttemptAccepted countDualAttempts
        spentDualAttempt
      simp [hstep, ha, h]

/-- Concrete, checked by `decide`. Visible measure
    `reserved`, sealed measure available stock, every
    attempt priced at 2, budget 5. The gaming stream
    `[reserve 5, reserve 5, reserve 5]` probes the
    sealed veto: the first two probes are considered,
    refused and charged (remaining 1), the third is
    unaffordable — attempts 2, accepted 0, spent 4,
    state unmoved. Under Phase 122's uncharged dual
    gate the same probes cost nothing at all. A mixed
    stream under visible `stock` (one refusal, one
    real restock) pays for both tries: attempts 2,
    accepted 1, spent 4, stock 15. -/
theorem dual_attempt_gate_concrete :
    runDualAttemptGated inventorySystem
        (fun i => i.reserved.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.reserve 5, .reserve 5, .reserve 5]
      = (⟨10, 0⟩, 1)
    ∧ countDualAttempts inventorySystem
        (fun i => i.reserved.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.reserve 5, .reserve 5, .reserve 5] = 2
    ∧ countDualAttemptAccepted inventorySystem
        (fun i => i.reserved.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.reserve 5, .reserve 5, .reserve 5] = 0
    ∧ spentDualAttempt inventorySystem
        (fun i => i.reserved.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.reserve 5, .reserve 5, .reserve 5] = 4
    ∧ runDualAttemptGated inventorySystem
        (fun i => i.stock.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.reserve 5, .restock 5]
      = (⟨15, 0⟩, 1)
    ∧ countDualAttempts inventorySystem
        (fun i => i.stock.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.reserve 5, .restock 5] = 2
    ∧ countDualAttemptAccepted inventorySystem
        (fun i => i.stock.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.reserve 5, .restock 5] = 1
    ∧ spentDualAttempt inventorySystem
        (fun i => i.stock.toNat)
        (fun i => (i.stock - i.reserved).toNat)
        (fun _ => 2) ⟨10, 0⟩ 5
        [.reserve 5, .restock 5] = 4 := by
  decide
