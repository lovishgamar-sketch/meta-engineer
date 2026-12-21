import CanonicalCertificate

/-! Phase 38: product gate — many domains, one gate, no cross-talk.

Phases 29-37 each run one domain under the frozen gate. A real
foundry runs several domains at once (banking beside an elevator
controller beside inventory), and then a new question appears that
no single-domain theorem answers: can proposals aimed at one domain
corrupt, block, or even just *touch* another domain sharing the
same gate and proposal stream?

This phase answers it for the product of two gate systems. The
product state is a pair, a proposal is tagged `Sum.inl`/`Sum.inr`
for the domain it addresses, and the product invariant is the
conjunction of the two. Headlines:

* `product_gated_safe`: any mixed stream preserves *both*
  invariants — this is `runGated_preserves` on the product, so the
  frozen root of trust needs no extension.
* `stepGated_product_inl_snd` / `stepGated_product_inr_fst`: one
  gated step addressed to one domain leaves the other component
  bit-for-bit unchanged, accepted or rejected, with no safety
  hypothesis at all.
* `runGated_product_inl` / `runGated_product_inr`: a stream
  addressed to one domain alone is *exactly* that domain's own
  gated run paired with the untouched other state — sharing the
  gate neither helps nor hinders it (given the other domain starts
  safe; see the honest scope below).
* `product_streams_commute`: a left-domain stream and a
  right-domain stream commute — running all of one then all of the
  other, in either order, lands on the same pair. Scheduling
  between domains is therefore a performance choice, never a
  correctness one.

Honest scope: the one-sided exactness lemmas need the *other*
domain to start safe. If it starts unsafe, the conjunction
invariant is false and the product gate rejects everything,
including proposals that are safe for their own domain — the
product gate is fail-closed across domains, it does not repair a
domain that was already broken before the stream began. Domains
that genuinely interact (a transfer that must debit one account
and credit another atomically) are not a product; they need a
single coupled invariant like Phase 32's elevator, and this phase
claims nothing about them.
-/

/-- Product of two gate systems: pair state, tagged proposals,
    conjunction invariant. A raw step touches only the component
    its tag addresses; the gate then checks the conjunction. -/
def productSystem {α β P Q : Type} (sys₁ : GateSystem α P)
    (sys₂ : GateSystem β Q) : GateSystem (α × β) (P ⊕ Q) where
  invariant s := sys₁.invariant s.1 && sys₂.invariant s.2
  step s p := match p with
    | .inl p => (sys₁.step s.1 p, s.2)
    | .inr q => (s.1, sys₂.step s.2 q)

/-- The product invariant is exactly the conjunction. -/
theorem product_invariant {α β P Q : Type} (sys₁ : GateSystem α P)
    (sys₂ : GateSystem β Q) (s : α × β) :
    (productSystem sys₁ sys₂).invariant s
      = (sys₁.invariant s.1 && sys₂.invariant s.2) := rfl

/-- Headline: any mixed proposal stream, however adversarial,
    preserves both domains' invariants under the one product gate. -/
theorem product_gated_safe {α β P Q : Type} (sys₁ : GateSystem α P)
    (sys₂ : GateSystem β Q) (ps : List (P ⊕ Q)) (s : α × β)
    (h₁ : sys₁.invariant s.1 = true)
    (h₂ : sys₂.invariant s.2 = true) :
    sys₁.invariant (runGated (productSystem sys₁ sys₂) s ps).1 = true ∧
    sys₂.invariant (runGated (productSystem sys₁ sys₂) s ps).2 = true := by
  have h := runGated_preserves (productSystem sys₁ sys₂) ps s (by
    simp [product_invariant, h₁, h₂])
  rw [product_invariant] at h
  simp at h
  exact h

/-- Non-interference, one step: a proposal addressed to the left
    domain never changes the right component, accepted or rejected,
    safe start or not. -/
theorem stepGated_product_inl_snd {α β P Q : Type}
    (sys₁ : GateSystem α P) (sys₂ : GateSystem β Q)
    (s : α × β) (p : P) :
    (stepGated (productSystem sys₁ sys₂) s (.inl p)).2 = s.2 := by
  unfold stepGated productSystem
  split <;> rfl

/-- Non-interference, one step, other side. -/
theorem stepGated_product_inr_fst {α β P Q : Type}
    (sys₁ : GateSystem α P) (sys₂ : GateSystem β Q)
    (s : α × β) (q : Q) :
    (stepGated (productSystem sys₁ sys₂) s (.inr q)).1 = s.1 := by
  unfold stepGated productSystem
  split <;> rfl

/-- One left-addressed gated step is exactly the left domain's own
    gated step, paired with the untouched right state — provided
    the right domain is currently safe (otherwise the conjunction
    fails closed; see the module doc). -/
theorem stepGated_product_inl {α β P Q : Type}
    (sys₁ : GateSystem α P) (sys₂ : GateSystem β Q)
    (s : α × β) (p : P) (h₂ : sys₂.invariant s.2 = true) :
    stepGated (productSystem sys₁ sys₂) s (.inl p)
      = (stepGated sys₁ s.1 p, s.2) := by
  unfold stepGated
  by_cases h : sys₁.invariant (sys₁.step s.1 p) = true <;>
    simp [h, h₂, productSystem]

/-- One right-addressed gated step, symmetrically. -/
theorem stepGated_product_inr {α β P Q : Type}
    (sys₁ : GateSystem α P) (sys₂ : GateSystem β Q)
    (s : α × β) (q : Q) (h₁ : sys₁.invariant s.1 = true) :
    stepGated (productSystem sys₁ sys₂) s (.inr q)
      = (s.1, stepGated sys₂ s.2 q) := by
  unfold stepGated
  by_cases h : sys₂.invariant (sys₂.step s.2 q) = true <;>
    simp [h, h₁, productSystem]

/-- A left-only stream through the shared product gate is exactly
    the left domain's own gated run; the right state is untouched.
    Sharing the gate neither helps nor hinders the left domain. -/
theorem runGated_product_inl {α β P Q : Type}
    (sys₁ : GateSystem α P) (sys₂ : GateSystem β Q) :
    ∀ (ps : List P) (s : α × β), sys₂.invariant s.2 = true ->
    runGated (productSystem sys₁ sys₂) s (ps.map Sum.inl)
      = (runGated sys₁ s.1 ps, s.2) := by
  intro ps
  induction ps with
  | nil => intro s _; rfl
  | cons p ps ih =>
      intro s h₂
      simp only [List.map_cons, runGated]
      rw [stepGated_product_inl sys₁ sys₂ s p h₂]
      exact ih _ h₂

/-- A right-only stream, symmetrically. -/
theorem runGated_product_inr {α β P Q : Type}
    (sys₁ : GateSystem α P) (sys₂ : GateSystem β Q) :
    ∀ (qs : List Q) (s : α × β), sys₁.invariant s.1 = true ->
    runGated (productSystem sys₁ sys₂) s (qs.map Sum.inr)
      = (s.1, runGated sys₂ s.2 qs) := by
  intro qs
  induction qs with
  | nil => intro s _; rfl
  | cons q qs ih =>
      intro s h₁
      simp only [List.map_cons, runGated]
      rw [stepGated_product_inr sys₁ sys₂ s q h₁]
      exact ih _ h₁

/-- Cross-domain scheduling is not a correctness choice: a
    left-domain stream and a right-domain stream commute. Either
    order lands on the pair of the two domains' own gated runs. -/
theorem product_streams_commute {α β P Q : Type}
    (sys₁ : GateSystem α P) (sys₂ : GateSystem β Q)
    (ps : List P) (qs : List Q) (s : α × β)
    (h₁ : sys₁.invariant s.1 = true)
    (h₂ : sys₂.invariant s.2 = true) :
    runGated (productSystem sys₁ sys₂) s
        ((ps.map Sum.inl) ++ (qs.map Sum.inr))
      = runGated (productSystem sys₁ sys₂) s
        ((qs.map Sum.inr) ++ (ps.map Sum.inl)) := by
  rw [runGated_append, runGated_append,
    runGated_product_inl sys₁ sys₂ ps s h₂,
    runGated_product_inr sys₁ sys₂ qs s h₁,
    runGated_product_inr sys₁ sys₂ qs
      (runGated sys₁ s.1 ps, s.2)
      (runGated_preserves sys₁ ps s.1 h₁),
    runGated_product_inl sys₁ sys₂ ps
      (s.1, runGated sys₂ s.2 qs)
      (runGated_preserves sys₂ qs s.2 h₂)]

/-- Concrete instance: inventory (Phase 29) beside the elevator
    (Phase 32), one mixed adversarial stream. Overselling and
    `goTo 99` are rejected in their own domains; the legitimate
    restock, boarding, and ride to floor 20 go through; neither
    domain's rejections disturb the other's accepted work. -/
example :
    runGated (productSystem inventorySystem elevatorSystem)
        (⟨10, 0⟩, elevatorInit)
        [.inl (.sell 999), .inr (.goTo 99), .inl (.restock 5),
         .inr (.board 3), .inr (.goTo 20)]
      = (⟨15, 0⟩, ⟨20, 3, false, true, false⟩) := by decide

#check product_gated_safe
#check runGated_product_inl
#check product_streams_commute
