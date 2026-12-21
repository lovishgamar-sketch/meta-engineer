import CoreKernel

/-- Phase 28: constitution evolution is strengthening-only.
    New constitution accepted only if it implies old safety:
    every action satisfying new also satisfies old. -/
def Strengthens (new old : Constitution) : Prop :=
  ∀ a, Satisfies new a -> Satisfies old a

theorem strengthens_refl (c : Constitution) : Strengthens c c :=
  fun _ h => h

theorem strengthens_trans {a b c : Constitution}
    (h1 : Strengthens a b) (h2 : Strengthens b c) : Strengthens a c :=
  fun x hx => h2 x (h1 x hx)

/-- Adding a rule strengthens: more rules, fewer allowed actions. -/
theorem add_rule_strengthens (c : Constitution) (r : Rule) :
    Strengthens ⟨r :: c.rules⟩ c := by
  intro a h s hs hen
  exact h s (List.mem_cons_of_mem r hs) hen

/-- Verified actions under stronger constitution remain verified under old. -/
theorem verified_strengthens {new old : Constitution}
    (h : Strengthens new old) (v : VerifiedAction new) :
    Satisfies old v.1 :=
  h v.1 v.2

/-- Non-vacuity guard: strengthening must keep at least noop allowed,
    so forbid-everything constitutions are rejected. -/
def NonVacuous (c : Constitution) : Prop := Satisfies c .noop

theorem add_rule_nonvacuous {c : Constitution} {r : Rule}
    (hc : NonVacuous c) (hr : r.enabled = true -> r.predicate .noop) :
    NonVacuous ⟨r :: c.rules⟩ := by
  intro s hs hen
  cases hs with
  | head => exact hr hen
  | tail _ hmem => exact hc s hmem hen

#check add_rule_strengthens
#check verified_strengthens
