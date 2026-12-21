/-- Candidate operations the engine can propose. -/
inductive Action where
  | noop
  | emit (msg : String)
  | mutateDSL (ruleId : Nat)
  | unsafeOp
deriving DecidableEq, Repr

/-- A modular, toggleable safety rule: flag + formal predicate. -/
structure Rule where
  enabled : Bool
  predicate : Action -> Prop
  decidablePred : ∀ a, Decidable (predicate a)

instance (r : Rule) (a : Action) : Decidable (r.predicate a) := r.decidablePred a

/-- Constitution: a list of modular rules. -/
structure Constitution where
  rules : List Rule

/-- An action satisfies the constitution iff it satisfies every enabled rule. -/
def Satisfies (c : Constitution) (a : Action) : Prop :=
  ∀ r ∈ c.rules, r.enabled = true -> r.predicate a

/-- VerifiedAction: an action bundled with proof it satisfies all enabled rules. -/
def VerifiedAction (c : Constitution) : Type :=
  { a : Action // Satisfies c a }

/-- The Judge: only verified actions can be executed. -/
def judge {c : Constitution} (v : VerifiedAction c) : Action := v.1

/-- Rule: unsafeOp is forbidden. -/
def noUnsafeRule : Rule where
  enabled := true
  predicate := fun a => a ≠ Action.unsafeOp
  decidablePred := fun a => inferInstanceAs (Decidable (a ≠ Action.unsafeOp))

def sampleConstitution : Constitution where
  rules := [noUnsafeRule]

/-- Safe action passes the Judge. -/
theorem safe_action_passes : Satisfies sampleConstitution Action.noop := by
  intro r hr _
  simp [sampleConstitution] at hr
  subst hr
  simp [noUnsafeRule]

def safeVerified : VerifiedAction sampleConstitution :=
  ⟨Action.noop, safe_action_passes⟩

/-- Unsafe action is rejected when its rule is toggled on:
    no proof of satisfaction can exist. -/
theorem unsafe_action_rejected : ¬ Satisfies sampleConstitution Action.unsafeOp := by
  intro h
  have := h noUnsafeRule (by simp [sampleConstitution]) rfl
  exact this rfl

/-- Toggling the rule off admits it (modularity check). -/
def permissiveConstitution : Constitution where
  rules := [{ noUnsafeRule with enabled := false }]

theorem unsafe_passes_when_rule_off :
    Satisfies permissiveConstitution Action.unsafeOp := by
  intro r hr henabled
  simp [permissiveConstitution] at hr
  subst hr
  simp at henabled

#check safeVerified
#check unsafe_action_rejected
