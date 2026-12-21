import CoreKernel

/-- A proposal to change architecture/DSL, carrying a candidate action. -/
structure MutationProposal where
  ruleId : Nat
  description : String
  candidate : Action

/-- Engine state: current DSL version + constitution. -/
structure EngineState where
  dslVersion : Nat
  constitution : Constitution

/-- VerifiedMutation: applies ONLY if proposal carries proof of
    satisfying every enabled rule (via VerifiedAction). -/
def applyVerifiedMutation (s : EngineState)
    (p : MutationProposal)
    (v : VerifiedAction s.constitution)
    (_h : v.1 = p.candidate) : EngineState :=
  { s with dslVersion := s.dslVersion + 1 }

/-- Convenience: mutateDSL proposal constructor. -/
def dslProposal (ruleId : Nat) (desc : String) : MutationProposal :=
  { ruleId, description := desc, candidate := Action.mutateDSL ruleId }

/-- Sample safe mutation passes. -/
theorem safe_mutation_satisfies :
    Satisfies sampleConstitution (Action.mutateDSL 1) := by
  intro r hr _
  simp [sampleConstitution] at hr
  subst hr
  simp [noUnsafeRule]

def safeMutationVerified : VerifiedAction sampleConstitution :=
  ⟨Action.mutateDSL 1, safe_mutation_satisfies⟩

def sampleState : EngineState :=
  { dslVersion := 1, constitution := sampleConstitution }

example : (applyVerifiedMutation sampleState (dslProposal 1 "add rule")
    safeMutationVerified rfl).dslVersion = 2 := rfl

/-- A rule-violating mutation can never be applied when its rule is on:
    no VerifiedAction for unsafeOp exists under sampleConstitution,
    so applyVerifiedMutation can never receive one for it. -/
theorem violating_mutation_never_applied
    (v : VerifiedAction sampleConstitution) : v.1 ≠ Action.unsafeOp := by
  intro hv
  have hsat : Satisfies sampleConstitution Action.unsafeOp := hv ▸ v.2
  exact unsafe_action_rejected hsat

/-- Unverified mutation has no path: applying requires the proof term. -/
theorem mutation_requires_proof
    (s : EngineState) (p : MutationProposal)
    (v : VerifiedAction s.constitution) (h : v.1 = p.candidate) :
    Satisfies s.constitution p.candidate := h ▸ v.2

#check applyVerifiedMutation
#check violating_mutation_never_applied
