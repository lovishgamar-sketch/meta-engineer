import CoreKernel
import Mutator

/-- Decidable check: every enabled rule's predicate holds. -/
def checkAction (c : Constitution) (a : Action) : Bool :=
  c.rules.all fun r => !r.enabled || decide (r.predicate a)

theorem checkAction_sound {c : Constitution} {a : Action}
    (h : checkAction c a = true) : Satisfies c a := by
  intro r hr henabled
  have hall := List.all_eq_true.mp h r hr
  simp [henabled] at hall
  exact hall

/-- Loop state: version, constitution, applied history, rejected log. -/
structure LoopState where
  version : Nat
  constitution : Constitution
  history : List Action
  rejected : List Action

/-- One step: apply only with proof from decidable check, else log rejection. -/
def step (s : LoopState) (p : MutationProposal) : LoopState :=
  if h : checkAction s.constitution p.candidate = true then
    let v : VerifiedAction s.constitution :=
      ⟨p.candidate, checkAction_sound h⟩
    let applied := applyVerifiedMutation
      { dslVersion := s.version, constitution := s.constitution } p v rfl
    { s with version := applied.dslVersion,
             history := p.candidate :: s.history }
  else
    { s with rejected := p.candidate :: s.rejected }

def runLoop : LoopState -> List MutationProposal -> LoopState
  | s, [] => s
  | s, p :: ps => runLoop (step s p) ps

/-- Safety invariant: every applied mutation satisfies enabled rules. -/
def SafeHistory (s : LoopState) : Prop :=
  ∀ a ∈ s.history, Satisfies s.constitution a

theorem step_preserves_safety {s : LoopState} (p : MutationProposal)
    (hs : SafeHistory s) : SafeHistory (step s p) := by
  unfold step
  by_cases h : checkAction s.constitution p.candidate = true
  · simp [h]
    intro a ha
    simp at ha
    rcases ha with rfl | ha
    · exact checkAction_sound h
    · exact hs a ha
  · simp [h]
    exact hs

/-- Global invariant: any proposal list, history stays safe. -/
theorem loop_preserves_safety :
    ∀ (ps : List MutationProposal) (s : LoopState),
      SafeHistory s -> SafeHistory (runLoop s ps) := by
  intro ps
  induction ps with
  | nil => intro s hs; exact hs
  | cons p ps ih =>
      intro s hs
      exact ih (step s p) (step_preserves_safety p hs)

theorem empty_history_safe (s : LoopState) (h : s.history = []) :
    SafeHistory s := by
  intro a ha; simp [h] at ha

#check loop_preserves_safety
