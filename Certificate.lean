import Elevator

/-! Phase 33: replayable ProofGate certificates.

Phases 29-32 prove the gate preserves the invariant for any
proposer. But a third party who only sees a claimed final state
still has to trust that the gate actually ran. This phase closes
that gap: a gated run emits a *certificate* — exactly the accepted
proposals, in order — and anyone can check it by raw replay, with
no gate and no trust in the proposer:

* `replay_acceptedTrace`: replaying the certificate with the raw
  (unguarded) step lands on exactly the gated run's final state.
* `traceSafe_acceptedTrace`: every intermediate state of the
  certificate satisfies the invariant, not just the final one.
* `traceSafe_replay_eq_runGated`: a trace that passes the safety
  check needs no gate at all — raw replay and gated run coincide,
  so the verifier's check is the whole story.
* `verifyCertificate_complete`: the certificate a gated run emits
  always verifies against its final state.
* `acceptedTrace_sublist` / `acceptedTrace_length_add_rejected`:
  the certificate contains only proposals that were actually made,
  and accepted + rejected accounts for every proposal.

Honest scope: this is a replay certificate, not a cryptographic
signature. It proves "this exact accepted trace, replayed under
this step function, stays safe and reaches this final state". It
does not prove who proposed what, and a *different* safe trace
reaching the same final state would also verify — that is the
intended semantics. The verifier must still trust the invariant
and step definitions (the frozen root of trust); what it no longer
trusts is the proposer or that the gate ran.
-/

/-- The certificate of a gated run: exactly the accepted proposals,
    in the order they were accepted. Rejected proposals leave no
    trace in the state, so they leave none in the certificate. -/
def acceptedTrace {α P : Type} (sys : GateSystem α P) :
    α -> List P -> List P
  | _, [] => []
  | s, p :: rest =>
      if sys.invariant (sys.step s p) then
        p :: acceptedTrace sys (sys.step s p) rest
      else
        acceptedTrace sys s rest

/-- The rejected proposals, for accounting. -/
def rejectedTrace {α P : Type} (sys : GateSystem α P) :
    α -> List P -> List P
  | _, [] => []
  | s, p :: rest =>
      if sys.invariant (sys.step s p) then
        rejectedTrace sys (sys.step s p) rest
      else
        p :: rejectedTrace sys s rest

/-- Raw replay: apply proposals with the unguarded step, no gate.
    This is all a certificate verifier does. -/
def replay {α P : Type} (sys : GateSystem α P) (s : α) (ps : List P) : α :=
  ps.foldl sys.step s

/-- Every intermediate state of a trace satisfies the invariant. -/
def traceSafe {α P : Type} (sys : GateSystem α P) : α -> List P -> Bool
  | _, [] => true
  | s, p :: rest =>
      sys.invariant (sys.step s p) && traceSafe sys (sys.step s p) rest

/-- Certificate verification: the trace is safe at every step and
    raw replay reaches exactly the claimed final state. -/
def verifyCertificate {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (s : α) (cert : List P) (final : α) : Bool :=
  traceSafe sys s cert && decide (replay sys s cert = final)

/-- Headline: replaying the certificate (raw, no gate) reproduces
    the gated run's final state exactly, for any proposal list. -/
theorem replay_acceptedTrace {α P : Type} (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α),
    replay sys s (acceptedTrace sys s ps) = runGated sys s ps := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      by_cases hc : sys.invariant (sys.step s p) = true
      · have h1 : acceptedTrace sys s (p :: rest)
            = p :: acceptedTrace sys (sys.step s p) rest := by
          simp [acceptedTrace, hc]
        have h2 : runGated sys s (p :: rest)
            = runGated sys (sys.step s p) rest := by
          simp [runGated, stepGated, hc]
        rw [h1, h2]
        show replay sys (sys.step s p) (acceptedTrace sys (sys.step s p) rest)
            = runGated sys (sys.step s p) rest
        exact ih _
      · have hf : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp hc
        have h1 : acceptedTrace sys s (p :: rest)
            = acceptedTrace sys s rest := by
          simp [acceptedTrace, hf]
        have h2 : runGated sys s (p :: rest) = runGated sys s rest := by
          simp [runGated, stepGated, hf]
        rw [h1, h2]
        exact ih s

/-- The certificate is safe at every intermediate step, not just
    at the end. -/
theorem traceSafe_acceptedTrace {α P : Type} (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α),
    traceSafe sys s (acceptedTrace sys s ps) = true := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      by_cases hc : sys.invariant (sys.step s p) = true
      · have h1 : acceptedTrace sys s (p :: rest)
            = p :: acceptedTrace sys (sys.step s p) rest := by
          simp [acceptedTrace, hc]
        rw [h1]
        simp [traceSafe, hc, ih]
      · have hf : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp hc
        have h1 : acceptedTrace sys s (p :: rest)
            = acceptedTrace sys s rest := by
          simp [acceptedTrace, hf]
        rw [h1]
        exact ih s

/-- A trace that passes the verifier's safety check needs no gate:
    raw replay and the gated run coincide on it. So verification
    really is the whole story — there is no hidden gate behaviour
    a certificate could be smuggling past the verifier. -/
theorem traceSafe_replay_eq_runGated {α P : Type} (sys : GateSystem α P) :
    ∀ (cert : List P) (s : α), traceSafe sys s cert = true ->
    replay sys s cert = runGated sys s cert := by
  intro cert
  induction cert with
  | nil => intro s _; rfl
  | cons p rest ih =>
      intro s h
      have hc : sys.invariant (sys.step s p) = true := by
        simp [traceSafe] at h; exact h.1
      have hrest : traceSafe sys (sys.step s p) rest = true := by
        simp [traceSafe, hc] at h; exact h
      have h2 : runGated sys s (p :: rest)
          = runGated sys (sys.step s p) rest := by
        simp [runGated, stepGated, hc]
      rw [h2]
      show replay sys (sys.step s p) rest = runGated sys (sys.step s p) rest
      exact ih _ hrest

/-- Soundness: a verifying certificate really is safe at every step
    and really reaches the claimed final state. -/
theorem verifyCertificate_sound {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (s : α) (cert : List P) (final : α)
    (h : verifyCertificate sys s cert final = true) :
    traceSafe sys s cert = true ∧ replay sys s cert = final := by
  simp [verifyCertificate] at h
  exact h

/-- Completeness: the certificate emitted by a gated run always
    verifies against that run's final state. -/
theorem verifyCertificate_complete {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (ps : List P) (s : α) :
    verifyCertificate sys s (acceptedTrace sys s ps)
      (runGated sys s ps) = true := by
  simp [verifyCertificate, traceSafe_acceptedTrace,
    replay_acceptedTrace]

/-- The certificate contains only proposals that were actually
    made, in order — nothing can be invented into it. -/
theorem acceptedTrace_sublist {α P : Type} (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α),
    List.Sublist (acceptedTrace sys s ps) ps := by
  intro ps
  induction ps with
  | nil => intro s; exact List.Sublist.slnil
  | cons p rest ih =>
      intro s
      by_cases hc : sys.invariant (sys.step s p) = true
      · have h1 : acceptedTrace sys s (p :: rest)
            = p :: acceptedTrace sys (sys.step s p) rest := by
          simp [acceptedTrace, hc]
        rw [h1]
        exact List.Sublist.cons_cons p (ih _)
      · have hf : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp hc
        have h1 : acceptedTrace sys s (p :: rest)
            = acceptedTrace sys s rest := by
          simp [acceptedTrace, hf]
        rw [h1]
        exact List.Sublist.cons p (ih s)

/-- Exact accounting: accepted + rejected = every proposal made.
    The certificate length is the accepted count the benchmark
    reports (Phase 29), with nothing dropped or double-counted. -/
theorem acceptedTrace_length_add_rejected {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α),
    (acceptedTrace sys s ps).length + (rejectedTrace sys s ps).length
      = ps.length := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      by_cases hc : sys.invariant (sys.step s p) = true
      · have h1 : acceptedTrace sys s (p :: rest)
            = p :: acceptedTrace sys (sys.step s p) rest := by
          simp [acceptedTrace, hc]
        have h2 : rejectedTrace sys s (p :: rest)
            = rejectedTrace sys (sys.step s p) rest := by
          simp [rejectedTrace, hc]
        rw [h1, h2]
        simp
        have := ih (sys.step s p)
        omega
      · have hf : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp hc
        have h1 : acceptedTrace sys s (p :: rest)
            = acceptedTrace sys s rest := by
          simp [acceptedTrace, hf]
        have h2 : rejectedTrace sys s (p :: rest)
            = p :: rejectedTrace sys s rest := by
          simp [rejectedTrace, hf]
        rw [h1, h2]
        simp
        have := ih s
        omega

/-! ### Concrete instance: the Phase 32 elevator adversarial stream -/

/-- Adversarial stream: floor 99, open door mid-motion, board 100,
    emergency while moving — mixed with legitimate commands. -/
def elevatorAdversarial : List ElevOp :=
  [.board 3, .closeDoor, .goTo 99, .goTo 5, .openDoor, .stop,
   .openDoor, .board 100, .alight 3]

/-- The certificate keeps exactly the legitimate commands. -/
example :
    acceptedTrace elevatorSystem elevatorInit elevatorAdversarial
      = [.board 3, .closeDoor, .goTo 5, .stop, .openDoor, .alight 3] := by
  decide

/-- And it verifies against the gated final state, by raw replay. -/
example :
    verifyCertificate elevatorSystem elevatorInit
      (acceptedTrace elevatorSystem elevatorInit elevatorAdversarial)
      (runGated elevatorSystem elevatorInit elevatorAdversarial)
      = true :=
  verifyCertificate_complete elevatorSystem elevatorAdversarial elevatorInit

/-- Tampering is caught: sneaking the rejected `goTo 99` back into
    the certificate fails verification (unsafe intermediate state),
    even before the final-state comparison. -/
example :
    verifyCertificate elevatorSystem elevatorInit
      [.board 3, .closeDoor, .goTo 99, .goTo 5, .stop, .openDoor,
       .alight 3]
      (runGated elevatorSystem elevatorInit elevatorAdversarial)
      = false := by
  decide
