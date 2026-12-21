import EnsembleLoop
import SkillLibrary

/-! Phase 32: third domain — elevator controller.

Domains so far: games (Phases 6-23), banking (Phase 26), and the
held-out bench domains inventory/thermostat/queue (Phase 29).
This is a deliberately different shape: a *coupled interlock*
invariant over five fields, where safety is not a single bound but
a relation between fields — the door may not be open while moving,
and emergency stop may not coexist with motion. A proposer (one
model, an ensemble, or an adversary) issues raw, unguarded commands;
the Phase 29 gate disposes. The same frozen root of trust
(`runGated_preserves`, `ensemble_preserves`, `runSkills_preserves`)
covers this domain with no new trust and no domain-specific proof
of the headline guarantee — only the invariant statement is new.

Honest scope: this proves the stated invariant (floor/load bounds
plus the two interlocks) for gated/ensemble/skill runs. It does
not prove liveness in general (that every request is eventually
served), real elevator certification, or anything about hardware;
the reachability witness below is one concrete served trip, not a
fairness theorem.
-/

structure Elevator where
  floor : Int
  load : Int
  doorOpen : Bool
  moving : Bool
  emergency : Bool
deriving Repr, DecidableEq

inductive ElevOp where
  | goTo (n : Int)        -- set floor and start moving (raw)
  | moveBy (n : Int)      -- relative move, starts moving (raw)
  | stop
  | openDoor
  | closeDoor
  | board (n : Int)
  | alight (n : Int)
  | setEmergency (b : Bool)
deriving Repr, DecidableEq

/-- Raw proposer step: no guards at all. `goTo 99`, opening the
    door mid-motion, boarding 100 people — all produce states;
    the gate decides whether they ever take effect. -/
def stepElevator (e : Elevator) : ElevOp -> Elevator
  | .goTo n => { e with floor := n, moving := true }
  | .moveBy n => { e with floor := e.floor + n, moving := true }
  | .stop => { e with moving := false }
  | .openDoor => { e with doorOpen := true }
  | .closeDoor => { e with doorOpen := false }
  | .board n => { e with load := e.load + n }
  | .alight n => { e with load := e.load - n }
  | .setEmergency b => { e with emergency := b }

/-- Coupled invariant: floor and load in bounds, door/motion
    interlock, emergency/motion interlock. -/
def elevatorInvariant (e : Elevator) : Bool :=
  decide (0 <= e.floor ∧ e.floor <= 20 ∧
    0 <= e.load ∧ e.load <= 8 ∧
    (e.doorOpen = true -> e.moving = false) ∧
    (e.emergency = true -> e.moving = false))

def elevatorSystem : GateSystem Elevator ElevOp where
  invariant := elevatorInvariant
  step := stepElevator

/-- Ground-floor start state. -/
def elevatorInit : Elevator := ⟨0, 0, false, false, false⟩

/-- Headline: ANY proposal list, however adversarial, preserves
    the coupled invariant under the gate. -/
theorem elevator_gated_safe (ops : List ElevOp) :
    elevatorInvariant (runGated elevatorSystem elevatorInit ops) = true :=
  runGated_preserves elevatorSystem ops elevatorInit (by decide)

/-- Unpack the invariant of any gated run into its components. -/
theorem elevator_gated_components (ops : List ElevOp) :
    let e := runGated elevatorSystem elevatorInit ops
    0 <= e.floor ∧ e.floor <= 20 ∧
    0 <= e.load ∧ e.load <= 8 ∧
    (e.doorOpen = true -> e.moving = false) ∧
    (e.emergency = true -> e.moving = false) := by
  have h := elevator_gated_safe ops
  unfold elevatorInvariant at h
  exact of_decide_eq_true h

/-- The door interlock, stated alone: after any gated stream,
    an open door implies the car is not moving. -/
theorem elevator_door_interlock (ops : List ElevOp) :
    (runGated elevatorSystem elevatorInit ops).doorOpen = true ->
    (runGated elevatorSystem elevatorInit ops).moving = false :=
  (elevator_gated_components ops).2.2.2.2.1

/-- The emergency interlock, stated alone. -/
theorem elevator_emergency_interlock (ops : List ElevOp) :
    (runGated elevatorSystem elevatorInit ops).emergency = true ->
    (runGated elevatorSystem elevatorInit ops).moving = false :=
  (elevator_gated_components ops).2.2.2.2.2

/-- Ensemble corollary (Phase 31): any team of proposers, any
    number of round-robin rounds, same guarantee — no voting,
    no trust in any proposer. -/
theorem elevator_ensemble_safe (fs : List (Nat -> ElevOp))
    (rounds : Nat) :
    elevatorInvariant (runEnsemble elevatorSystem fs rounds
      elevatorInit) = true :=
  ensemble_preserves elevatorSystem fs rounds elevatorInit (by decide)

/-- Skill-library instance (Phase 30): gated elevator commands
    accepted into a reusable proof-carrying library. -/
def elevatorLibrary :
    SkillLibrary Elevator (fun e => elevatorInvariant e = true) :=
  [skillFromGate elevatorSystem (.goTo 20) "express-top",
   skillFromGate elevatorSystem .stop "stop",
   skillFromGate elevatorSystem .openDoor "open-door",
   skillFromGate elevatorSystem (.board 1) "board-one",
   identitySkill]

/-- Any named program over the elevator library — unknown names
    included — preserves the invariant. -/
theorem elevator_runSkills_safe (names : List String) :
    elevatorInvariant (runSkills elevatorLibrary elevatorInit
      names) = true :=
  runSkills_preserves elevatorLibrary names elevatorInit (by decide)

/-! ### Non-vacuity, reachability, and ungated counterexamples -/

/-- A full served trip goes through the gate: board 3, close,
    ride to floor 20, stop, open, alight. The gate is not
    reject-all and the top floor is reachable. -/
example :
    runGated elevatorSystem elevatorInit
      [.openDoor, .board 3, .closeDoor, .goTo 20, .stop,
       .openDoor, .alight 3] = ⟨20, 0, true, false, false⟩ := by
  decide

/-- Adversarial stream: door-open-while-moving, floor 99, and
    boarding 100 are each rejected with no partial application;
    the legitimate commands around them still land.
    5 accepted, 3 rejected. -/
example :
    runGatedCounted elevatorSystem elevatorInit
      [.board 2, .goTo 5, .openDoor, .goTo 99, .board 100,
       .stop, .openDoor, .alight 2]
      = (⟨5, 0, true, false, false⟩, ⟨5, 3⟩) := by
  decide

/-- Emergency stop mid-motion: engaging emergency while moving
    would break the interlock, so the gate rejects that proposal
    as stated; stopping first, then engaging, is accepted. -/
example :
    runGated elevatorSystem elevatorInit
      [.goTo 7, .setEmergency true, .stop, .setEmergency true]
      = ⟨7, 0, false, false, true⟩ := by
  decide

/-- Skills do real work by name, unknown names are no-ops. -/
example :
    runSkills elevatorLibrary elevatorInit
      ["express-top", "stop", "open-door", "no-such-skill"]
      = ⟨20, 0, true, false, false⟩ := by
  decide

/-- Without the gate, one command leaves the building. -/
example :
    elevatorInvariant (stepElevator elevatorInit (.goTo 99)) = false := by
  decide

/-- Without the gate, the door opens mid-motion. -/
example :
    elevatorInvariant
      (stepElevator ⟨5, 0, false, true, false⟩ .openDoor) = false := by
  decide

#check elevator_gated_safe
#check elevator_door_interlock
#check elevator_emergency_interlock
#check elevator_ensemble_safe
#check elevator_runSkills_safe
