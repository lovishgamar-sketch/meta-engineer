import Certificate

/-! Phase 34: repair gate — fix unsafe proposals, don't just reject.

The Phase 29 gate is binary: a proposal whose raw result breaks the
invariant is rejected whole, so the proposer's intent is lost and
the cost per accepted change (Phase 29 bench: 1.754 proposals per
accepted change) pays for every near-miss. Many near-misses are
mechanically fixable — a floor of 99 clamps to 20, a load of 100
clamps to 8, an open door forces `moving := false`.

This phase adds a third outcome between accept and reject:

1. raw result safe        -> accept exactly as proposed
                              (`stepRepaired_of_safe`: repair never
                              distorts safe work);
2. raw unsafe, repair safe -> accept the repaired state
                              (`stepRepaired_of_unsafe_repaired`);
3. repair also unsafe      -> reject, state untouched, exactly
                              like the plain gate
                              (`stepRepaired_of_unrepairable`).

The repair function is **untrusted**, like the proposer: the gate
re-checks the invariant on the repaired state, so a bad repair can
only lose the proposal, never break safety
(`runRepaired_preserves`, any repair, any proposal list). The plain
gate is the special case `repair = id`
(`runRepaired_id_eq_runGated`), so nothing proved before is lost.

Honest scope: safety and non-distortion of safe proposals are
proved; that a repair preserves the proposer's *intent* is not —
clamping `goTo 99` to floor 20 is a policy choice of the repair
function, not a theorem. A repaired step also cannot be replayed
from the Phase 33 certificate alone (the certificate records
proposals, not repairs); recording repairs in the certificate is
future work. The elevator repair below is proved always-safe
(`elevatorRepair_always_safe`), so on that domain no proposal is
ever fully rejected — but that is a property of this repair, not
of repair gates in general.
-/

/-- One repair-gated step: accept safe proposals verbatim, repair
    unsafe ones if the repair passes the same invariant check,
    otherwise reject with the state untouched. -/
def stepRepaired {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) (s : α) (p : P) : α :=
  if sys.invariant (sys.step s p) then sys.step s p
  else if sys.invariant (repair (sys.step s p)) then
    repair (sys.step s p)
  else s

/-- Soundness, one step: a repair-gated step never breaks the
    invariant, whatever the repair function does. -/
theorem stepRepaired_preserves {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) (s : α) (p : P)
    (h : sys.invariant s = true) :
    sys.invariant (stepRepaired sys repair s p) = true := by
  unfold stepRepaired
  by_cases h1 : sys.invariant (sys.step s p) = true
  · simp [h1]
  · by_cases h2 : sys.invariant (repair (sys.step s p)) = true
    · simp [h1, h2]
    · simp [h1, h2, h]

/-- Non-distortion: a safe proposal is accepted exactly as
    proposed — the repair function is not even consulted. -/
theorem stepRepaired_of_safe {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) (s : α) (p : P)
    (h : sys.invariant (sys.step s p) = true) :
    stepRepaired sys repair s p = sys.step s p := by
  simp [stepRepaired, h]

/-- Repair outcome: an unsafe proposal whose repair is safe lands
    on exactly the repaired state. -/
theorem stepRepaired_of_unsafe_repaired {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (s : α) (p : P)
    (h1 : sys.invariant (sys.step s p) = false)
    (h2 : sys.invariant (repair (sys.step s p)) = true) :
    stepRepaired sys repair s p = repair (sys.step s p) := by
  simp [stepRepaired, h1, h2]

/-- Fallback: if the repair is unsafe too, the proposal is
    rejected whole — no partial application, same as Phase 29. -/
theorem stepRepaired_of_unrepairable {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) (s : α) (p : P)
    (h1 : sys.invariant (sys.step s p) = false)
    (h2 : sys.invariant (repair (sys.step s p)) = false) :
    stepRepaired sys repair s p = s := by
  simp [stepRepaired, h1, h2]

/-- Run a whole proposal list through the repair gate. -/
def runRepaired {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) : α -> List P -> α
  | s, [] => s
  | s, p :: rest => runRepaired sys repair (stepRepaired sys repair s p) rest

/-- Headline theorem: ANY proposal list and ANY repair function —
    including an adversarial repair trying to smuggle unsafe
    states past the gate — preserves the invariant. -/
theorem runRepaired_preserves {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) :
    ∀ (ps : List P) (s : α), sys.invariant s = true ->
    sys.invariant (runRepaired sys repair s ps) = true := by
  intro ps
  induction ps with
  | nil => intro s h; exact h
  | cons p rest ih =>
      intro s h
      exact ih _ (stepRepaired_preserves sys repair s p h)

/-- The plain Phase 29 gate is the repair gate with identity
    repair: one step agrees... -/
theorem stepRepaired_id_eq_stepGated {α P : Type}
    (sys : GateSystem α P) (s : α) (p : P) :
    stepRepaired sys id s p = stepGated sys s p := by
  unfold stepRepaired stepGated
  by_cases h1 : sys.invariant (sys.step s p) = true
  · simp [h1]
  · simp [h1]

/-- ...and therefore whole runs agree. Repair is a strict
    generalisation of the gate, not a replacement for it. -/
theorem runRepaired_id_eq_runGated {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (s : α),
    runRepaired sys id s ps = runGated sys s ps := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      unfold runRepaired runGated
      rw [stepRepaired_id_eq_stepGated]
      exact ih _

/-! ### Three-way accounting

Benchmark reporting needs the third outcome counted separately:
accepted-as-is, repaired, and rejected. -/

structure RepairStats where
  accepted : Nat
  repaired : Nat
  rejected : Nat
deriving Repr, DecidableEq

def runRepairedCounted {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) : α -> List P -> α × RepairStats
  | s, [] => (s, ⟨0, 0, 0⟩)
  | s, p :: rest =>
      let (s', st) :=
        runRepairedCounted sys repair (stepRepaired sys repair s p) rest
      if sys.invariant (sys.step s p) then
        (s', ⟨st.accepted + 1, st.repaired, st.rejected⟩)
      else if sys.invariant (repair (sys.step s p)) then
        (s', ⟨st.accepted, st.repaired + 1, st.rejected⟩)
      else
        (s', ⟨st.accepted, st.repaired, st.rejected + 1⟩)

/-- Counted runs preserve the invariant too. -/
theorem runRepairedCounted_preserves {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) :
    ∀ (ps : List P) (s : α), sys.invariant s = true ->
    sys.invariant (runRepairedCounted sys repair s ps).1 = true := by
  intro ps
  induction ps with
  | nil => intro s h; exact h
  | cons p rest ih =>
      intro s h
      have hstep := stepRepaired_preserves sys repair s p h
      have hrest := ih (stepRepaired sys repair s p) hstep
      unfold runRepairedCounted
      by_cases h1 : sys.invariant (sys.step s p) = true <;>
        by_cases h2 : sys.invariant (repair (sys.step s p)) = true <;>
        simp [h1, h2] at hrest ⊢ <;> exact hrest

/-- Every proposal is accounted for exactly once:
    accepted + repaired + rejected = total. -/
theorem runRepairedCounted_total {α P : Type}
    (sys : GateSystem α P) (repair : α -> α) :
    ∀ (ps : List P) (s : α),
    (runRepairedCounted sys repair s ps).2.accepted +
    (runRepairedCounted sys repair s ps).2.repaired +
    (runRepairedCounted sys repair s ps).2.rejected = ps.length := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      have h := ih (stepRepaired sys repair s p)
      unfold runRepairedCounted
      by_cases h1 : sys.invariant (sys.step s p) = true <;>
        by_cases h2 : sys.invariant (repair (sys.step s p)) = true <;>
        simp [h1, h2] <;> omega

/-! ### Concrete repair: the Phase 32 elevator

Clamp floor and load into range; an open door or an engaged
emergency forces the car stopped. This repair is total: its
output satisfies the coupled invariant for *every* input, so on
this domain the repair gate never has to fully reject. -/

def clampInt (lo hi x : Int) : Int := max lo (min hi x)

def elevatorRepair (e : Elevator) : Elevator :=
  { floor := clampInt 0 20 e.floor
    load := clampInt 0 8 e.load
    doorOpen := e.doorOpen
    moving := e.moving && !e.doorOpen && !e.emergency
    emergency := e.emergency }

/-- The elevator repair always lands inside the invariant —
    coupled interlocks included. -/
theorem elevatorRepair_always_safe (e : Elevator) :
    elevatorInvariant (elevatorRepair e) = true := by
  unfold elevatorInvariant elevatorRepair clampInt
  simp only [decide_eq_true_eq]
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro hdoor
    simp [hdoor]
  · intro hemerg
    simp [hemerg]

/-- Any proposal stream through the elevator repair gate stays
    safe (generic theorem, this domain's repair). -/
theorem elevator_repaired_safe (ops : List ElevOp) :
    elevatorInvariant
      (runRepaired elevatorSystem elevatorRepair elevatorInit ops)
      = true :=
  runRepaired_preserves elevatorSystem elevatorRepair ops
    elevatorInit (by decide)

/-- With an always-safe repair, rejection is impossible: every
    step is either accepted as-is or repaired. -/
theorem elevator_stepRepaired_never_rejects (e : Elevator)
    (op : ElevOp) :
    stepRepaired elevatorSystem elevatorRepair e op =
      stepElevator e op ∨
    stepRepaired elevatorSystem elevatorRepair e op =
      elevatorRepair (stepElevator e op) := by
  by_cases h1 : elevatorInvariant (stepElevator e op) = true
  · exact Or.inl (stepRepaired_of_safe _ _ _ _ h1)
  · have h1' : elevatorInvariant (stepElevator e op) = false := by
      cases hb : elevatorInvariant (stepElevator e op) with
      | false => rfl
      | true => exact absurd hb h1
    exact Or.inr (stepRepaired_of_unsafe_repaired _ _ _ _ h1'
      (elevatorRepair_always_safe _))

/-! ### Non-vacuity: same adversarial stream, gate vs repair gate -/

/-- The Phase 32 adversarial stream under the plain gate ended at
    floor 5 with 3 rejections. Under the repair gate the same
    stream keeps the proposer's intent where it safely can:
    `goTo 99` clamps to floor 20, `board 100` clamps to load 8,
    and opening the door mid-motion stops the car instead of
    being refused. 5 accepted as-is, 3 repaired, 0 rejected. -/
example :
    runRepairedCounted elevatorSystem elevatorRepair elevatorInit
      [.board 2, .goTo 5, .openDoor, .goTo 99, .board 100,
       .stop, .openDoor, .alight 2]
      = (⟨20, 6, true, false, false⟩, ⟨5, 3, 0⟩) := by
  decide

/-- A safe proposal is not distorted even by a repair that would
    mangle it: repair is only consulted on unsafe results. -/
example :
    stepRepaired elevatorSystem (fun _ => ⟨99, 99, true, true, true⟩)
      elevatorInit (.goTo 7) = ⟨7, 0, false, true, false⟩ := by
  decide

/-- An adversarial repair cannot smuggle an unsafe state in: if
    its output breaks the invariant, the proposal is rejected
    whole, exactly like the plain gate. -/
example :
    stepRepaired elevatorSystem (fun _ => ⟨99, 99, true, true, true⟩)
      elevatorInit (.goTo 99) = elevatorInit := by
  decide

#check runRepaired_preserves
#check stepRepaired_of_safe
#check runRepaired_id_eq_runGated
#check runRepairedCounted_total
#check elevatorRepair_always_safe
#check elevator_stepRepaired_never_rejects
