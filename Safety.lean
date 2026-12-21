import Arena2D

/-- Phase 19: scoped anti-softlock / safe-zone invariants (Gemini design). -/
def SafePoint (p : Vec2) : Prop :=
  0 <= p.x ∧ p.x <= 1000 ∧ 0 <= p.y ∧ p.y <= 600 ∧
  ∀ r ∈ defaultObstacles, pointInRect p r = false

def isSafePoint (p : Vec2) : Bool :=
  decide (0 <= p.x ∧ p.x <= 1000 ∧ 0 <= p.y ∧ p.y <= 600) &&
  defaultObstacles.all (fun r => !pointInRect p r)

theorem spawn_safe : SafePoint ⟨150, 300⟩ := by
  unfold SafePoint pointInRect defaultObstacles
  decide

theorem hazard_spawn_safe : SafePoint ⟨850, 300⟩ := by
  unfold SafePoint pointInRect defaultObstacles
  decide

def orbRespawnTable : List Vec2 :=
  [⟨200, 300⟩, ⟨260, 300⟩, ⟨320, 300⟩, ⟨380, 300⟩]

theorem orb_respawns_safe : ∀ p ∈ orbRespawnTable, SafePoint p := by
  intro p hp
  simp [orbRespawnTable] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    unfold SafePoint pointInRect defaultObstacles <;> decide

/-- Cardinal movement projection: reject unsafe moves (exact reversibility). -/
inductive CardinalInput | idle | left | right | up | down
deriving DecidableEq, Repr

def opposite : CardinalInput -> CardinalInput
  | .idle => .idle | .left => .right | .right => .left
  | .up => .down | .down => .up

def rawShift (step : Int) (p : Vec2) : CardinalInput -> Vec2
  | .idle => p
  | .left => ⟨p.x - step, p.y⟩
  | .right => ⟨p.x + step, p.y⟩
  | .up => ⟨p.x, p.y - step⟩
  | .down => ⟨p.x, p.y + step⟩

theorem rawShift_opposite (step : Int) (p : Vec2) (i : CardinalInput) :
    rawShift step (rawShift step p i) (opposite i) = p := by
  cases i <;> simp [rawShift, opposite] <;> omega

def movePos (step : Int) (p : Vec2) (i : CardinalInput) : Vec2 :=
  if isSafePoint (rawShift step p i) then rawShift step p i else p

theorem isSafePoint_iff {p : Vec2} : isSafePoint p = true ↔ SafePoint p := by
  unfold isSafePoint SafePoint
  simp [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h, hall⟩; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun r hr => by
      have := hall r hr; simpa using this⟩
  · rintro ⟨a, b, c, d, hall⟩
    exact ⟨⟨a, b, c, d⟩, fun r hr => by simpa using hall r hr⟩

theorem movePos_preserves_safe (step : Int) (p : Vec2) (i : CardinalInput)
    (h : SafePoint p) : SafePoint (movePos step p i) := by
  unfold movePos
  split
  · exact isSafePoint_iff.mp (by assumption)
  · exact h

theorem movePos_reversible (step : Int) (p : Vec2) (i : CardinalInput)
    (h : SafePoint p) :
    movePos step (movePos step p i) (opposite i) = p ∨ movePos step p i = p := by
  unfold movePos
  by_cases hs : isSafePoint (rawShift step p i) = true
  · left
    rw [if_pos hs, rawShift_opposite]
    exact if_pos (isSafePoint_iff.mpr h)
  · right
    exact if_neg hs

#check spawn_safe
#check orb_respawns_safe
#check movePos_preserves_safe
#check movePos_reversible
