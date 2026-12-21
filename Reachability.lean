import Arena2D

/-- Phase 17: constructive reachability witnesses (no native_decide). -/
def initFullState : FullArenaState where
  arena := { player := { pos := ⟨150, 300⟩, vel := ⟨0, 0⟩, hp := 100 },
             hazard := { pos := ⟨850, 300⟩, vel := ⟨0, 0⟩, hp := 100 } }
  score := 0
  orbPos := ⟨200, 300⟩
  orbActive := true
  status := .playing

def runFull : FullArenaState -> List (Int × Int × Int × Int) -> FullArenaState
  | s, [] => s
  | s, (a, b, c, d) :: rest => runFull (stepFullArena s a b c d) rest

def winWitness : List (Int × Int × Int × Int) :=
  List.replicate 6 (10, 0, 0, 0)

theorem won_reachable :
    (runFull initFullState winWitness).status = .won := by decide

def gameOverWitness : List (Int × Int × Int × Int) :=
  [(0,-10,0,0),(0,-10,0,0),(0,-10,0,0),(0,-10,0,0),
   (10,10,0,0),(10,10,0,0),(10,10,0,0),(10,10,0,0),
   (10,10,0,0),(10,10,0,0),(10,10,0,0),(10,10,0,0),
   (10,-10,0,0),(-10,-10,0,0),(-10,-10,0,0),(-10,-10,0,0),
   (-10,-10,0,0),(10,10,0,0),(10,10,0,0),(10,10,0,0),
   (10,-10,0,0),(10,0,0,0),(10,0,0,0),(10,10,0,0),
   (10,10,0,0),(10,10,0,0),(10,10,0,0),(-10,-10,0,0),
   (10,-10,0,0),(10,-10,0,0),(10,-10,0,0),(10,-10,0,0),
   (10,-10,0,0),(10,-10,0,0),(10,10,0,0),(0,10,0,0),
   (10,10,0,0),(10,10,0,0),(10,10,0,0),(10,-10,0,0),
   (10,-10,0,0),(10,-10,0,0)]

set_option maxRecDepth 10000 in
theorem gameOver_reachable :
    (runFull initFullState gameOverWitness).status = .gameOver := rfl

#check won_reachable
#check gameOver_reachable
