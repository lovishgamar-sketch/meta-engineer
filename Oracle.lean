import Arena2D
import Protocol

/-- Phase 15: Lean reference oracle. Same stepFullArena the proofs cover.
    stdin: "<pax> <pay> <hax> <hay>" or "reset"
    stdout: canonical pipe state, one line per tick. -/
def initState : FullArenaState where
  arena := { player := { pos := ⟨150, 300⟩, vel := ⟨0, 0⟩, hp := 100 },
             hazard := { pos := ⟨850, 300⟩, vel := ⟨0, 0⟩, hp := 100 } }
  score := 0
  orbPos := ⟨200, 300⟩
  orbActive := true
  status := .playing

def statusCode : GameStatus -> Int
  | .playing => 0
  | .won => 1
  | .gameOver => 2

def canonical (tick : Int) (s : FullArenaState) : String :=
  let p := s.arena.player
  let h := s.arena.hazard
  s!"{tick}|{p.pos.x}|{p.pos.y}|{p.vel.x}|{p.vel.y}|{p.hp}|{h.pos.x}|{h.pos.y}|{h.vel.x}|{h.vel.y}|{h.hp}|{s.score}|{s.orbPos.x}|{s.orbPos.y}|{statusCode s.status}"

partial def loop (s : FullArenaState) (tick : Int) : IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return
  let line := if line.endsWith "\n" then String.ofList line.toList.dropLast else line
  match decodeFrame line with
  | none =>
      IO.println s!"ERR|2|{tick}"
      (← IO.getStdout).flush
      loop s tick
  | some .reset =>
      IO.println (canonical 0 initState)
      (← IO.getStdout).flush
      loop initState 0
  | some (.step a b c d) =>
      let s' := stepFullArena s a b c d
      let tick' := if s.status != .playing then tick else tick + 1
      IO.println (canonical tick' s')
      (← IO.getStdout).flush
      loop s' tick'

def main : IO Unit := loop initState 0
