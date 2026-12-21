import EngineLoop
import DSL
import Emitter
import GameKernel
import WorldKernel
import Arena2D

def demoProposals : List MutationProposal :=
  [ dslProposal 1 "safe dsl change"
  , { ruleId := 99, description := "unsafe attempt", candidate := Action.unsafeOp }
  , { ruleId := 2, description := "emit hello", candidate := Action.emit "hello" }
  , dslProposal 3 "another safe change" ]

def initialState : LoopState :=
  { version := 1, constitution := sampleConstitution, history := [], rejected := [] }

-- DSL demo appended in main2 below
def dslDemo : IO Unit := do
  let raw : Expr := .add (.mul (.lit 1) (.var 0)) (.add (.lit 2) (.lit 3))
  let env : Env := fun _ => 10
  IO.println "--- DSL Phase 4 Demo ---"
  IO.println s!"Raw program eval (x=10): {eval env raw}"
  IO.println s!"Optimized eval (x=10): {eval env (optimize raw)}"
  IO.println s!"Optimized form: {repr (optimize raw)}"
  let clampRule := synthesizeBounded 0 100
  for x in ([-50, 42, 250] : List Int) do
    IO.println s!"synthesizeBounded[0,100] input {x} -> {eval (fun _ => x) clampRule}"

def main : IO Unit := do
  IO.println "=== Meta Engine Loop Demo ==="
  let mut s := initialState
  for p in demoProposals do
    let before := s.version
    s := step s p
    if s.version > before then
      IO.println s!"APPLIED  {p.description} -> version {s.version}"
    else
      IO.println s!"REJECTED {p.description} (rule violation)"
  IO.println s!"Final version: {s.version}"
  IO.println s!"Applied history: {s.history.length} mutations"
  IO.println s!"Rejected log: {s.rejected.length} proposals"
  IO.println "--- Constitution toggle: noUnsafeRule OFF ---"
  let permissive : LoopState :=
    { version := s.version, constitution := permissiveConstitution,
      history := [], rejected := [] }
  let s2 := step permissive
    { ruleId := 99, description := "unsafe now allowed", candidate := Action.unsafeOp }
  IO.println s!"Toggle result version: {s2.version}, applied: {s2.history.length}"
  IO.println "loop_preserves_safety: proved for ANY proposal list"
  dslDemo
  let vp := verifiedBounded 0 100 (by omega)
  let cpp := emitVerifiedFunction vp "bounded_rule"
  IO.FS.writeFile "generated_kernel.cpp" cpp
  IO.println "Wrote generated_kernel.cpp (Lean-verified bounded rule)"
  IO.FS.writeFile "generated_game_kernel.cpp" (emitGameKernelCpp verifiedGameKernel)
  IO.println "Wrote generated_game_kernel.cpp (verified game kernel)"
  IO.FS.writeFile "play_game.cpp" (emitInteractiveWrapper verifiedGameKernel)
  IO.println "Wrote play_game.cpp (unverified shell, verified core)"
  IO.FS.writeFile "generated_world_kernel.cpp" (emitWorldKernelCpp verifiedWorldKernel)
  IO.FS.writeFile "play_world.cpp" (emitPlayWorldCpp verifiedWorldKernel)
  IO.println "Wrote generated_world_kernel.cpp + play_world.cpp"
  IO.FS.writeFile "export_trace.cpp" (emitExportTraceCpp verifiedWorldKernel)
  IO.println "Wrote export_trace.cpp"
  IO.FS.writeFile "world_worker.cpp" (emitWorldWorkerCpp verifiedWorldKernel)
  IO.println "Wrote world_worker.cpp"
  IO.FS.writeFile "arena2d_worker.cpp" (emitArena2DWorkerCpp verifiedArena2D)
  IO.println "Wrote arena2d_worker.cpp"

