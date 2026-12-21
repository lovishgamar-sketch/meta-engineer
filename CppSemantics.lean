import Emitter

/-- Phase 25: C++ expression semantics + emitter semantic preservation.
    CppExpr mirrors emitted C++: literals, vars, +, *, <= ? : .
    evalCpp is C++ long long semantics under no-overflow (bounded inputs). -/
inductive CppExpr where
  | lit (n : Int)
  | var (i : Nat)
  | add (a b : CppExpr)
  | mul (a b : CppExpr)
  | condLe (a b t f : CppExpr)
deriving DecidableEq, Repr

def evalCpp (env : Env) : CppExpr -> Int
  | .lit n => n
  | .var i => env i
  | .add a b => evalCpp env a + evalCpp env b
  | .mul a b => evalCpp env a * evalCpp env b
  | .condLe a b t f =>
      if evalCpp env a <= evalCpp env b then evalCpp env t else evalCpp env f

/-- Compilation from DSL to C++ IR: exactly what emitCpp prints. -/
def compile : Expr -> CppExpr
  | .lit n => .lit n
  | .var i => .var i
  | .add a b => .add (compile a) (compile b)
  | .mul a b => .mul (compile a) (compile b)
  | .condLe a b t f => .condLe (compile a) (compile b) (compile t) (compile f)

theorem compile_semantics (env : Env) (e : Expr) :
    evalCpp env (compile e) = eval env e := by
  induction e with
  | lit n => rfl
  | var i => rfl
  | add a b iha ihb => simp [compile, evalCpp, eval, iha, ihb]
  | mul a b iha ihb => simp [compile, evalCpp, eval, iha, ihb]
  | condLe a b t f iha ihb iht ihf =>
      simp [compile, evalCpp, eval, iha, ihb, iht, ihf]

theorem optimize_compile_semantics (env : Env) (e : Expr) :
    evalCpp env (compile (optimize e)) = eval env e := by
  rw [compile_semantics, optimize_sound]

theorem verified_program_cpp_safe {lo hi : Int} (vp : VerifiedProgram lo hi)
    (env : Env) :
    lo <= evalCpp env (compile vp.program) ∧
    evalCpp env (compile vp.program) <= hi := by
  rw [compile_semantics]
  exact vp.safe env

#check compile_semantics
#check verified_program_cpp_safe
