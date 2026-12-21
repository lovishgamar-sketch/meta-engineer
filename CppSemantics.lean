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

/-- Phase 27: int64 overflow semantics. evalCpp64 fails (none) on overflow,
    modelling C++ UB avoidance: gate rejects programs that can overflow. -/
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807
def inI64 (n : Int) : Prop := I64_MIN <= n ∧ n <= I64_MAX
instance (n : Int) : Decidable (inI64 n) := by
  unfold inI64; infer_instance

def evalCpp64 (env : Env) : CppExpr -> Option Int
  | .lit n => if inI64 n then some n else none
  | .var i => if inI64 (env i) then some (env i) else none
  | .add a b => do
      let x <- evalCpp64 env a
      let y <- evalCpp64 env b
      if inI64 (x + y) then some (x + y) else none
  | .mul a b => do
      let x <- evalCpp64 env a
      let y <- evalCpp64 env b
      if inI64 (x * y) then some (x * y) else none
  | .condLe a b t f => do
      let x <- evalCpp64 env a
      let y <- evalCpp64 env b
      if x <= y then evalCpp64 env t else evalCpp64 env f

theorem evalCpp64_sound {env : Env} {e : CppExpr} {v : Int}
    (h : evalCpp64 env e = some v) : evalCpp env e = v ∧ inI64 v := by
  induction e generalizing v with
  | lit n =>
      simp [evalCpp64, evalCpp] at h
      obtain ⟨h1, h2⟩ := h; subst h2; exact ⟨rfl, h1⟩
  | var i =>
      simp [evalCpp64, evalCpp] at h
      obtain ⟨h1, h2⟩ := h; subst h2; exact ⟨rfl, h1⟩
  | add a b iha ihb =>
      simp [evalCpp64] at h
      cases ha : evalCpp64 env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : evalCpp64 env b with
        | none => simp [ha, hb] at h
        | some y =>
          simp [ha, hb] at h
          obtain ⟨h0, h⟩ := h; subst h
          obtain ⟨h1, -⟩ := iha ha
          obtain ⟨h2, -⟩ := ihb hb
          exact ⟨by simp [evalCpp, h1, h2], h0⟩
  | mul a b iha ihb =>
      simp [evalCpp64] at h
      cases ha : evalCpp64 env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : evalCpp64 env b with
        | none => simp [ha, hb] at h
        | some y =>
          simp [ha, hb] at h
          obtain ⟨h0, h⟩ := h; subst h
          obtain ⟨h1, -⟩ := iha ha
          obtain ⟨h2, -⟩ := ihb hb
          exact ⟨by simp [evalCpp, h1, h2], h0⟩
  | condLe a b t f iha ihb iht ihf =>
      simp [evalCpp64] at h
      cases ha : evalCpp64 env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : evalCpp64 env b with
        | none => simp [ha, hb] at h
        | some y =>
          simp [ha, hb] at h
          obtain ⟨h1, -⟩ := iha ha
          obtain ⟨h2, -⟩ := ihb hb
          by_cases hc : x <= y
          · simp [hc] at h
            obtain ⟨h3, h4⟩ := iht h
            exact ⟨by simp [evalCpp, h1, h2, hc, h3], h4⟩
          · simp [hc] at h
            obtain ⟨h3, h4⟩ := ihf h
            exact ⟨by simp [evalCpp, h1, h2, hc, h3], h4⟩

theorem compile64_sound {env : Env} {e : Expr} {v : Int}
    (h : evalCpp64 env (compile e) = some v) : eval env e = v ∧ inI64 v := by
  obtain ⟨h1, h2⟩ := evalCpp64_sound h
  rw [compile_semantics] at h1
  exact ⟨h1, h2⟩

#check evalCpp64_sound
#check compile64_sound
