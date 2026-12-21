/-- Internal DSL: integer arithmetic, variables, conditionals. -/
inductive Expr where
  | lit (n : Int)
  | var (i : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  | condLe (a b t f : Expr)  -- if a <= b then t else f
deriving DecidableEq, Repr

abbrev Env := Nat -> Int

/-- Deterministic semantics. -/
def eval (env : Env) : Expr -> Int
  | .lit n => n
  | .var i => env i
  | .add a b => eval env a + eval env b
  | .mul a b => eval env a * eval env b
  | .condLe a b t f => if eval env a <= eval env b then eval env t else eval env f

/-- Smart constructors: constant folding + identities. -/
def addOpt (a b : Expr) : Expr :=
  if a = .lit 0 then b
  else if b = .lit 0 then a
  else match a, b with
    | .lit x, .lit y => .lit (x + y)
    | _, _ => .add a b

def mulOpt (a b : Expr) : Expr :=
  if a = .lit 0 then .lit 0
  else if b = .lit 0 then .lit 0
  else if a = .lit 1 then b
  else if b = .lit 1 then a
  else match a, b with
    | .lit x, .lit y => .lit (x * y)
    | _, _ => .mul a b

theorem addOpt_sound (env : Env) (a b : Expr) :
    eval env (addOpt a b) = eval env a + eval env b := by
  unfold addOpt
  by_cases h1 : a = .lit 0
  · simp [h1, eval]
  · by_cases h2 : b = .lit 0
    · simp [h1, h2, eval]
    · simp [h1, h2]
      cases a <;> cases b <;> simp [eval] at *

theorem mulOpt_sound (env : Env) (a b : Expr) :
    eval env (mulOpt a b) = eval env a * eval env b := by
  unfold mulOpt
  by_cases h1 : a = .lit 0
  · simp [h1, eval]
  · by_cases h2 : b = .lit 0
    · simp [h1, h2, eval]
    · by_cases h3 : a = .lit 1
      · simp [h2, h3, eval]
      · by_cases h4 : b = .lit 1
        · simp [h1, h3, h4, eval]
        · simp [h1, h2, h3, h4]
          cases a <;> cases b <;> simp [eval] at *

/-- Optimizer: recursive simplification. -/
def optimize : Expr -> Expr
  | .lit n => .lit n
  | .var i => .var i
  | .add a b => addOpt (optimize a) (optimize b)
  | .mul a b => mulOpt (optimize a) (optimize b)
  | .condLe a b t f =>
      .condLe (optimize a) (optimize b) (optimize t) (optimize f)

/-- Self-optimization can never introduce a bug. -/
theorem optimize_sound (env : Env) (e : Expr) :
    eval env (optimize e) = eval env e := by
  induction e with
  | lit n => rfl
  | var i => rfl
  | add a b iha ihb =>
      simp [optimize, addOpt_sound, iha, ihb, eval]
  | mul a b iha ihb =>
      simp [optimize, mulOpt_sound, iha, ihb, eval]
  | condLe a b t f iha ihb iht ihf =>
      simp [optimize, eval, iha, ihb, iht, ihf]

/-- Synthesizer: bounded clamp rule, output always in [lo, hi]. -/
def synthesizeBounded (lo hi : Int) : Expr :=
  .condLe (.var 0) (.lit lo) (.lit lo)
    (.condLe (.lit hi) (.var 0) (.lit hi) (.var 0))

/-- Any synthesized bounded rule stays in bounds for ALL inputs. -/
theorem synthesized_rule_safe (lo hi : Int) (h : lo <= hi) (env : Env) :
    lo <= eval env (synthesizeBounded lo hi) ∧
    eval env (synthesizeBounded lo hi) <= hi := by
  simp only [synthesizeBounded, eval]
  by_cases h1 : env 0 <= lo
  · simp [h1, h]
  · by_cases h2 : hi <= env 0
    · simp [h1, h2, h]
    · simp [h1, h2]
      omega

#check optimize_sound
#check synthesized_rule_safe
