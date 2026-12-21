import CppSemantics

/- Phase 27: int64 (`long long`) overflow semantics + printer link.

    Phase 25's `evalCpp` is our own UNBOUNDED model: it computes in
    mathematical `Int` and therefore says nothing about C++ signed
    overflow, which is undefined behaviour. This phase closes that gap
    as far as a Lean model can:

    * `evalCppChecked` models `long long` evaluation honestly: a literal
      or variable outside `[I64_MIN, I64_MAX]`, or an `add`/`mul` whose
      result leaves that range, evaluates to `none`. Signed overflow is
      modelled as failure (UB avoided by rejection), NOT as wraparound.
    * `condLe` mirrors the C++ ternary: the condition operands are
      evaluated, then ONLY the selected branch. Overflow in the
      unselected branch does not poison the result.
    * `NoOverflow` is the matching predicate, with the same laziness.
    * `printCpp` prints a `CppExpr` exactly as `Emitter.emitCpp` prints
      the source `Expr`, and `printCpp_compile` proves the two strings
      are identical for every program. This links the IR semantics to
      the actual emitted string.

    Honest limits (TCB): this is still a model. That a real C++
    compiler parses the emitted string as this expression tree, and
    that its optimisation preserves the value under the no-overflow
    hypothesis, is NOT proved here — the C++ compiler, its parser and
    optimiser, and the OS remain in the trusted computing base.
    Literals outside the int64 range print verbatim and are not valid
    `long long` C++; `evalCppChecked` rejects them (`none`), and only
    programs with a `NoOverflow` proof should be emitted. The one
    in-range literal that cannot be printed naively, INT64_MIN, is
    special-cased in both printers (see `Emitter.emitCpp`).

    IMPORTANT: a `VerifiedProgram` final-bound proof alone does NOT
    imply no intermediate overflow. The final value can be tiny while
    an intermediate `mul` overflows (see
    `final_bound_does_not_imply_noOverflow` below). Emission safety
    needs the `NoOverflow` hypothesis in addition to the final bound. -/

/-- Smallest signed 64-bit integer (`LLONG_MIN`). -/
def I64_MIN : Int := -9223372036854775808

/-- Largest signed 64-bit integer (`LLONG_MAX`). -/
def I64_MAX : Int := 9223372036854775807

/-- `n` is representable as a C++ `long long` (assuming 64-bit). -/
def InI64 (n : Int) : Prop := I64_MIN <= n ∧ n <= I64_MAX

instance (n : Int) : Decidable (InI64 n) := by
  unfold InI64; infer_instance

/-- Checked `long long` evaluation. `none` = out-of-range literal/var
    or signed overflow (UB modelled as rejection, not wraparound).
    `condLe` evaluates the condition, then only the selected branch. -/
def evalCppChecked (env : Env) : CppExpr -> Option Int
  | .lit n => if InI64 n then some n else none
  | .var i => if InI64 (env i) then some (env i) else none
  | .add a b => do
      let x <- evalCppChecked env a
      let y <- evalCppChecked env b
      if InI64 (x + y) then some (x + y) else none
  | .mul a b => do
      let x <- evalCppChecked env a
      let y <- evalCppChecked env b
      if InI64 (x * y) then some (x * y) else none
  | .condLe a b t f => do
      let x <- evalCppChecked env a
      let y <- evalCppChecked env b
      if x <= y then evalCppChecked env t else evalCppChecked env f

/-- No-overflow predicate mirroring `evalCppChecked`, including ternary
    laziness: only the branch selected by the (unbounded) condition
    must be overflow-free. -/
def NoOverflow (env : Env) : CppExpr -> Prop
  | .lit n => InI64 n
  | .var i => InI64 (env i)
  | .add a b =>
      NoOverflow env a ∧ NoOverflow env b ∧
        InI64 (evalCpp env a + evalCpp env b)
  | .mul a b =>
      NoOverflow env a ∧ NoOverflow env b ∧
        InI64 (evalCpp env a * evalCpp env b)
  | .condLe a b t f =>
      NoOverflow env a ∧ NoOverflow env b ∧
        (if evalCpp env a <= evalCpp env b
         then NoOverflow env t else NoOverflow env f)

/-- Combined soundness of checked evaluation: a successful checked
    evaluation agrees with the unbounded model and is in range. -/
theorem checked_some_sound {env : Env} {e : CppExpr} {v : Int}
    (h : evalCppChecked env e = some v) :
    v = evalCpp env e ∧ InI64 v := by
  induction e generalizing v with
  | lit n =>
      simp [evalCppChecked, evalCpp] at h ⊢
      obtain ⟨hr, rfl⟩ := h
      exact ⟨rfl, hr⟩
  | var i =>
      simp [evalCppChecked, evalCpp] at h ⊢
      obtain ⟨hr, rfl⟩ := h
      exact ⟨rfl, hr⟩
  | add a b iha ihb =>
      simp [evalCppChecked] at h
      cases ha : evalCppChecked env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : evalCppChecked env b with
        | none => simp [ha, hb] at h
        | some y =>
          simp [ha, hb] at h
          obtain ⟨hr, rfl⟩ := h
          obtain ⟨h1, -⟩ := iha ha
          obtain ⟨h2, -⟩ := ihb hb
          exact ⟨by simp [evalCpp, h1, h2], hr⟩
  | mul a b iha ihb =>
      simp [evalCppChecked] at h
      cases ha : evalCppChecked env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : evalCppChecked env b with
        | none => simp [ha, hb] at h
        | some y =>
          simp [ha, hb] at h
          obtain ⟨hr, rfl⟩ := h
          obtain ⟨h1, -⟩ := iha ha
          obtain ⟨h2, -⟩ := ihb hb
          exact ⟨by simp [evalCpp, h1, h2], hr⟩
  | condLe a b t f iha ihb iht ihf =>
      simp [evalCppChecked] at h
      cases ha : evalCppChecked env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : evalCppChecked env b with
        | none => simp [ha, hb] at h
        | some y =>
          simp [ha, hb] at h
          obtain ⟨h1, -⟩ := iha ha
          obtain ⟨h2, -⟩ := ihb hb
          by_cases hc : x <= y
          · simp [hc] at h
            obtain ⟨h3, h4⟩ := iht h
            exact ⟨by simp [evalCpp, ← h1, ← h2, hc, h3], h4⟩
          · simp [hc] at h
            obtain ⟨h3, h4⟩ := ihf h
            exact ⟨by simp [evalCpp, ← h1, ← h2, hc, h3], h4⟩

/-- A successful checked evaluation is always in int64 range. -/
theorem checked_some_in_range {env : Env} {e : CppExpr} {v : Int}
    (h : evalCppChecked env e = some v) : InI64 v :=
  (checked_some_sound h).2

/-- A successful checked evaluation equals the unbounded model. -/
theorem checked_some_eq_evalCpp {env : Env} {e : CppExpr} {v : Int}
    (h : evalCppChecked env e = some v) : v = evalCpp env e :=
  (checked_some_sound h).1

/-- Success of checked evaluation implies the `NoOverflow` predicate. -/
theorem noOverflow_of_checked_some {env : Env} {e : CppExpr} {v : Int}
    (h : evalCppChecked env e = some v) : NoOverflow env e := by
  induction e generalizing v with
  | lit n =>
      simp [evalCppChecked, NoOverflow] at h ⊢
      exact h.1
  | var i =>
      simp [evalCppChecked, NoOverflow] at h ⊢
      exact h.1
  | add a b iha ihb =>
      simp [evalCppChecked] at h
      cases ha : evalCppChecked env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : evalCppChecked env b with
        | none => simp [ha, hb] at h
        | some y =>
          simp [ha, hb] at h
          obtain ⟨hr, -⟩ := h
          have hx : x = evalCpp env a := checked_some_eq_evalCpp ha
          have hy : y = evalCpp env b := checked_some_eq_evalCpp hb
          exact ⟨iha ha, ihb hb, by rw [← hx, ← hy]; exact hr⟩
  | mul a b iha ihb =>
      simp [evalCppChecked] at h
      cases ha : evalCppChecked env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : evalCppChecked env b with
        | none => simp [ha, hb] at h
        | some y =>
          simp [ha, hb] at h
          obtain ⟨hr, -⟩ := h
          have hx : x = evalCpp env a := checked_some_eq_evalCpp ha
          have hy : y = evalCpp env b := checked_some_eq_evalCpp hb
          exact ⟨iha ha, ihb hb, by rw [← hx, ← hy]; exact hr⟩
  | condLe a b t f iha ihb iht ihf =>
      simp [evalCppChecked] at h
      cases ha : evalCppChecked env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : evalCppChecked env b with
        | none => simp [ha, hb] at h
        | some y =>
          simp [ha, hb] at h
          have hx : x = evalCpp env a := checked_some_eq_evalCpp ha
          have hy : y = evalCpp env b := checked_some_eq_evalCpp hb
          refine ⟨iha ha, ihb hb, ?_⟩
          by_cases hc : x <= y
          · simp [hc] at h
            have hc' : evalCpp env a <= evalCpp env b := by
              rw [← hx, ← hy]; exact hc
            simp only [hc', ite_true]
            exact iht h
          · simp [hc] at h
            have hc' : ¬ evalCpp env a <= evalCpp env b := by
              rw [← hx, ← hy]; exact hc
            simp only [hc', ite_false]
            exact ihf h

/-- Completeness: under `NoOverflow`, checked evaluation succeeds and
    returns exactly the unbounded value. Together with
    `noOverflow_of_checked_some`, `NoOverflow` characterises success. -/
theorem checked_eq_some_of_noOverflow {env : Env} {e : CppExpr}
    (h : NoOverflow env e) :
    evalCppChecked env e = some (evalCpp env e) := by
  induction e with
  | lit n =>
      simp [evalCppChecked, evalCpp, NoOverflow] at h ⊢
      exact h
  | var i =>
      simp [evalCppChecked, evalCpp, NoOverflow] at h ⊢
      exact h
  | add a b iha ihb =>
      obtain ⟨ha, hb, hsum⟩ : NoOverflow env a ∧ NoOverflow env b ∧
          InI64 (evalCpp env a + evalCpp env b) := h
      simp [evalCppChecked, evalCpp, iha ha, ihb hb, hsum]
  | mul a b iha ihb =>
      obtain ⟨ha, hb, hprod⟩ : NoOverflow env a ∧ NoOverflow env b ∧
          InI64 (evalCpp env a * evalCpp env b) := h
      simp [evalCppChecked, evalCpp, iha ha, ihb hb, hprod]
  | condLe a b t f iha ihb iht ihf =>
      obtain ⟨ha, hb, hbr⟩ : NoOverflow env a ∧ NoOverflow env b ∧
          (if evalCpp env a <= evalCpp env b
           then NoOverflow env t else NoOverflow env f) := h
      by_cases hc : evalCpp env a <= evalCpp env b
      · simp [hc] at hbr
        simp [evalCppChecked, evalCpp, iha ha, ihb hb, hc, iht hbr]
      · simp [hc] at hbr
        simp [evalCppChecked, evalCpp, iha ha, ihb hb, hc, ihf hbr]

/-- End-to-end soundness for compiled DSL programs: if the checked
    `long long` evaluation of the compiled program succeeds, its value
    is exactly the DSL semantics (and hence in int64 range). -/
theorem compile_checked_sound {env : Env} {e : Expr} {v : Int}
    (h : evalCppChecked env (compile e) = some v) :
    v = eval env e ∧ InI64 v := by
  obtain ⟨h1, h2⟩ := checked_some_sound h
  rw [compile_semantics] at h1
  exact ⟨h1, h2⟩

/-- The synthesized bounded clamp never overflows, provided the bounds
    and the input are themselves in int64 range: it contains no
    arithmetic at all, only comparisons and selections among
    `lo`, `hi` and `env 0`. So its checked compiled evaluation
    succeeds, equals the DSL value, and lies in `[lo, hi]`. -/
theorem synthesizeBounded_checked_compile {lo hi : Int} {env : Env}
    (hlo : InI64 lo) (hhi : InI64 hi) (hx : InI64 (env 0))
    (h : lo <= hi) :
    ∃ v, evalCppChecked env (compile (synthesizeBounded lo hi)) = some v ∧
      v = eval env (synthesizeBounded lo hi) ∧ lo <= v ∧ v <= hi := by
  have hno : NoOverflow env (compile (synthesizeBounded lo hi)) := by
    simp only [synthesizeBounded, compile, NoOverflow, evalCpp]
    refine ⟨hx, hlo, ?_⟩
    by_cases hc : env 0 <= lo
    · simp [hc, hlo]
    · simp only [hc, ite_false]
      refine ⟨hhi, hx, ?_⟩
      by_cases hc2 : hi <= env 0
      · simp [hc2, hhi]
      · simp [hc2, hx]
  refine ⟨eval env (synthesizeBounded lo hi), ?_, rfl, ?_, ?_⟩
  · rw [checked_eq_some_of_noOverflow hno, compile_semantics]
  · exact (synthesized_rule_safe lo hi h env).1
  · exact (synthesized_rule_safe lo hi h env).2

/-- Counterexample showing a final-bound proof is NOT enough: this
    program is a `VerifiedProgram 0 0` (its unbounded value is always
    0), yet both intermediate multiplications overflow int64, so
    checked evaluation fails. Emission needs `NoOverflow` on top of
    the final bound. -/
theorem final_bound_does_not_imply_noOverflow :
    ∃ vp : VerifiedProgram 0 0,
      ∀ env : Env, evalCppChecked env (compile vp.program) = none := by
  refine ⟨⟨.add (.mul (.lit I64_MAX) (.lit 2))
                (.mul (.lit I64_MAX) (.lit (-2))), ?_⟩, ?_⟩
  · intro env
    simp [eval, I64_MAX]
  · intro env
    rfl

/-- Ternary laziness, concretely: overflow in the unselected branch
    does not poison the result, exactly as in C++. -/
theorem condLe_unselected_overflow_ignored (env : Env) :
    evalCppChecked env
      (.condLe (.lit 0) (.lit 0) (.lit 42)
        (.mul (.lit I64_MAX) (.lit 2))) = some 42 := rfl

/-- Signed overflow is rejected, not wrapped: `I64_MAX + 1` is `none`,
    where wraparound semantics would have produced `I64_MIN`. -/
theorem add_overflow_rejected (env : Env) :
    evalCppChecked env (.add (.lit I64_MAX) (.lit 1)) = none := rfl

/-! ## Printer link: IR to the actual emitted string -/

/-- Print a `CppExpr` exactly as `Emitter.emitCpp` prints the source
    `Expr`, including the INT64_MIN special case. -/
def printCpp : CppExpr -> String
  | .lit n =>
      if n = -9223372036854775808 then "(-9223372036854775807LL - 1LL)"
      else "(" ++ toString n ++ "LL)"
  | .var i => "x" ++ toString i
  | .add a b => "(" ++ printCpp a ++ " + " ++ printCpp b ++ ")"
  | .mul a b => "(" ++ printCpp a ++ " * " ++ printCpp b ++ ")"
  | .condLe a b t f =>
      "((" ++ printCpp a ++ " <= " ++ printCpp b ++ ") ? " ++
        printCpp t ++ " : " ++ printCpp f ++ ")"

/-- The printed IR is byte-for-byte the emitted C++ string, for every
    program. This links the semantics above to the actual text handed
    to the C++ compiler; how that compiler parses and optimises the
    text remains trusted (TCB), as documented in the file header. -/
theorem printCpp_compile (e : Expr) :
    printCpp (compile e) = emitCpp e := by
  induction e with
  | lit n => rfl
  | var i => rfl
  | add a b iha ihb => simp [compile, printCpp, emitCpp, iha, ihb]
  | mul a b iha ihb => simp [compile, printCpp, emitCpp, iha, ihb]
  | condLe a b t f iha ihb iht ihf =>
      simp [compile, printCpp, emitCpp, iha, ihb, iht, ihf]

/-- The INT64_MIN literal prints in the overflow-free form. -/
theorem printCpp_int64_min :
    printCpp (.lit I64_MIN) = "(-9223372036854775807LL - 1LL)" := rfl

/-! ## Backwards-compatible aliases for the earlier Phase 27 draft
    that briefly lived at the end of `CppSemantics.lean`. -/

abbrev inI64 (n : Int) : Prop := InI64 n
abbrev evalCpp64 (env : Env) (e : CppExpr) : Option Int :=
  evalCppChecked env e

theorem evalCpp64_sound {env : Env} {e : CppExpr} {v : Int}
    (h : evalCpp64 env e = some v) : evalCpp env e = v ∧ inI64 v := by
  obtain ⟨h1, h2⟩ := checked_some_sound h
  exact ⟨h1.symm, h2⟩

theorem compile64_sound {env : Env} {e : Expr} {v : Int}
    (h : evalCpp64 env (compile e) = some v) : eval env e = v ∧ inI64 v := by
  obtain ⟨h1, h2⟩ := compile_checked_sound h
  exact ⟨h1.symm, h2⟩

#check checked_some_in_range
#check checked_some_eq_evalCpp
#check noOverflow_of_checked_some
#check checked_eq_some_of_noOverflow
#check compile_checked_sound
#check synthesizeBounded_checked_compile
#check printCpp_compile
