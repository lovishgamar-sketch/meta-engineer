import DSL

/-- Phase 18: parameterised bounded arithmetic (Gemini-reviewed design). -/
structure BoundedInt (lo hi : Int) where
  val : Int
  lo_le : lo <= val
  le_hi : val <= hi

def clampTo (lo hi x : Int) : Int := eval (fun _ => x) (synthesizeBounded lo hi)

theorem clampTo_bounds {lo hi x : Int} (h : lo <= hi) :
    lo <= clampTo lo hi x ∧ clampTo lo hi x <= hi :=
  synthesized_rule_safe lo hi h (fun _ => x)

def addClamp {lo hi : Int} (h : lo <= hi) (a b : BoundedInt lo hi) :
    BoundedInt lo hi where
  val := clampTo lo hi (a.val + b.val)
  lo_le := (clampTo_bounds h).1
  le_hi := (clampTo_bounds h).2

theorem addClamp_in_bounds {lo hi : Int} (h : lo <= hi)
    (a b : BoundedInt lo hi) :
    lo <= (addClamp h a b).val ∧ (addClamp h a b).val <= hi :=
  ⟨(addClamp h a b).lo_le, (addClamp h a b).le_hi⟩

/-- Q8.8 fixed-point multiply: (a*b)/256 with truncation toward zero. -/
def mulScale (a b : Int) : Int := Int.tdiv (a * b) 256

theorem mulScale_no_i64_overflow {a b : Int}
    (ha : -8388608 <= a ∧ a <= 8388608)
    (hb : -8388608 <= b ∧ b <= 8388608) :
    -9223372036854775808 < a * b ∧ a * b < 9223372036854775807 := by
  have h := Int.mul_le_mul_of_natAbs_le (x := a) (y := b)
    (s := 8388608) (t := 8388608) (by omega) (by omega)
  have h2 := Int.mul_le_mul_of_natAbs_le (x := -a) (y := b)
    (s := 8388608) (t := 8388608) (by omega) (by omega)
  simp [Int.neg_mul] at h2
  omega

def distSq (x1 y1 x2 y2 : Int) : Int :=
  (x2 - x1) * (x2 - x1) + (y2 - y1) * (y2 - y1)

theorem distSq_safe {x1 y1 x2 y2 : Int}
    (h1 : -1000000 <= x1 ∧ x1 <= 1000000)
    (h2 : -1000000 <= x2 ∧ x2 <= 1000000)
    (h3 : -1000000 <= y1 ∧ y1 <= 1000000)
    (h4 : -1000000 <= y2 ∧ y2 <= 1000000) :
    0 <= distSq x1 y1 x2 y2 ∧ distSq x1 y1 x2 y2 < 9223372036854775807 := by
  have hx := Int.mul_le_mul_of_natAbs_le (x := x2 - x1) (y := x2 - x1)
    (s := 2000000) (t := 2000000) (by omega) (by omega)
  have hy := Int.mul_le_mul_of_natAbs_le (x := y2 - y1) (y := y2 - y1)
    (s := 2000000) (t := 2000000) (by omega) (by omega)
  have hxp : 0 <= (x2 - x1) * (x2 - x1) := by rw [← Int.natAbs_mul_self']; exact Int.natCast_nonneg _
  have hyp : 0 <= (y2 - y1) * (y2 - y1) := by rw [← Int.natAbs_mul_self']; exact Int.natCast_nonneg _
  unfold distSq
  omega

#check addClamp_in_bounds
#check mulScale_no_i64_overflow
#check distSq_safe
