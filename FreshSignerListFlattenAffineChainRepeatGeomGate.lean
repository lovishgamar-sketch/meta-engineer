import FreshSignerListFlattenAffineChainRepeatNestGate

/-! Phase 307: Fresh-signer list flatten affine chain
repeat-geom gate — Phase 306 closed the repeat shift with
the geometric sum `freshGeom s n` and showed nesting
multiplies repeat counts. Phase 307 characterises that sum
itself: it is positive exactly at positive counts
(`freshGeom_pos_iff`), monotone in both the scale and the
count (`freshGeom_mono_scale`, `freshGeom_mono_count`),
trapped between `n` and `n * s ^ n` whenever `1 ≤ s`
(`le_freshGeom`, `freshGeom_le`), and it factorises over
multiplied counts:
`freshGeom s (m * n) = freshGeom s m * freshGeom (s ^ m) n`
(`freshGeom_mul`). So the shift of `m * n` flat repeats
factorises through either grouping
(`freshChainShift_repeat_mul`), and for scale at least 1
the accumulated shift is trapped between linear growth
`K * n` and `K * (n * s ^ n)`
(`freshChainShift_repeat_bounds`): repeats can amplify a
shift, but never below the linear floor and never past
the stated ceiling.

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_repeat_geom_concrete`):
the factorisation certifies only the total geometric sum —
`freshGeom 6 6 = 9331` is the same number however the six
repeats are grouped, so grouping still certifies nothing
new. Exact seat arithmetic only: ids are deterministic
from the certificate, so a common id is a shared seat, not
a shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. -/

/-- The geometric sum is positive exactly at positive
    counts, for every scale including 0: the `s ^ 0 = 1`
    term is always present once the count is positive. -/
theorem freshGeom_pos_iff (s n : Nat) :
    0 < freshGeom s n ↔ 0 < n := by
  constructor
  · intro h
    cases n with
    | zero => simp [freshGeom] at h
    | succ n => omega
  · intro h
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp [freshGeom]
      | succ n =>
        have hpos : 0 < freshGeom s (n + 1) := ih (by omega)
        show 0 < s ^ (n + 1) + freshGeom s (n + 1)
        omega

/-- A larger scale never shrinks the geometric sum. -/
theorem freshGeom_mono_scale {a b : Nat} (h : a ≤ b)
    (n : Nat) : freshGeom a n ≤ freshGeom b n := by
  induction n with
  | zero => simp [freshGeom]
  | succ n ih =>
    show a ^ n + freshGeom a n ≤ b ^ n + freshGeom b n
    exact Nat.add_le_add (Nat.pow_le_pow_left h n) ih

/-- More repeats never shrink the geometric sum. -/
theorem freshGeom_mono_count (s : Nat) {m n : Nat}
    (h : m ≤ n) : freshGeom s m ≤ freshGeom s n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [freshGeom_add]
  omega

/-- Linear floor: at scale at least 1 every term is at
    least 1, so the sum is at least the count. -/
theorem le_freshGeom {s : Nat} (hs : 1 ≤ s) (n : Nat) :
    n ≤ freshGeom s n := by
  induction n with
  | zero => simp [freshGeom]
  | succ n ih =>
    show n + 1 ≤ s ^ n + freshGeom s n
    have hp : 1 ≤ s ^ n := Nat.one_le_pow n s hs
    omega

/-- Ceiling: at scale at least 1 no term exceeds `s ^ n`,
    so the sum is at most `n * s ^ n`. -/
theorem freshGeom_le {s : Nat} (hs : 1 ≤ s) (n : Nat) :
    freshGeom s n ≤ n * s ^ n := by
  induction n with
  | zero => simp [freshGeom]
  | succ n ih =>
    show s ^ n + freshGeom s n ≤ (n + 1) * s ^ (n + 1)
    have h1 : s ^ n + freshGeom s n ≤ s ^ n + n * s ^ n :=
      Nat.add_le_add_left ih _
    have h2 : s ^ n + n * s ^ n = (n + 1) * s ^ n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have h3 : (n + 1) * s ^ n ≤ (n + 1) * s ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by omega))
    omega

/-- The geometric sum factorises over multiplied counts:
    blocks of `m` repeats, each block scaled by `s ^ m`. -/
theorem freshGeom_mul (s m n : Nat) :
    freshGeom s (m * n)
      = freshGeom s m * freshGeom (s ^ m) n := by
  induction n with
  | zero => simp [freshGeom]
  | succ n ih =>
    rw [Nat.mul_succ, freshGeom_add, ih]
    show freshGeom s m * freshGeom (s ^ m) n
        + s ^ (m * n) * freshGeom s m
      = freshGeom s m * ((s ^ m) ^ n + freshGeom (s ^ m) n)
    rw [← Nat.pow_mul, Nat.left_distrib,
      Nat.mul_comm (freshGeom s m) (s ^ (m * n)),
      Nat.add_comm]

/-- Shift of `m * n` flat repeats factorises through the
    block grouping, matching Phase 306's nested shift. -/
theorem freshChainShift_repeat_mul (m n : Nat)
    (cs : List (Nat × Nat)) :
    freshChainShift (freshRepeatChain (m * n) cs)
      = freshChainShift cs
        * (freshGeom (freshChainScale cs) m
          * freshGeom ((freshChainScale cs) ^ m) n) := by
  rw [freshChainShift_repeat, freshGeom_mul]

/-- At scale at least 1 the accumulated repeat shift is
    trapped between the linear floor and the ceiling:
    amplification is real but bounded exactly. -/
theorem freshChainShift_repeat_bounds {cs : List (Nat × Nat)}
    (hs : 1 ≤ freshChainScale cs) (n : Nat) :
    freshChainShift cs * n
        ≤ freshChainShift (freshRepeatChain n cs)
      ∧ freshChainShift (freshRepeatChain n cs)
        ≤ freshChainShift cs * (n * (freshChainScale cs) ^ n) := by
  rw [freshChainShift_repeat]
  exact ⟨Nat.mul_le_mul_left _ (le_freshGeom hs n),
    Nat.mul_le_mul_left _ (freshGeom_le hs n)⟩

/-- Honest limits, concretely: `freshGeom 6 6 = 9331`
    factorises as `7 * 1333` through blocks of two, the
    six-repeat shift of the (2,10), (3,100) chain is
    `130 * 9331 = 1213030`, trapped between `130 * 6` and
    `130 * (6 * 6 ^ 6)`, and monotonicity holds on the
    nose. Grouping certifies nothing new. -/
theorem
    fresh_signer_list_flatten_affine_chain_repeat_geom_concrete :
    freshGeom 6 6 = 9331
    ∧ freshGeom 6 (2 * 3)
      = freshGeom 6 2 * freshGeom (6 ^ 2) 3
    ∧ freshGeom 6 2 = 7 ∧ freshGeom (6 ^ 2) 3 = 1333
    ∧ freshChainShift
        (freshRepeatChain 6 [(2, 10), (3, 100)]) = 1213030
    ∧ 130 * 6 ≤ 1213030
    ∧ 1213030 ≤ 130 * (6 * 6 ^ 6)
    ∧ freshGeom 5 4 ≤ freshGeom 6 4
    ∧ freshGeom 6 3 ≤ freshGeom 6 6
    ∧ (0 < freshGeom 0 3) ∧ ¬ (0 < freshGeom 6 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide,
    freshGeom_mono_scale (by omega) 4,
    freshGeom_mono_count 6 (by omega),
    (freshGeom_pos_iff 0 3).mpr (by omega),
    by simp [freshGeom]⟩

#print axioms freshGeom_pos_iff
#print axioms freshGeom_mono_scale
#print axioms freshGeom_mono_count
#print axioms le_freshGeom
#print axioms freshGeom_le
#print axioms freshGeom_mul
#print axioms freshChainShift_repeat_mul
#print axioms freshChainShift_repeat_bounds
#print axioms
  fresh_signer_list_flatten_affine_chain_repeat_geom_concrete
