import FreshSignerListFlattenAffineChainRepeatGeomInjectiveGate

/-! Phase 309: Fresh-signer list flatten affine chain
repeat-geom-scale gate — Phase 308 recovered the repeat
count from the geometric sum. Phase 309 recovers the
scale. Two repeats already identify it exactly,
`freshGeom s 2 = 1 + s` (`freshGeom_two`), and at any
count at least 2 the sum is strictly increasing in the
scale (`freshGeom_lt_of_scale_lt`), so equal sums at a
fixed count at least 2 force equal scales
(`freshGeom_injective_scale`). With a common positive
base shift and a common count at least 2, equal
accumulated shifts therefore force equal chain scales
(`freshChainShift_repeat_scale_injective`). Modulo
characterisations pin the sum down further: a nonempty
sum is `1` modulo its own scale
(`freshGeom_mod_scale`), and at scale `t + 1` the sum is
the count plus a multiple of `t`
(`freshGeom_succ_scale_eq_count_add_mul`), so it is
congruent to the count modulo `scale - 1`.

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_repeat_geom_scale_concrete`):
at count 1 every scale gives sum 1, so no scale is
recoverable there, and at count 0 every scale gives 0;
while at count 3 the sum 43 forces scale 6, and
`freshGeom 6 6 = 9331 = 6 + 5 * 1865`. Recoverability
is a property of the arithmetic, not evidence about who
signed. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. -/

/-- Two repeats identify the scale exactly. -/
theorem freshGeom_two (s : Nat) :
    freshGeom s 2 = 1 + s := by
  rw [freshGeom_succ_head]
  show 1 + s * freshGeom s 1 = 1 + s
  simp [freshGeom]

/-- At any count at least 2, a larger scale gives a
    strictly larger geometric sum. -/
theorem freshGeom_lt_of_scale_lt {s t n : Nat}
    (h : s < t) (hn : 2 ≤ n) :
    freshGeom s n < freshGeom t n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hn
  induction k with
  | zero =>
    rw [freshGeom_two, freshGeom_two]
    omega
  | succ k ih =>
    have hpos : 0 < freshGeom s (2 + k) :=
      (freshGeom_pos_iff s (2 + k)).mpr (by omega)
    have h1 : s * freshGeom s (2 + k)
        < t * freshGeom s (2 + k) :=
      Nat.mul_lt_mul_of_pos_right h hpos
    have h2 : t * freshGeom s (2 + k)
        < t * freshGeom t (2 + k) :=
      Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by omega)
    have e1 : freshGeom s (2 + (k + 1))
        = 1 + s * freshGeom s (2 + k) := by
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega,
        freshGeom_succ_head]
    have e2 : freshGeom t (2 + (k + 1))
        = 1 + t * freshGeom t (2 + k) := by
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega,
        freshGeom_succ_head]
    rw [e1, e2]
    omega

/-- At a fixed count at least 2 the scale is recoverable
    from the geometric sum: equal sums, equal scales. -/
theorem freshGeom_injective_scale {s t n : Nat}
    (hn : 2 ≤ n)
    (h : freshGeom s n = freshGeom t n) : s = t := by
  by_cases hst : s < t
  · have := freshGeom_lt_of_scale_lt hst hn
    omega
  · by_cases hts : t < s
    · have := freshGeom_lt_of_scale_lt hts hn
      omega
    · omega

/-- A nonempty geometric sum is 1 modulo its own scale
    (for a positive scale). -/
theorem freshGeom_mod_scale {s n : Nat} (_hs : 0 < s) :
    freshGeom s (n + 1) % s = 1 % s := by
  rw [freshGeom_succ_head, Nat.add_mul_mod_self_left]

/-- At scale `t + 1` the geometric sum is the count plus
    a multiple of `t`: congruent to the count modulo
    `scale - 1`. -/
theorem freshGeom_succ_scale_eq_count_add_mul
    (t n : Nat) :
    ∃ k, freshGeom (t + 1) n = n + t * k := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨freshGeom (t + 1) n + k, ?_⟩
    rw [freshGeom_succ_head, hk]
    have e1 : (t + 1) * (n + t * k)
        = n + t * k + t * (n + t * k) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have e2 : t * (n + t * k + k)
        = t * (n + t * k) + t * k :=
      Nat.left_distrib t (n + t * k) k
    rw [e1, e2]
    omega

/-- With a common positive base shift and a common
    repeat count at least 2, equal accumulated shifts
    force equal chain scales. -/
theorem freshChainShift_repeat_scale_injective
    {cs ds : List (Nat × Nat)} {n : Nat}
    (hn : 2 ≤ n)
    (hk : freshChainShift cs = freshChainShift ds)
    (hpos : 0 < freshChainShift cs)
    (h : freshChainShift (freshRepeatChain n cs)
      = freshChainShift (freshRepeatChain n ds)) :
    freshChainScale cs = freshChainScale ds := by
  rw [freshChainShift_repeat, freshChainShift_repeat,
    ← hk] at h
  exact freshGeom_injective_scale hn
    (Nat.mul_left_cancel hpos h)

/-- Honest limits, concretely: at counts 0 and 1 every
    scale gives the same sum, so no scale is recoverable
    there; while at count 3 the sum 43 forces scale 6,
    two repeats at scale 6 give 7, the sum at scale 6 is
    1 modulo 6, and `freshGeom 6 6 = 9331 = 6 + 5*1865`. -/
theorem
    fresh_signer_list_flatten_affine_chain_repeat_geom_scale_concrete :
    freshGeom 6 1 = 1 ∧ freshGeom 100 1 = 1
    ∧ freshGeom 6 0 = 0 ∧ freshGeom 100 0 = 0
    ∧ (∀ s, freshGeom s 3 = 43 → s = 6)
    ∧ freshGeom 6 2 = 7
    ∧ freshGeom 6 6 % 6 = 1
    ∧ freshGeom 6 6 = 6 + 5 * 1865 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl⟩
  · intro s hs
    exact freshGeom_injective_scale (n := 3) (by omega)
      (by rw [hs]; rfl)
  · have h := freshGeom_mod_scale (s := 6) (n := 5)
      (by omega)
    simpa using h

#print axioms freshGeom_two
#print axioms freshGeom_lt_of_scale_lt
#print axioms freshGeom_injective_scale
#print axioms freshGeom_mod_scale
#print axioms freshGeom_succ_scale_eq_count_add_mul
#print axioms freshChainShift_repeat_scale_injective
#print axioms
  fresh_signer_list_flatten_affine_chain_repeat_geom_scale_concrete
