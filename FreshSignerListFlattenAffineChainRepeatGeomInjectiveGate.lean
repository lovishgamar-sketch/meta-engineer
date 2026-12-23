import FreshSignerListFlattenAffineChainRepeatGeomGate

/-! Phase 308: Fresh-signer list flatten affine chain
repeat-geom-injective gate — Phase 307 bounded and
factorised the geometric sum `freshGeom s n`. Phase 308
asks what that sum identifies. In head form
`freshGeom s (n+1) = 1 + s * freshGeom s n`
(`freshGeom_succ_head`), so any common divisor of the
scale and a nonempty sum divides 1
(`freshGeom_common_dvd_one`): the sum is coprime to its
own scale. At scale at least 1 the sum is strictly
increasing in the count (`freshGeom_lt_of_lt`), hence the
count is recoverable from the sum
(`freshGeom_injective_count`), and with a positive base
shift the repeat count is recoverable from the
accumulated shift alone
(`freshChainShift_repeat_injective`). Block counts
divide total counts: `freshGeom s m` divides
`freshGeom s (m * n)` (`freshGeom_dvd_mul`). The value 1
is characterised exactly (`freshGeom_eq_one_iff`): one
repeat at any scale, or any positive count at scale 0.

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_repeat_geom_injective_concrete`):
at scale 0 every positive count gives the same sum 1, so
the count is NOT recoverable there, and a zero base shift
stays zero at every repeat count, so shift alone
identifies nothing then. Recoverability is a property of
the arithmetic, not evidence about who signed. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. -/

/-- Head form of the geometric sum: the first term is 1
    and every later term carries one factor of the scale. -/
theorem freshGeom_succ_head (s n : Nat) :
    freshGeom s (n + 1) = 1 + s * freshGeom s n := by
  induction n with
  | zero => simp [freshGeom]
  | succ n ih =>
    show s ^ (n + 1) + freshGeom s (n + 1)
      = 1 + s * freshGeom s (n + 1)
    calc s ^ (n + 1) + freshGeom s (n + 1)
        = s ^ (n + 1) + (1 + s * freshGeom s n) := by
          rw [ih]
      _ = 1 + s * (s ^ n + freshGeom s n) := by
          rw [Nat.left_distrib, ← Nat.pow_succ']
          show s ^ n.succ + (1 + s * freshGeom s n)
            = 1 + (s ^ n.succ + s * freshGeom s n)
          omega
      _ = 1 + s * freshGeom s (n + 1) := rfl

/-- Any common divisor of the scale and a nonempty
    geometric sum divides 1: the sum is coprime to its
    own scale. -/
theorem freshGeom_common_dvd_one {d s n : Nat}
    (hds : d ∣ s) (hdg : d ∣ freshGeom s (n + 1)) :
    d ∣ 1 := by
  rw [freshGeom_succ_head] at hdg
  obtain ⟨a, ha⟩ := hds
  have hmul : d ∣ s * freshGeom s n :=
    ⟨a * freshGeom s n, by rw [ha, Nat.mul_assoc]⟩
  have hsub := Nat.dvd_sub hdg hmul
  rwa [Nat.add_sub_cancel] at hsub

/-- At scale at least 1, more repeats give a strictly
    larger geometric sum. -/
theorem freshGeom_lt_of_lt {s m n : Nat} (hs : 1 ≤ s)
    (h : m < n) : freshGeom s m < freshGeom s n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest (Nat.succ_le_of_lt h)
  rw [show m + 1 + k = m + (k + 1) by omega, freshGeom_add]
  have hpos : 0 < s ^ m * freshGeom s (k + 1) :=
    Nat.mul_pos (Nat.pow_pos (by omega))
      ((freshGeom_pos_iff s (k + 1)).mpr (by omega))
  omega

/-- At scale at least 1 the repeat count is recoverable
    from the geometric sum: equal sums, equal counts. -/
theorem freshGeom_injective_count {s m n : Nat}
    (hs : 1 ≤ s)
    (h : freshGeom s m = freshGeom s n) : m = n := by
  by_cases hmn : m < n
  · have := freshGeom_lt_of_lt hs hmn
    omega
  · by_cases hnm : n < m
    · have := freshGeom_lt_of_lt hs hnm
      omega
    · omega

/-- The geometric sum is 1 exactly for a single repeat,
    or for any positive count at scale 0. -/
theorem freshGeom_eq_one_iff (s n : Nat) :
    freshGeom s n = 1 ↔ n = 1 ∨ (s = 0 ∧ 0 < n) := by
  constructor
  · intro h
    by_cases hs : s = 0
    · refine Or.inr ⟨hs, ?_⟩
      cases n with
      | zero => simp [freshGeom] at h
      | succ n => omega
    · refine Or.inl (freshGeom_injective_count
        (s := s) (m := n) (n := 1) (by omega) ?_)
      rw [h]
      rfl
  · intro h
    rcases h with rfl | ⟨rfl, hn⟩
    · rfl
    · cases n with
      | zero => omega
      | succ n => exact freshGeom_zero_succ n

/-- A block's geometric sum divides the total's: grouping
    repeats leaves an exact divisor, never a remainder. -/
theorem freshGeom_dvd_mul (s m n : Nat) :
    freshGeom s m ∣ freshGeom s (m * n) := by
  rw [freshGeom_mul]
  exact ⟨freshGeom (s ^ m) n, rfl⟩

/-- With scale at least 1 and a positive base shift, the
    repeat count is recoverable from the accumulated
    shift alone. -/
theorem freshChainShift_repeat_injective
    {cs : List (Nat × Nat)} {m n : Nat}
    (hs : 1 ≤ freshChainScale cs)
    (hk : 0 < freshChainShift cs)
    (h : freshChainShift (freshRepeatChain m cs)
      = freshChainShift (freshRepeatChain n cs)) :
    m = n := by
  rw [freshChainShift_repeat, freshChainShift_repeat]
    at h
  exact freshGeom_injective_count hs
    (Nat.mul_left_cancel hk h)

/-- Honest limits, concretely: at scale 0 counts 2 and 5
    give the same sum 1, so no count is recoverable
    there; a zero-shift chain keeps shift 0 at counts 2
    and 5; while at scale 6 the count behind 9331 is
    forced to be 6, `freshGeom 6 2 = 7` divides
    `freshGeom 6 6`, and any common divisor of 6 and
    `freshGeom 6 3` divides 1. -/
theorem
    fresh_signer_list_flatten_affine_chain_repeat_geom_injective_concrete :
    freshGeom 0 2 = 1 ∧ freshGeom 0 5 = 1
    ∧ freshChainShift (freshRepeatChain 2 [(2, 0)]) = 0
    ∧ freshChainShift (freshRepeatChain 5 [(2, 0)]) = 0
    ∧ (∀ n, freshGeom 6 n = 9331 → n = 6)
    ∧ freshGeom 6 2 ∣ freshGeom 6 6
    ∧ (∀ d, d ∣ 6 → d ∣ freshGeom 6 3 → d ∣ 1)
    ∧ freshGeom 6 3 = 43 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · intro n hn
    exact freshGeom_injective_count (s := 6) (m := n)
      (n := 6) (by omega) (by rw [hn]; rfl)
  · exact freshGeom_dvd_mul 6 2 3
  · intro d hd6 hdg
    exact freshGeom_common_dvd_one hd6 hdg

#print axioms freshGeom_succ_head
#print axioms freshGeom_common_dvd_one
#print axioms freshGeom_lt_of_lt
#print axioms freshGeom_injective_count
#print axioms freshGeom_eq_one_iff
#print axioms freshGeom_dvd_mul
#print axioms freshChainShift_repeat_injective
#print axioms
  fresh_signer_list_flatten_affine_chain_repeat_geom_injective_concrete
