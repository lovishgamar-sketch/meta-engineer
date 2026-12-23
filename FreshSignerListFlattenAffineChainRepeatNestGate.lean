import FreshSignerListFlattenAffineChainRepeatGate

/-! Phase 306: Fresh-signer list flatten affine chain
repeat-nest gate — Phase 305 iterated one chain `n` times
and gave the shift only as a recurrence. Phase 306 closes
that recurrence: the accumulated shift of `n` repeats is
exactly the chain's shift times a geometric sum
`freshGeom s n = s^0 + ... + s^(n-1)` in the total scale
`s` (`freshChainShift_repeat`), the geometric sum splits
over added repeat counts (`freshGeom_add`), and nesting
repeats multiplies them: `m` repeats of `n` repeats is
exactly `m * n` repeats (`freshRepeatChain_mul`), with
total scale `s^(n*m)` and shift
`K * freshGeom s n * freshGeom (s^n) m`. So a nested
repeat on a whole flattened batch scales each of the six
merged counts by exactly `s^(n*m)`, every shift invisible
(`freshList_counts_flatten_map_chain_repeat_repeat`).
Degenerate scales are exact too: scale 1 gives
`freshGeom 1 n = n` (shift grows linearly, never
amplified), scale 0 gives `freshGeom 0 (n+1) = 1` (only
the last repeat's shift survives).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_repeat_nest_concrete`):
nesting is only multiplication of repeat counts — it
certifies nothing a flat repeat does not, and the counts
still see only the total power `s^(n*m)`, never how the
repeats were grouped. Exact seat arithmetic only: ids are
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

/-- Geometric sum `s^0 + ... + s^(n-1)` (empty sum: 0). -/
def freshGeom : Nat → Nat → Nat
  | _, 0 => 0
  | s, n + 1 => s ^ n + freshGeom s n

/-- Closed form for the Phase 305 shift recurrence: `n`
    repeats accumulate exactly the chain's shift times the
    geometric sum in the total scale. -/
theorem freshChainShift_repeat (n : Nat)
    (cs : List (Nat × Nat)) :
    freshChainShift (freshRepeatChain n cs)
      = freshChainShift cs
        * freshGeom (freshChainScale cs) n := by
  induction n with
  | zero => simp [freshRepeatChain, freshChainShift, freshGeom]
  | succ n ih =>
    rw [freshChainShift_repeat_succ, ih]
    simp only [freshGeom, Nat.left_distrib,
      Nat.mul_comm (freshChainShift cs)
        ((freshChainScale cs) ^ n)]

/-- The geometric sum splits over added counts: the second
    block is scaled by every power in the first. -/
theorem freshGeom_add (s m n : Nat) :
    freshGeom s (m + n)
      = freshGeom s m + s ^ m * freshGeom s n := by
  induction n with
  | zero => simp [freshGeom]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [freshGeom, ih, Nat.pow_add, Nat.left_distrib]
    omega

/-- Repeats of one chain commute under append: grouping
    order of flat repeats never matters. -/
theorem freshRepeatChain_append_comm (a b : Nat)
    (cs : List (Nat × Nat)) :
    freshRepeatChain a cs ++ freshRepeatChain b cs
      = freshRepeatChain b cs ++ freshRepeatChain a cs := by
  rw [← freshRepeatChain_add, ← freshRepeatChain_add,
    Nat.add_comm]

/-- Nesting repeats multiplies them: `m` repeats of
    `n` repeats is exactly `m * n` flat repeats. -/
theorem freshRepeatChain_mul (m n : Nat)
    (cs : List (Nat × Nat)) :
    freshRepeatChain (m * n) cs
      = freshRepeatChain m (freshRepeatChain n cs) := by
  induction m with
  | zero => simp [freshRepeatChain]
  | succ m ih =>
    rw [Nat.succ_mul, freshRepeatChain_add, ih,
      freshRepeatChain_succ]
    have h := freshRepeatChain_append_comm m 1
      (freshRepeatChain n cs)
    simp only [freshRepeatChain, List.append_nil] at h
    exact h

/-- Total scale of a nested repeat is the power of a power:
    exactly `s^(n*m)`. -/
theorem freshChainScale_repeat_repeat (m n : Nat)
    (cs : List (Nat × Nat)) :
    freshChainScale
        (freshRepeatChain m (freshRepeatChain n cs))
      = (freshChainScale cs) ^ (n * m) := by
  rw [freshChainScale_repeat, freshChainScale_repeat,
    ← Nat.pow_mul]

/-- Shift of a nested repeat: the inner geometric sum,
    itself amplified by the outer geometric sum in the
    inner total scale `s^n`. -/
theorem freshChainShift_repeat_repeat (m n : Nat)
    (cs : List (Nat × Nat)) :
    freshChainShift
        (freshRepeatChain m (freshRepeatChain n cs))
      = freshChainShift cs
        * freshGeom (freshChainScale cs) n
        * freshGeom ((freshChainScale cs) ^ n) m := by
  rw [freshChainShift_repeat, freshChainShift_repeat,
    freshChainScale_repeat]

/-- Nested-repeat law for a whole batch: `m` repeats of
    `n` repeats applied to every committee in every roster
    scale each of the six merged counts by exactly
    `s^(n*m)`; grouping of repeats is invisible. -/
theorem freshList_counts_flatten_map_chain_repeat_repeat
    {m n : Nat} {cs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain m
              (freshRepeatChain n cs))))).flatten
        = (freshChainScale cs) ^ (n * m)
            * freshListOverlapCount X.flatten
    ∧ freshListSpanCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain m
              (freshRepeatChain n cs))))).flatten
        = (freshChainScale cs) ^ (n * m)
            * freshListSpanCount X.flatten
    ∧ freshListGapCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain m
              (freshRepeatChain n cs))))).flatten
        = (freshChainScale cs) ^ (n * m)
            * freshListGapCount X.flatten
    ∧ freshListLeftGapCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain m
              (freshRepeatChain n cs))))).flatten
        = (freshChainScale cs) ^ (n * m)
            * freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain m
              (freshRepeatChain n cs))))).flatten
        = (freshChainScale cs) ^ (n * m)
            * freshListRightGapCount X.flatten
    ∧ freshListSeparationCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain m
              (freshRepeatChain n cs))))).flatten
        = (freshChainScale cs) ^ (n * m)
            * freshListSeparationCount X.flatten := by
  have hc := freshList_counts_flatten_map_chain_repeat
    (n := m) (cs := freshRepeatChain n cs) hne
  rwa [freshChainScale_repeat, ← Nat.pow_mul] at hc

/-- Scale 1 never amplifies: the geometric sum is just the
    repeat count, so shift grows only linearly. -/
theorem freshGeom_one (n : Nat) : freshGeom 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [freshGeom, ih, Nat.add_comm]

/-- Scale 0 keeps only the last repeat's shift: the
    geometric sum is 1 at every positive repeat count. -/
theorem freshGeom_zero_succ (n : Nat) :
    freshGeom 0 (n + 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show 0 ^ (n + 1) + freshGeom 0 (n + 1) = 1
    rw [ih]; simp

/-- Honest limits, concretely: the chain (2,10), (3,100)
    has scale 6 and shift 130; two repeats shift by
    130 * 7 = 910; nesting two repeats inside two repeats
    is four flat repeats with scale 6^4 = 1296, shift
    130 * 7 * 37 = 33670, and overlap 3 * 1296 = 3888;
    scale 1 sums to the count itself and scale 0 sums
    to 1. Grouping certifies nothing new. -/
theorem
    fresh_signer_list_flatten_affine_chain_repeat_nest_concrete :
    freshGeom 6 2 = 7
    ∧ freshChainShift
        (freshRepeatChain 2 [(2, 10), (3, 100)])
      = 130 * freshGeom 6 2
    ∧ freshRepeatChain (2 * 2) [(2, 10), (3, 100)]
      = freshRepeatChain 2
          (freshRepeatChain 2 [(2, 10), (3, 100)])
    ∧ freshChainScale
        (freshRepeatChain 2
          (freshRepeatChain 2 [(2, 10), (3, 100)])) = 1296
    ∧ freshChainShift
        (freshRepeatChain 2
          (freshRepeatChain 2 [(2, 10), (3, 100)])) = 33670
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain
            (freshRepeatChain 2
              (freshRepeatChain 2
                [(2, 10), (3, 100)]))))).flatten = 3888
    ∧ freshGeom 1 5 = 5
    ∧ freshGeom 0 3 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshChainShift_repeat
#print axioms freshGeom_add
#print axioms freshRepeatChain_append_comm
#print axioms freshRepeatChain_mul
#print axioms freshChainScale_repeat_repeat
#print axioms freshChainShift_repeat_repeat
#print axioms freshList_counts_flatten_map_chain_repeat_repeat
#print axioms freshGeom_one
#print axioms freshGeom_zero_succ
#print axioms
  fresh_signer_list_flatten_affine_chain_repeat_nest_concrete
