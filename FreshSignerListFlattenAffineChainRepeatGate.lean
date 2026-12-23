import FreshSignerListFlattenAffineChainGate

/-! Phase 305: Fresh-signer list flatten affine chain
repeat gate — Phase 304 closed arbitrary-length chains:
any chain is one affine change whose scale is the product
of its factors. Phase 305 iterates one fixed chain `n`
times (`freshRepeatChain n cs`, the chain appended to
itself `n` times; zero repeats is the empty chain). The
total scale is exactly the `n`-th power of the chain's
total scale (`freshChainScale_repeat`), the accumulated
shift obeys the exact recurrence
`shift (n+1) = scale^n * shift cs + shift n`
(`freshChainShift_repeat_succ`), and repeats add
(`freshRepeatChain_add`). So repeating a chain on one
roster or a whole flattened batch scales each of the six
merged counts by exactly `(freshChainScale cs)^n`, every
shift invisible (`freshList_counts_map_chain_repeat`,
`freshList_counts_flatten_map_chain_repeat`). With every
factor positive the power is positive at every repeat
count, so no number of repeats can create or destroy an
overlap verdict
(`freshListOverlapCount_map_chain_repeat_eq_zero_iff`);
one zero factor annihilates overlap and span already at
the first repeat and stays annihilated
(`freshList_counts_map_chain_repeat_succ_zero_of_mem`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_repeat_concrete`):
repeating amplifies the scale exponentially but certifies
nothing new — the counts still see only the total power,
never the number of repeats or the chain that produced
it, and a zero factor destroys all overlap/span
information no matter how often the chain repeats. Exact
seat arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a shared
person; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. -/

/-- Repeat one chain `n` times: zero repeats is the empty
    chain, `n+1` repeats run the chain once, then `n`
    further repeats. -/
def freshRepeatChain : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _ => []
  | n + 1, cs => cs ++ freshRepeatChain n cs

/-- Zero repeats is the empty (identity) chain. -/
theorem freshRepeatChain_zero (cs : List (Nat × Nat)) :
    freshRepeatChain 0 cs = [] := rfl

/-- One more repeat prepends one run of the chain. -/
theorem freshRepeatChain_succ (n : Nat)
    (cs : List (Nat × Nat)) :
    freshRepeatChain (n + 1) cs
      = cs ++ freshRepeatChain n cs := rfl

/-- Applying `n+1` repeats is one run of the chain
    followed by `n` repeats. -/
theorem freshChain_repeat_succ (n : Nat)
    (cs : List (Nat × Nat)) (c : Nat × Nat) :
    freshChain (freshRepeatChain (n + 1) cs) c
      = freshChain (freshRepeatChain n cs)
          (freshChain cs c) := by
  rw [freshRepeatChain_succ, freshChain_append]

/-- Repeats add: `m + n` repeats is `m` repeats followed
    by `n` repeats. -/
theorem freshRepeatChain_add (m n : Nat)
    (cs : List (Nat × Nat)) :
    freshRepeatChain (m + n) cs
      = freshRepeatChain m cs ++ freshRepeatChain n cs := by
  induction m with
  | zero => simp [freshRepeatChain]
  | succ m ih =>
    simp only [Nat.succ_add, freshRepeatChain_succ, ih,
      List.append_assoc]

/-- Total scale of `n` repeats is the `n`-th power of the
    chain's total scale. -/
theorem freshChainScale_repeat (n : Nat)
    (cs : List (Nat × Nat)) :
    freshChainScale (freshRepeatChain n cs)
      = (freshChainScale cs) ^ n := by
  induction n with
  | zero => simp [freshRepeatChain, freshChainScale]
  | succ n ih =>
    rw [freshRepeatChain_succ, freshChainScale_append, ih,
      Nat.pow_succ]

/-- Accumulated shift recurrence: each extra repeat adds
    the chain's shift scaled by all later repeats. -/
theorem freshChainShift_repeat_succ (n : Nat)
    (cs : List (Nat × Nat)) :
    freshChainShift (freshRepeatChain (n + 1) cs)
      = (freshChainScale cs) ^ n * freshChainShift cs
        + freshChainShift (freshRepeatChain n cs) := by
  rw [freshRepeatChain_succ, freshChainShift_append,
    freshChainScale_repeat]

/-- Repeat law for one roster: `n` repeats scale each of
    the six counts by exactly the `n`-th power of the
    chain's total scale; every shift is invisible. -/
theorem freshList_counts_map_chain_repeat
    {n : Nat} {cs : List (Nat × Nat)}
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListOverlapCount
          (xs.map (freshChain (freshRepeatChain n cs)))
        = (freshChainScale cs) ^ n
            * freshListOverlapCount xs
    ∧ freshListSpanCount
          (xs.map (freshChain (freshRepeatChain n cs)))
        = (freshChainScale cs) ^ n
            * freshListSpanCount xs
    ∧ freshListGapCount
          (xs.map (freshChain (freshRepeatChain n cs)))
        = (freshChainScale cs) ^ n
            * freshListGapCount xs
    ∧ freshListLeftGapCount
          (xs.map (freshChain (freshRepeatChain n cs)))
        = (freshChainScale cs) ^ n
            * freshListLeftGapCount xs
    ∧ freshListRightGapCount
          (xs.map (freshChain (freshRepeatChain n cs)))
        = (freshChainScale cs) ^ n
            * freshListRightGapCount xs
    ∧ freshListSeparationCount
          (xs.map (freshChain (freshRepeatChain n cs)))
        = (freshChainScale cs) ^ n
            * freshListSeparationCount xs := by
  have hc := freshList_counts_map_chain
    (cs := freshRepeatChain n cs) hxs
  rwa [freshChainScale_repeat] at hc

/-- Repeat law for a whole batch: `n` repeats applied to
    every committee in every roster scale each of the six
    merged counts by exactly the `n`-th power. -/
theorem freshList_counts_flatten_map_chain_repeat
    {n : Nat} {cs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain n cs)))).flatten
        = (freshChainScale cs) ^ n
            * freshListOverlapCount X.flatten
    ∧ freshListSpanCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain n cs)))).flatten
        = (freshChainScale cs) ^ n
            * freshListSpanCount X.flatten
    ∧ freshListGapCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain n cs)))).flatten
        = (freshChainScale cs) ^ n
            * freshListGapCount X.flatten
    ∧ freshListLeftGapCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain n cs)))).flatten
        = (freshChainScale cs) ^ n
            * freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain n cs)))).flatten
        = (freshChainScale cs) ^ n
            * freshListRightGapCount X.flatten
    ∧ freshListSeparationCount
          (X.map (fun xs => xs.map
            (freshChain (freshRepeatChain n cs)))).flatten
        = (freshChainScale cs) ^ n
            * freshListSeparationCount X.flatten := by
  have hc := freshList_counts_flatten_map_chain
    (cs := freshRepeatChain n cs) hne
  rwa [freshChainScale_repeat] at hc

/-- With every factor positive, the total scale stays
    positive at every repeat count. -/
theorem freshChainScale_repeat_pos
    {n : Nat} {cs : List (Nat × Nat)}
    (hpos : ∀ p ∈ cs, 0 < p.1) :
    0 < (freshChainScale cs) ^ n := by
  have hs : 0 < freshChainScale cs :=
    (freshChainScale_pos_iff cs).mpr hpos
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hs

/-- With every factor positive, no number of repeats can
    create or destroy an overlap verdict. -/
theorem freshListOverlapCount_map_chain_repeat_eq_zero_iff
    {n : Nat} {cs : List (Nat × Nat)}
    {xs : List (Nat × Nat)} (hxs : xs ≠ [])
    (hpos : ∀ p ∈ cs, 0 < p.1) :
    freshListOverlapCount
          (xs.map (freshChain (freshRepeatChain n cs))) = 0
      ↔ freshListOverlapCount xs = 0 := by
  have hc := (freshList_counts_map_chain_repeat
    (n := n) (cs := cs) hxs).1
  have hs : 0 < (freshChainScale cs) ^ n :=
    freshChainScale_repeat_pos hpos
  constructor
  · intro h
    rw [hc] at h
    cases Nat.mul_eq_zero.mp h with
    | inl h0 => exact absurd h0 (Nat.ne_of_gt hs)
    | inr h0 => exact h0
  · intro h
    rw [hc, h, Nat.mul_zero]

/-- One zero factor annihilates overlap and span from the
    first repeat onward. -/
theorem freshList_counts_map_chain_repeat_succ_zero_of_mem
    {n : Nat} {cs : List (Nat × Nat)}
    {xs : List (Nat × Nat)} (hxs : xs ≠ [])
    {p : Nat × Nat} (hp : p ∈ cs) (hp0 : p.1 = 0) :
    freshListOverlapCount
          (xs.map (freshChain
            (freshRepeatChain (n + 1) cs))) = 0
    ∧ freshListSpanCount
          (xs.map (freshChain
            (freshRepeatChain (n + 1) cs))) = 0 := by
  have hs : freshChainScale cs = 0 :=
    (freshChainScale_eq_zero_iff cs).mpr ⟨p, hp, hp0⟩
  have hc := freshList_counts_map_chain_repeat
    (n := n + 1) (cs := cs) hxs
  rw [hs] at hc
  simp at hc
  exact ⟨hc.1, hc.2.1⟩

/-- Honest limits, concretely: the chain (2,10), (3,100)
    has total scale 6 and shift 130; two repeats have
    scale 36 and shift 910, landing first start at 910
    with overlap 108 (base 3 scaled by 36); zero repeats
    change nothing; and a zero-factor chain repeated three
    times still collapses overlap and span to 0. -/
theorem fresh_signer_list_flatten_affine_chain_repeat_concrete :
    freshChainScale [(2, 10), (3, 100)] = 6
    ∧ freshChainShift [(2, 10), (3, 100)] = 130
    ∧ freshChainScale
        (freshRepeatChain 2 [(2, 10), (3, 100)]) = 36
    ∧ freshChainShift
        (freshRepeatChain 2 [(2, 10), (3, 100)]) = 910
    ∧ freshListFirstStart
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain
            (freshRepeatChain 2 [(2, 10),
              (3, 100)])))).flatten = 910
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain
            (freshRepeatChain 2 [(2, 10),
              (3, 100)])))).flatten = 108
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain
            (freshRepeatChain 0 [(2, 10),
              (3, 100)])))).flatten = 3
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain
            (freshRepeatChain 3 [(0, 4)])))).flatten = 0
    ∧ freshListSpanCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain
            (freshRepeatChain 3 [(0, 4)])))).flatten = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshRepeatChain_zero
#print axioms freshRepeatChain_succ
#print axioms freshChain_repeat_succ
#print axioms freshRepeatChain_add
#print axioms freshChainScale_repeat
#print axioms freshChainShift_repeat_succ
#print axioms freshList_counts_map_chain_repeat
#print axioms freshList_counts_flatten_map_chain_repeat
#print axioms freshChainScale_repeat_pos
#print axioms freshListOverlapCount_map_chain_repeat_eq_zero_iff
#print axioms freshList_counts_map_chain_repeat_succ_zero_of_mem
#print axioms fresh_signer_list_flatten_affine_chain_repeat_concrete
