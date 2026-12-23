import FreshSignerListFlattenAffineMonoidGate

/-! Phase 304: Fresh-signer list flatten affine chain
gate — Phases 301-303 handled one, two, and three affine
changes. Phase 304 closes the induction: a chain of
*arbitrary* length (`freshChain`, changes applied in list
order) is exactly one affine change whose scale is the
product of all scale factors (`freshChainScale`) and whose
shift is the accumulated, later-scaled shifts
(`freshChainShift`) — `freshChain_eq_affine`. So a chain
on one roster or a whole flattened batch scales each of
the six merged counts by exactly the total product, every
shift invisible (`freshList_counts_map_chain`,
`freshList_counts_flatten_map_chain`). The empty chain is
the identity. Total scale is zero iff some factor in the
chain is zero (`freshChainScale_eq_zero_iff`), and then
overlap and span are annihilated wherever that factor
sits; total scale is positive iff every factor is
positive (`freshChainScale_pos_iff`), and then the chain
cannot create or destroy an overlap verdict. Appending
chains composes them (`freshChain_append`), with total
scales multiplying in application order
(`freshChainScale_append`) and shifts composing the same
way (`freshChainShift_append`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_concrete`): the
chain law certifies only the total product and the final
position — two different chains with the same product and
accumulated shift are indistinguishable in the counts,
and one zero factor anywhere destroys all overlap/span
information no matter how large the other factors are.
Exact seat arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a shared
person; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. -/

/-- Apply a chain of affine changes in list order: the
    head change first, then the rest of the chain. -/
def freshChain : List (Nat × Nat) → Nat × Nat → Nat × Nat
  | [], c => c
  | (m, k) :: cs, c => freshChain cs (freshAffine m k c)

/-- Total scale of a chain: the product of all scale
    factors (empty chain: 1). -/
def freshChainScale : List (Nat × Nat) → Nat
  | [] => 1
  | (m, _) :: cs => freshChainScale cs * m

/-- Accumulated shift of a chain: each shift is scaled by
    every factor applied after it (empty chain: 0). -/
def freshChainShift : List (Nat × Nat) → Nat
  | [] => 0
  | (_, k) :: cs => freshChainScale cs * k + freshChainShift cs

/-- The empty chain is the identity change. -/
theorem freshChain_nil (c : Nat × Nat) :
    freshChain [] c = c := rfl

/-- A chain of any length is one affine change: total
    scale is the product of the factors, total shift is
    the accumulated shift. -/
theorem freshChain_eq_affine (cs : List (Nat × Nat))
    (c : Nat × Nat) :
    freshChain cs c
      = freshAffine (freshChainScale cs)
          (freshChainShift cs) c := by
  induction cs generalizing c with
  | nil =>
    simp only [freshChain, freshChainScale, freshChainShift]
    exact (freshAffine_one_zero c).symm
  | cons a cs ih =>
    cases a with
    | mk m k =>
      simp only [freshChain, freshChainScale, freshChainShift]
      rw [ih]
      exact freshAffine_comp m k (freshChainScale cs)
        (freshChainShift cs) c

/-- A chain on a roster is the single composed affine
    change on that roster. -/
theorem map_freshChain (cs : List (Nat × Nat))
    (xs : List (Nat × Nat)) :
    xs.map (freshChain cs)
      = xs.map (freshAffine (freshChainScale cs)
          (freshChainShift cs)) := by
  apply List.map_congr_left
  intro c _
  exact freshChain_eq_affine cs c

/-- Chain law for one roster: a chain of any length
    scales each of the six counts by exactly the product
    of its scale factors; every shift is invisible. -/
theorem freshList_counts_map_chain
    {cs : List (Nat × Nat)} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) :
    freshListOverlapCount (xs.map (freshChain cs))
        = freshChainScale cs * freshListOverlapCount xs
    ∧ freshListSpanCount (xs.map (freshChain cs))
        = freshChainScale cs * freshListSpanCount xs
    ∧ freshListGapCount (xs.map (freshChain cs))
        = freshChainScale cs * freshListGapCount xs
    ∧ freshListLeftGapCount (xs.map (freshChain cs))
        = freshChainScale cs * freshListLeftGapCount xs
    ∧ freshListRightGapCount (xs.map (freshChain cs))
        = freshChainScale cs * freshListRightGapCount xs
    ∧ freshListSeparationCount (xs.map (freshChain cs))
        = freshChainScale cs
            * freshListSeparationCount xs := by
  rw [map_freshChain]
  exact freshList_counts_map_affine hxs

private theorem flatten_map_chain (cs : List (Nat × Nat))
    (X : List (List (Nat × Nat))) :
    (X.map (fun xs => xs.map (freshChain cs))).flatten
      = (X.map (fun xs =>
          xs.map (freshAffine (freshChainScale cs)
            (freshChainShift cs)))).flatten := by
  induction X with
  | nil => rfl
  | cons xs X ih =>
    simp only [List.map_cons, List.flatten_cons,
      map_freshChain]

/-- Chain law for a whole batch: a chain applied to every
    committee in every roster scales each of the six
    merged counts by exactly the product of its factors. -/
theorem freshList_counts_flatten_map_chain
    {cs : List (Nat × Nat)}
    {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount
          (X.map (fun xs => xs.map (freshChain cs))).flatten
        = freshChainScale cs
            * freshListOverlapCount X.flatten
    ∧ freshListSpanCount
          (X.map (fun xs => xs.map (freshChain cs))).flatten
        = freshChainScale cs * freshListSpanCount X.flatten
    ∧ freshListGapCount
          (X.map (fun xs => xs.map (freshChain cs))).flatten
        = freshChainScale cs * freshListGapCount X.flatten
    ∧ freshListLeftGapCount
          (X.map (fun xs => xs.map (freshChain cs))).flatten
        = freshChainScale cs
            * freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount
          (X.map (fun xs => xs.map (freshChain cs))).flatten
        = freshChainScale cs
            * freshListRightGapCount X.flatten
    ∧ freshListSeparationCount
          (X.map (fun xs => xs.map (freshChain cs))).flatten
        = freshChainScale cs
            * freshListSeparationCount X.flatten := by
  rw [flatten_map_chain]
  exact freshList_counts_flatten_map_affine hne

/-- Total scale is zero iff some factor in the chain is
    zero — position in the chain does not matter. -/
theorem freshChainScale_eq_zero_iff
    (cs : List (Nat × Nat)) :
    freshChainScale cs = 0
      ↔ ∃ p ∈ cs, p.1 = 0 := by
  induction cs with
  | nil => simp [freshChainScale]
  | cons a cs ih =>
    cases a with
    | mk m k =>
      simp only [freshChainScale, List.mem_cons]
      constructor
      · intro h
        cases Nat.mul_eq_zero.mp h with
        | inl h0 =>
          obtain ⟨p, hp, hp0⟩ := ih.mp h0
          exact ⟨p, Or.inr hp, hp0⟩
        | inr h0 => exact ⟨(m, k), Or.inl rfl, h0⟩
      · intro h
        obtain ⟨p, hp, hp0⟩ := h
        cases hp with
        | inl hp =>
          subst hp
          simp only at hp0
          rw [hp0, Nat.mul_zero]
        | inr hp =>
          rw [ih.mpr ⟨p, hp, hp0⟩, Nat.zero_mul]

/-- Total scale is positive iff every factor in the chain
    is positive. -/
theorem freshChainScale_pos_iff (cs : List (Nat × Nat)) :
    0 < freshChainScale cs
      ↔ ∀ p ∈ cs, 0 < p.1 := by
  induction cs with
  | nil => simp [freshChainScale]
  | cons a cs ih =>
    cases a with
    | mk m k =>
      simp only [freshChainScale, List.mem_cons]
      constructor
      · intro h p hp
        have hm : 0 < m := by
          apply Nat.pos_of_ne_zero
          intro h0
          rw [h0, Nat.mul_zero] at h
          exact Nat.lt_irrefl 0 h
        have hcs : 0 < freshChainScale cs := by
          apply Nat.pos_of_ne_zero
          intro h0
          rw [h0, Nat.zero_mul] at h
          exact Nat.lt_irrefl 0 h
        cases hp with
        | inl hp => subst hp; exact hm
        | inr hp => exact ih.mp hcs p hp
      · intro h
        exact Nat.mul_pos (ih.mpr (fun p hp => h p (Or.inr hp)))
          (h (m, k) (Or.inl rfl))

/-- One zero factor anywhere in a chain annihilates
    overlap and span on a roster. -/
theorem freshList_counts_map_chain_zero_of_mem
    {cs : List (Nat × Nat)} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) {p : Nat × Nat} (hp : p ∈ cs)
    (hp0 : p.1 = 0) :
    freshListOverlapCount (xs.map (freshChain cs)) = 0
    ∧ freshListSpanCount (xs.map (freshChain cs)) = 0 := by
  have h0 : freshChainScale cs = 0 :=
    (freshChainScale_eq_zero_iff cs).mpr ⟨p, hp, hp0⟩
  have hc := freshList_counts_map_chain (cs := cs) hxs
  rw [h0] at hc
  exact ⟨by rw [hc.1, Nat.zero_mul],
    by rw [hc.2.1, Nat.zero_mul]⟩

/-- With every factor positive, a chain of any length
    cannot create or destroy an overlap verdict. -/
theorem freshListOverlapCount_map_chain_eq_zero_iff
    {cs : List (Nat × Nat)} {xs : List (Nat × Nat)}
    (hxs : xs ≠ []) (hpos : ∀ p ∈ cs, 0 < p.1) :
    freshListOverlapCount (xs.map (freshChain cs)) = 0
      ↔ freshListOverlapCount xs = 0 := by
  have hc := (freshList_counts_map_chain (cs := cs) hxs).1
  have hs : 0 < freshChainScale cs :=
    (freshChainScale_pos_iff cs).mpr hpos
  constructor
  · intro h
    rw [hc] at h
    cases Nat.mul_eq_zero.mp h with
    | inl h0 => exact absurd h0 (Nat.ne_of_gt hs)
    | inr h0 => exact h0
  · intro h
    rw [hc, h, Nat.mul_zero]

/-- Appending chains composes them: run the first chain,
    then the second. -/
theorem freshChain_append (cs ds : List (Nat × Nat))
    (c : Nat × Nat) :
    freshChain (cs ++ ds) c
      = freshChain ds (freshChain cs c) := by
  induction cs generalizing c with
  | nil => rfl
  | cons a cs ih =>
    cases a with
    | mk m k =>
      simp only [List.cons_append, freshChain]
      exact ih (freshAffine m k c)

/-- Total scale of an appended chain is the second
    chain's total times the first chain's total. -/
theorem freshChainScale_append (cs ds : List (Nat × Nat)) :
    freshChainScale (cs ++ ds)
      = freshChainScale ds * freshChainScale cs := by
  induction cs with
  | nil => simp [freshChainScale]
  | cons a cs ih =>
    cases a with
    | mk m k =>
      simp only [List.cons_append, freshChainScale, ih]
      rw [Nat.mul_assoc]

/-- Accumulated shift of an appended chain: the first
    chain's shift scaled by the second chain's total,
    plus the second chain's shift. -/
theorem freshChainShift_append (cs ds : List (Nat × Nat)) :
    freshChainShift (cs ++ ds)
      = freshChainScale ds * freshChainShift cs
        + freshChainShift ds := by
  induction cs with
  | nil => simp [freshChainShift]
  | cons a cs ih =>
    cases a with
    | mk m k =>
      simp only [List.cons_append, freshChainShift,
        freshChainScale_append, ih]
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

/-- Honest limits, concretely: the chain (2,10), (3,100),
    (5,7) has total scale 30 and accumulated shift 657,
    landing first start at 657 with overlap 90 (base 3
    scaled by 30); the empty chain changes nothing; and a
    single zero factor buried in a long chain still
    collapses overlap and span to 0. -/
theorem fresh_signer_list_flatten_affine_chain_concrete :
    freshChainScale [(2, 10), (3, 100), (5, 7)] = 30
    ∧ freshChainShift [(2, 10), (3, 100), (5, 7)] = 657
    ∧ freshListFirstStart
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain [(2, 10), (3, 100),
            (5, 7)]))).flatten = 657
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain [(2, 10), (3, 100),
            (5, 7)]))).flatten = 90
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain []))).flatten = 3
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain [(9, 1), (0, 4), (7, 2),
            (11, 3)]))).flatten = 0
    ∧ freshListSpanCount
        ([[(0, 5)], [(2, 5)]].map (fun xs =>
          xs.map (freshChain [(9, 1), (0, 4), (7, 2),
            (11, 3)]))).flatten = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshChain_nil
#print axioms freshChain_eq_affine
#print axioms map_freshChain
#print axioms freshList_counts_map_chain
#print axioms freshList_counts_flatten_map_chain
#print axioms freshChainScale_eq_zero_iff
#print axioms freshChainScale_pos_iff
#print axioms freshList_counts_map_chain_zero_of_mem
#print axioms freshListOverlapCount_map_chain_eq_zero_iff
#print axioms freshChain_append
#print axioms freshChainScale_append
#print axioms freshChainShift_append
#print axioms fresh_signer_list_flatten_affine_chain_concrete
