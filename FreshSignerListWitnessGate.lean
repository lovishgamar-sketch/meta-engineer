import FreshSignerListHellyGate

/-! Phase 281: Fresh-signer list witness gate — Phase 280
counted the seats common to a whole list of committees
and proved the threshold Helly equivalence, but a count
alone does not name the seats. Phase 281 makes the common
seats explicit and shows the count only shrinks as
committees are added:

* `freshList_common_block`: if `t` seats are common to
  the whole list, the explicit block of `t` consecutive
  seats starting at `base + freshListStart xs` lies inside
  every committee — the audit can point at the seats, not
  just count them.
* `freshList_mem_all_iff`: for a nonempty list, a seat is
  in every committee iff it lies in the explicit common
  interval `[base + freshListStart xs, base + freshListEnd
  xs)` — no seat outside that interval is common, and
  every seat inside it is.
* `freshListOverlapCount_cons_le`: adding one committee
  to a nonempty list never increases the common count.
* `freshListOverlapCount_le_of_subset`: enlarging the
  list of committees (superset) never increases the
  common count — more committees can only shrink the
  common seats, never create new ones. So a quorum found
  for a larger committee set is automatically a quorum
  for any subcollection, and a failure for a subcollection
  is a failure for every larger set containing it.

Honest limits, proved concretely
(`fresh_signer_list_witness_concrete`): committees at
offsets 0, 1, 2 of size 5 share exactly 3 seats and the
explicit common block is seats 2, 3, 4 (at base 0);
adding a far-away committee at offset 10 drops the common
count to 0; and the empty list is excluded for a reason —
its overlap count is 0, so adding a size-5 committee to
the empty list *increases* the count from 0 to 5, which
is why the cons/subset monotonicity needs nonempty
hypotheses. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run, and
no lower-cost, margin, or superiority claim is made. -/

/-- Explicit common block: if `t` seats are common to the
    whole list, the `t` consecutive seats starting at
    `base + freshListStart xs` each lie in every
    committee. -/
theorem freshList_common_block {base t : Nat}
    {xs : List (Nat × Nat)}
    (ht : t ≤ freshListOverlapCount xs) :
    ∀ y ∈ freshBlockFrom (base + freshListStart xs) t,
      ∀ c ∈ xs, y ∈ freshBlockFrom (base + c.1) c.2 := by
  intro y hy c hc
  rw [mem_freshBlockFrom] at hy ⊢
  have h1 := le_freshListStart hc
  have h2 := freshListEnd_le_of_mem hc
  simp only [freshListOverlapCount] at ht
  omega

/-- Exact common-seat characterisation for a nonempty
    list: a seat is in every committee iff it lies in the
    explicit common interval from the latest start to the
    earliest end. -/
theorem freshList_mem_all_iff {base x : Nat}
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    (∀ c ∈ xs, x ∈ freshBlockFrom (base + c.1) c.2)
    ↔ base + freshListStart xs ≤ x
      ∧ x < base + freshListEnd xs := by
  constructor
  · intro h
    obtain ⟨a, ha, haeq⟩ := exists_freshListStart hxs
    obtain ⟨b, hb, hbeq⟩ := exists_freshListEnd hxs
    have hxa := h a ha
    have hxb := h b hb
    rw [mem_freshBlockFrom] at hxa hxb
    omega
  · intro ⟨hlo, hhi⟩ c hc
    rw [mem_freshBlockFrom]
    have h1 := le_freshListStart hc
    have h2 := freshListEnd_le_of_mem hc
    omega

/-- Adding one committee to a nonempty list never
    increases the number of seats common to the whole
    list. -/
theorem freshListOverlapCount_cons_le {c : Nat × Nat}
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListOverlapCount (c :: xs)
      ≤ freshListOverlapCount xs := by
  obtain ⟨a, ha, haeq⟩ := exists_freshListStart hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListEnd hxs
  have hstart : freshListStart xs
      ≤ freshListStart (c :: xs) := by
    rw [← haeq]
    exact le_freshListStart (List.mem_cons_of_mem c ha)
  have hend : freshListEnd (c :: xs)
      ≤ freshListEnd xs := by
    rw [← hbeq]
    exact freshListEnd_le_of_mem (List.mem_cons_of_mem c hb)
  simp only [freshListOverlapCount]
  omega

/-- Enlarging the committee list never increases the
    common count: if every committee of `xs` is also in
    `ys` (both nonempty), the seats common to all of `ys`
    are no more than those common to all of `xs`. -/
theorem freshListOverlapCount_le_of_subset
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hsub : ∀ c ∈ xs, c ∈ ys) :
    freshListOverlapCount ys
      ≤ freshListOverlapCount xs := by
  obtain ⟨a, ha, haeq⟩ := exists_freshListStart (xs := xs) hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListEnd (xs := xs) hxs
  have hstart : freshListStart xs ≤ freshListStart ys := by
    rw [← haeq]
    exact le_freshListStart (hsub a ha)
  have hend : freshListEnd ys ≤ freshListEnd xs := by
    rw [← hbeq]
    exact freshListEnd_le_of_mem (hsub b hb)
  simp only [freshListOverlapCount]
  omega

/-- Honest limits, concretely: offsets 0, 1, 2 of size 5
    share exactly 3 seats, the explicit common block at
    base 0 is seats 2, 3, 4, adding a committee at offset
    10 drops the common count to 0, and adding to the
    empty list increases the count (0 to 5), so the
    nonempty hypotheses cannot be dropped. -/
theorem fresh_signer_list_witness_concrete :
    freshListOverlapCount [(0, 5), (1, 5), (2, 5)] = 3
    ∧ freshBlockFrom (0 + freshListStart [(0, 5), (1, 5), (2, 5)]) 3
        = [2, 3, 4]
    ∧ freshListOverlapCount [(10, 5), (0, 5), (1, 5), (2, 5)] = 0
    ∧ freshListOverlapCount ([] : List (Nat × Nat)) = 0
    ∧ freshListOverlapCount [(0, 5)] = 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshList_common_block
#print axioms freshList_mem_all_iff
#print axioms freshListOverlapCount_cons_le
#print axioms freshListOverlapCount_le_of_subset
#print axioms fresh_signer_list_witness_concrete
