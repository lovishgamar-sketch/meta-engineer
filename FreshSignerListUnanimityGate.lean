import FreshSignerListGapGate

/-! Phase 285: Fresh-signer list unanimity gate — Phase 284
defined the disagreement gap (span minus common-seat
count) and showed it never shrinks as committees are
added. Phase 285 characterises its zero exactly: for a
nonempty list, the gap is zero iff every committee in the
list is the same committee
(`freshListGapCount_eq_zero_iff_all_eq`). So a zero gap is
not merely "no disagreement detected": it certifies that
all listed committees occupy identical seats, and any two
distinct committees force a strictly positive gap
(`freshListGapCount_pos_iff_exists_ne`). Appending more
committees can only grow the gap
(`freshListGapCount_le_append_left`,
`freshListGapCount_le_append_right`).

Honest limits, proved concretely
(`fresh_signer_list_unanimity_concrete`): the same
committee listed twice has gap 0, so zero gap certifies
identical committees, not a single listing; distinct
zero-size committees at offsets 0 and 1 already have
gap 1; and the empty list has gap 0 vacuously, which is
why the characterisation needs the nonempty hypothesis.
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

/-- Zero gap forces unanimity: if a nonempty list has gap
    zero, every two committees in it are identical. Each
    committee's size is sandwiched between overlap and
    span (Phase 284), which coincide, so each size equals
    the whole span and each offset is pinned to the
    earliest start. -/
theorem freshList_all_eq_of_gap_eq_zero
    {xs : List (Nat × Nat)} (hgap : freshListGapCount xs = 0)
    {c d : Nat × Nat} (hc : c ∈ xs) (hd : d ∈ xs) :
    c = d := by
  have hspan : freshListOverlapCount xs
      = freshListSpanCount xs := by
    have h1 := freshListOverlap_add_gap (xs := xs)
    omega
  obtain ⟨hc1, hc2⟩ := freshList_size_sandwich hc
  obtain ⟨hd1, hd2⟩ := freshList_size_sandwich hd
  have hfc := freshListFirstStart_le_of_mem hc
  have hfd := freshListFirstStart_le_of_mem hd
  have hlc := le_freshListLastEnd hc
  have hld := le_freshListLastEnd hd
  simp only [freshListSpanCount] at hspan hc2 hd2
  obtain ⟨co, cn⟩ := c
  obtain ⟨doff, dn⟩ := d
  simp only [] at *
  congr 1 <;> omega

/-- Unanimity gives zero gap: if every committee in a
    nonempty list equals the head committee, the list has
    the same membership as the singleton, whose gap is
    zero (Phase 284). -/
theorem freshListGapCount_eq_zero_of_all_eq
    {xs : List (Nat × Nat)} (hxs : xs ≠ [])
    (hall : ∀ c ∈ xs, ∀ d ∈ xs, c = d) :
    freshListGapCount xs = 0 := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a xs =>
    have hmem : ∀ c, c ∈ a :: xs ↔ c ∈ [a] := by
      intro c
      constructor
      · intro hc
        have hca : c = a :=
          hall c hc a (by simp)
        simp [hca]
      · intro hc
        simp only [List.mem_singleton] at hc
        simp [hc]
    rw [freshListGapCount_eq_of_mem_iff (by simp) hmem]
    exact freshListGapCount_singleton

/-- Exact characterisation: for a nonempty list, gap zero
    iff all committees are identical. -/
theorem freshListGapCount_eq_zero_iff_all_eq
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListGapCount xs = 0
      ↔ ∀ c ∈ xs, ∀ d ∈ xs, c = d :=
  ⟨fun hgap _ hc _ hd =>
      freshList_all_eq_of_gap_eq_zero hgap hc hd,
    freshListGapCount_eq_zero_of_all_eq hxs⟩

/-- Dual characterisation: for a nonempty list, the gap
    is strictly positive iff two listed committees
    differ. Disagreement can never hide behind a zero
    gap, and agreement never produces a positive one. -/
theorem freshListGapCount_pos_iff_exists_ne
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    0 < freshListGapCount xs
      ↔ ∃ c ∈ xs, ∃ d ∈ xs, c ≠ d := by
  constructor
  · intro hpos
    refine Classical.byContradiction fun hcon => ?_
    have hall : ∀ c ∈ xs, ∀ d ∈ xs, c = d := by
      intro c hc d hd
      refine Classical.byContradiction fun hne => ?_
      exact hcon ⟨c, hc, d, hd, hne⟩
    have hgap : freshListGapCount xs = 0 :=
      freshListGapCount_eq_zero_of_all_eq hxs hall
    omega
  · rintro ⟨c, hc, d, hd, hne⟩
    refine Classical.byContradiction fun hcon => ?_
    have hgap : freshListGapCount xs = 0 := by omega
    exact hne (freshList_all_eq_of_gap_eq_zero hgap hc hd)

/-- Appending committees on the right never shrinks the
    gap of a nonempty list. -/
theorem freshListGapCount_le_append_left
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListGapCount xs ≤ freshListGapCount (xs ++ ys) :=
  freshListGapCount_le_of_subset hxs
    (fun _ hc => List.mem_append_left ys hc)

/-- Appending committees on the left never shrinks the
    gap of a nonempty list. -/
theorem freshListGapCount_le_append_right
    {xs ys : List (Nat × Nat)} (hys : ys ≠ []) :
    freshListGapCount ys ≤ freshListGapCount (xs ++ ys) :=
  freshListGapCount_le_of_subset hys
    (fun _ hc => List.mem_append_right xs hc)

/-- Honest limits, concretely: the same committee twice
    has gap 0 (identical, not single); offsets 0 and 1 of
    size 5 have gap 2; distinct zero-size committees at
    offsets 0 and 1 have gap 1; the empty list has gap 0
    vacuously, so nonempty cannot be dropped. -/
theorem fresh_signer_list_unanimity_concrete :
    freshListGapCount [(3, 5), (3, 5)] = 0
    ∧ freshListGapCount [(0, 5), (1, 5)] = 2
    ∧ freshListGapCount [(0, 0), (1, 0)] = 1
    ∧ freshListGapCount ([] : List (Nat × Nat)) = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms freshList_all_eq_of_gap_eq_zero
#print axioms freshListGapCount_eq_zero_of_all_eq
#print axioms freshListGapCount_eq_zero_iff_all_eq
#print axioms freshListGapCount_pos_iff_exists_ne
#print axioms freshListGapCount_le_append_left
#print axioms freshListGapCount_le_append_right
#print axioms fresh_signer_list_unanimity_concrete
