import FreshSignerListSpanGate

/-! Phase 283: Fresh-signer list order gate — Phases
280-282 characterised the common seats and the span of a
list of committees, but a roster audit must not depend on
the order in which committees happen to be listed, nor on
a committee being listed twice. Phase 283 proves exactly
that: if two nonempty lists contain the same committees
(`∀ c, c ∈ xs ↔ c ∈ ys`) then latest start, earliest end,
earliest start and latest end all agree, so the common-seat
count and the span count agree
(`freshListOverlapCount_eq_of_mem_iff`,
`freshListSpanCount_eq_of_mem_iff`). Corollaries: listing
a committee twice changes neither count
(`freshListOverlapCount_dup`, `freshListSpanCount_dup`),
and swapping two blocks of the roster changes neither
count (`freshListOverlapCount_append_comm`,
`freshListSpanCount_append_comm`).

Honest limits, proved concretely
(`fresh_signer_list_order_concrete`): reordering
offsets 0, 1, 2 of size 5 keeps overlap 3 and span 7, and
duplicating a committee keeps both counts; but equal
counts do not mean equal rosters — offsets 0 and 10 of
size 5 and offsets 0, 5, 10 of size 5 both have overlap 0
and span 15 although the second roster covers the middle
seats and the first does not, so these two counts alone
never prove coverage or roster equality. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a shared
person; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. -/

/-- Same committees, same latest start: roster order and
    duplicate listings cannot move the common interval's
    left edge. -/
theorem freshListStart_eq_of_mem_iff
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (h : ∀ c, c ∈ xs ↔ c ∈ ys) :
    freshListStart xs = freshListStart ys := by
  have hys : ys ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hxs
    | cons a xs =>
      intro hys
      subst hys
      have ha := (h a).mp (by simp)
      simp at ha
  obtain ⟨a, ha, haeq⟩ := exists_freshListStart hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListStart hys
  have h1 := le_freshListStart ((h a).mp ha)
  have h2 := le_freshListStart ((h b).mpr hb)
  omega

/-- Same committees, same earliest end. -/
theorem freshListEnd_eq_of_mem_iff
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (h : ∀ c, c ∈ xs ↔ c ∈ ys) :
    freshListEnd xs = freshListEnd ys := by
  have hys : ys ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hxs
    | cons a xs =>
      intro hys
      subst hys
      have ha := (h a).mp (by simp)
      simp at ha
  obtain ⟨a, ha, haeq⟩ := exists_freshListEnd hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListEnd hys
  have h1 := freshListEnd_le_of_mem ((h a).mp ha)
  have h2 := freshListEnd_le_of_mem ((h b).mpr hb)
  omega

/-- Same committees, same earliest start. -/
theorem freshListFirstStart_eq_of_mem_iff
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (h : ∀ c, c ∈ xs ↔ c ∈ ys) :
    freshListFirstStart xs = freshListFirstStart ys := by
  have hys : ys ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hxs
    | cons a xs =>
      intro hys
      subst hys
      have ha := (h a).mp (by simp)
      simp at ha
  obtain ⟨a, ha, haeq⟩ := exists_freshListFirstStart hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListFirstStart hys
  have h1 := freshListFirstStart_le_of_mem ((h a).mp ha)
  have h2 := freshListFirstStart_le_of_mem ((h b).mpr hb)
  omega

/-- Same committees, same latest end. -/
theorem freshListLastEnd_eq_of_mem_iff
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (h : ∀ c, c ∈ xs ↔ c ∈ ys) :
    freshListLastEnd xs = freshListLastEnd ys := by
  have hys : ys ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hxs
    | cons a xs =>
      intro hys
      subst hys
      have ha := (h a).mp (by simp)
      simp at ha
  obtain ⟨a, ha, haeq⟩ := exists_freshListLastEnd hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListLastEnd hys
  have h1 := le_freshListLastEnd ((h a).mp ha)
  have h2 := le_freshListLastEnd ((h b).mpr hb)
  omega

/-- The common-seat count depends only on which committees
    are present, never on their listing order or on
    duplicate listings. -/
theorem freshListOverlapCount_eq_of_mem_iff
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (h : ∀ c, c ∈ xs ↔ c ∈ ys) :
    freshListOverlapCount xs = freshListOverlapCount ys := by
  simp only [freshListOverlapCount,
    freshListStart_eq_of_mem_iff hxs h,
    freshListEnd_eq_of_mem_iff hxs h]

/-- The span count likewise depends only on which
    committees are present. -/
theorem freshListSpanCount_eq_of_mem_iff
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (h : ∀ c, c ∈ xs ↔ c ∈ ys) :
    freshListSpanCount xs = freshListSpanCount ys := by
  simp only [freshListSpanCount,
    freshListFirstStart_eq_of_mem_iff hxs h,
    freshListLastEnd_eq_of_mem_iff hxs h]

/-- Listing the head committee twice does not change the
    common-seat count. -/
theorem freshListOverlapCount_dup
    {c : Nat × Nat} {xs : List (Nat × Nat)} :
    freshListOverlapCount (c :: c :: xs)
      = freshListOverlapCount (c :: xs) := by
  apply freshListOverlapCount_eq_of_mem_iff (by simp)
  intro d
  simp only [List.mem_cons]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Listing the head committee twice does not change the
    span count. -/
theorem freshListSpanCount_dup
    {c : Nat × Nat} {xs : List (Nat × Nat)} :
    freshListSpanCount (c :: c :: xs)
      = freshListSpanCount (c :: xs) := by
  apply freshListSpanCount_eq_of_mem_iff (by simp)
  intro d
  simp only [List.mem_cons]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Swapping two blocks of the roster does not change the
    common-seat count. -/
theorem freshListOverlapCount_append_comm
    {xs ys : List (Nat × Nat)} (hxs : xs ++ ys ≠ []) :
    freshListOverlapCount (xs ++ ys)
      = freshListOverlapCount (ys ++ xs) := by
  apply freshListOverlapCount_eq_of_mem_iff hxs
  intro d
  simp only [List.mem_append]
  exact or_comm

/-- Swapping two blocks of the roster does not change the
    span count. -/
theorem freshListSpanCount_append_comm
    {xs ys : List (Nat × Nat)} (hxs : xs ++ ys ≠ []) :
    freshListSpanCount (xs ++ ys)
      = freshListSpanCount (ys ++ xs) := by
  apply freshListSpanCount_eq_of_mem_iff hxs
  intro d
  simp only [List.mem_append]
  exact or_comm

/-- Honest limits, concretely: reordering and duplicating
    keep overlap and span; but equal overlap and span do
    not imply equal rosters or equal coverage — adding a
    middle committee at offset 5 to offsets 0 and 10
    (size 5) leaves both counts at 0 and 15. -/
theorem fresh_signer_list_order_concrete :
    freshListOverlapCount [(2, 5), (0, 5), (1, 5)] = 3
    ∧ freshListSpanCount [(2, 5), (0, 5), (1, 5)] = 7
    ∧ freshListOverlapCount [(0, 5), (0, 5), (1, 5)] = 4
    ∧ freshListOverlapCount [(0, 5), (10, 5)] = 0
    ∧ freshListOverlapCount [(0, 5), (5, 5), (10, 5)] = 0
    ∧ freshListSpanCount [(0, 5), (10, 5)] = 15
    ∧ freshListSpanCount [(0, 5), (5, 5), (10, 5)] = 15 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshListStart_eq_of_mem_iff
#print axioms freshListEnd_eq_of_mem_iff
#print axioms freshListFirstStart_eq_of_mem_iff
#print axioms freshListLastEnd_eq_of_mem_iff
#print axioms freshListOverlapCount_eq_of_mem_iff
#print axioms freshListSpanCount_eq_of_mem_iff
#print axioms freshListOverlapCount_dup
#print axioms freshListSpanCount_dup
#print axioms freshListOverlapCount_append_comm
#print axioms freshListSpanCount_append_comm
#print axioms fresh_signer_list_order_concrete
