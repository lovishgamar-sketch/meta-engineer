import FreshSignerListWitnessGate

/-! Phase 282: Fresh-signer list span gate — Phases
280-281 characterised the seats common to every committee
in a list (latest start to earliest end). Phase 282 proves
the dual bound: the span from the earliest start
(`freshListFirstStart`) to the latest end
(`freshListLastEnd`), counted by `freshListSpanCount`,
contains every committee in the list, so no committee can
reach outside the audited span. The span never shrinks as
committees are added (`freshListSpanCount_cons_ge`) and
never shrinks when the list is enlarged to a superset
(`freshListSpanCount_le_of_subset`), and the common-seat
count of Phase 280 never exceeds the span
(`freshListOverlapCount_le_span`).

Honest limits, proved concretely
(`fresh_signer_list_span_concrete`): the span is not the
union count — committees at offsets 0 and 10 of size 5
have span 15 although only 10 seats are covered and 0 are
common, so the gap between disjoint committees is counted
in the span; span alone never proves overlap or coverage.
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

/-- Earliest start, accumulating the running minimum so the
    empty tail needs no sentinel. -/
def freshListFirstStartFrom (init : Nat) :
    List (Nat × Nat) → Nat
  | [] => init
  | (o, _) :: xs => freshListFirstStartFrom (min init o) xs

/-- Earliest start among a list of committees; 0 for the
    empty list. -/
def freshListFirstStart : List (Nat × Nat) → Nat
  | [] => 0
  | (o, _) :: xs => freshListFirstStartFrom o xs

/-- Latest end among a list of committees; 0 for the empty
    list. -/
def freshListLastEnd : List (Nat × Nat) → Nat
  | [] => 0
  | (o, n) :: xs => max (o + n) (freshListLastEnd xs)

/-- Seats in the span from the earliest start to the latest
    end, truncated to 0. The empty list counts 0. This is a
    containing interval, not a union count: gaps between
    disjoint committees are included. -/
def freshListSpanCount (xs : List (Nat × Nat)) : Nat :=
  freshListLastEnd xs - freshListFirstStart xs

private theorem freshListFirstStartFrom_le_init
    (xs : List (Nat × Nat)) (init : Nat) :
    freshListFirstStartFrom init xs ≤ init := by
  induction xs generalizing init with
  | nil => simp [freshListFirstStartFrom]
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    simp only [freshListFirstStartFrom]
    have := ih (min init o)
    omega

private theorem freshListFirstStartFrom_le_of_mem
    {c : Nat × Nat} {xs : List (Nat × Nat)} (h : c ∈ xs)
    (init : Nat) :
    freshListFirstStartFrom init xs ≤ c.1 := by
  induction xs generalizing init with
  | nil => simp at h
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp only [freshListFirstStartFrom]
      have := freshListFirstStartFrom_le_init xs (min init o)
      omega
    · simp only [freshListFirstStartFrom]
      exact ih h _

private theorem freshListFirstStartFrom_eq_init_or_exists
    (xs : List (Nat × Nat)) (init : Nat) :
    freshListFirstStartFrom init xs = init
      ∨ ∃ c ∈ xs, freshListFirstStartFrom init xs = c.1 := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    simp only [freshListFirstStartFrom]
    rcases ih (min init o) with h | ⟨c, hc, hceq⟩
    · by_cases hle : init ≤ o
      · exact Or.inl (by rw [h]; omega)
      · refine Or.inr ⟨(o, n), by simp, ?_⟩
        rw [h]
        simp
        omega
    · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, hceq⟩

/-- The earliest start never exceeds any committee's
    offset. -/
theorem freshListFirstStart_le_of_mem
    {c : Nat × Nat} {xs : List (Nat × Nat)} (h : c ∈ xs) :
    freshListFirstStart xs ≤ c.1 := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    obtain ⟨o, n⟩ := a
    simp only [List.mem_cons] at h
    simp only [freshListFirstStart]
    rcases h with rfl | h
    · exact freshListFirstStartFrom_le_init xs o
    · exact freshListFirstStartFrom_le_of_mem h o

/-- Some committee attains the earliest start. -/
theorem exists_freshListFirstStart
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    ∃ c ∈ xs, c.1 = freshListFirstStart xs := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a xs =>
    obtain ⟨o, n⟩ := a
    simp only [freshListFirstStart]
    rcases freshListFirstStartFrom_eq_init_or_exists xs o with
      h | ⟨c, hc, hceq⟩
    · exact ⟨(o, n), by simp, h.symm⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, hceq.symm⟩

/-- Every committee's end never exceeds the latest end. -/
theorem le_freshListLastEnd
    {c : Nat × Nat} {xs : List (Nat × Nat)} (h : c ∈ xs) :
    c.1 + c.2 ≤ freshListLastEnd xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    simp only [List.mem_cons] at h
    simp only [freshListLastEnd]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

/-- Some committee attains the latest end. -/
theorem exists_freshListLastEnd
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    ∃ c ∈ xs, c.1 + c.2 = freshListLastEnd xs := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    simp only [freshListLastEnd]
    by_cases hxs' : xs = []
    · subst hxs'
      exact ⟨(o, n), by simp, by simp [freshListLastEnd]⟩
    · obtain ⟨c, hc, hceq⟩ := ih hxs'
      by_cases hle : freshListLastEnd xs ≤ o + n
      · refine ⟨(o, n), by simp, ?_⟩
        omega
      · refine ⟨c, List.mem_cons_of_mem _ hc, ?_⟩
        omega

/-- Every seat of every committee lies inside the explicit
    span interval from the earliest start to the latest
    end: no committee reaches outside the audited span. -/
theorem freshList_mem_span {base y : Nat}
    {c : Nat × Nat} {xs : List (Nat × Nat)} (hc : c ∈ xs)
    (hy : y ∈ freshBlockFrom (base + c.1) c.2) :
    base + freshListFirstStart xs ≤ y
      ∧ y < base + freshListLastEnd xs := by
  rw [mem_freshBlockFrom] at hy
  have h1 := freshListFirstStart_le_of_mem hc
  have h2 := le_freshListLastEnd hc
  omega

/-- The span is at least as large as any single committee
    in the list. -/
theorem freshListSpanCount_ge_of_mem
    {c : Nat × Nat} {xs : List (Nat × Nat)} (hc : c ∈ xs) :
    c.2 ≤ freshListSpanCount xs := by
  have h1 := freshListFirstStart_le_of_mem hc
  have h2 := le_freshListLastEnd hc
  simp only [freshListSpanCount]
  omega

/-- Adding one committee never shrinks the span. -/
theorem freshListSpanCount_cons_ge
    {c : Nat × Nat} {xs : List (Nat × Nat)} :
    freshListSpanCount xs
      ≤ freshListSpanCount (c :: xs) := by
  by_cases hxs : xs = []
  · subst hxs
    simp [freshListSpanCount, freshListFirstStart,
      freshListLastEnd]
  · obtain ⟨a, ha, haeq⟩ := exists_freshListFirstStart hxs
    obtain ⟨b, hb, hbeq⟩ := exists_freshListLastEnd hxs
    have hfirst : freshListFirstStart (c :: xs)
        ≤ freshListFirstStart xs := by
      rw [← haeq]
      exact freshListFirstStart_le_of_mem
        (List.mem_cons_of_mem c ha)
    have hlast : freshListLastEnd xs
        ≤ freshListLastEnd (c :: xs) := by
      rw [← hbeq]
      exact le_freshListLastEnd (List.mem_cons_of_mem c hb)
    simp only [freshListSpanCount]
    omega

/-- Enlarging the committee list never shrinks the span:
    if every committee of `xs` is also in `ys` (`xs`
    nonempty), the span of `ys` is at least the span of
    `xs`. -/
theorem freshListSpanCount_le_of_subset
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hsub : ∀ c ∈ xs, c ∈ ys) :
    freshListSpanCount xs ≤ freshListSpanCount ys := by
  obtain ⟨a, ha, haeq⟩ := exists_freshListFirstStart hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListLastEnd hxs
  have hfirst : freshListFirstStart ys
      ≤ freshListFirstStart xs := by
    rw [← haeq]
    exact freshListFirstStart_le_of_mem (hsub a ha)
  have hlast : freshListLastEnd xs
      ≤ freshListLastEnd ys := by
    rw [← hbeq]
    exact le_freshListLastEnd (hsub b hb)
  simp only [freshListSpanCount]
  omega

/-- The common-seat count (Phase 280) never exceeds the
    span: what every committee shares fits inside what any
    committee touches. -/
theorem freshListOverlapCount_le_span
    {xs : List (Nat × Nat)} :
    freshListOverlapCount xs ≤ freshListSpanCount xs := by
  by_cases hxs : xs = []
  · subst hxs
    simp [freshListOverlapCount, freshListSpanCount,
      freshListStart, freshListEnd, freshListFirstStart,
      freshListLastEnd]
  · obtain ⟨a, ha, haeq⟩ := exists_freshListFirstStart hxs
    obtain ⟨b, hb, hbeq⟩ := exists_freshListLastEnd hxs
    have h1 : freshListFirstStart xs ≤ freshListStart xs := by
      rw [← haeq]
      exact le_freshListStart ha
    have h2 : freshListEnd xs ≤ freshListLastEnd xs := by
      obtain ⟨d, hd, hdeq⟩ := exists_freshListEnd hxs
      rw [← hdeq]
      exact le_freshListLastEnd hd
    simp only [freshListOverlapCount, freshListSpanCount]
    omega

/-- Honest limits, concretely: committees at offsets 0, 1,
    2 of size 5 have span 7 and common count 3; committees
    at offsets 0 and 10 of size 5 have span 15 although
    only 10 seats are covered and 0 are common, so the span
    counts the gap and alone proves neither coverage nor
    overlap; the empty list has span 0. -/
theorem fresh_signer_list_span_concrete :
    freshListSpanCount [(0, 5), (1, 5), (2, 5)] = 7
    ∧ freshListOverlapCount [(0, 5), (1, 5), (2, 5)] = 3
    ∧ freshListSpanCount [(0, 5), (10, 5)] = 15
    ∧ freshListOverlapCount [(0, 5), (10, 5)] = 0
    ∧ freshListSpanCount ([] : List (Nat × Nat)) = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshListFirstStart_le_of_mem
#print axioms exists_freshListFirstStart
#print axioms le_freshListLastEnd
#print axioms exists_freshListLastEnd
#print axioms freshList_mem_span
#print axioms freshListSpanCount_ge_of_mem
#print axioms freshListSpanCount_cons_ge
#print axioms freshListSpanCount_le_of_subset
#print axioms freshListOverlapCount_le_span
#print axioms fresh_signer_list_span_concrete
