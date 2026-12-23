import FreshSignerQuadGate

/-! Phase 280: Fresh-signer list Helly gate — Phases
278-279 proved the Helly property for three and four
committees. A real quorum audit may have any number of
committees, so Phase 280 generalises to an arbitrary
nonempty list of seat intervals `(offset, size)`: the
seats common to every committee are the interval from
the latest start (`freshListStart`) to the earliest end
(`freshListEnd`), counted by `freshListOverlapCount`,
and every pair of committees sharing at least `t` seats
is exactly the same statement as all committees together
sharing at least `t` seats
(`freshListOverlapCount_ge_iff_pairwise`). In particular
pairwise sharing holds iff one seat sits in every
committee (`freshBlockFrom_commonList_iff_pairwise`), and
the common count never exceeds any single committee
(`freshListOverlapCount_le_of_mem`). The proof is the
interval argument made explicit: the latest start is
some committee's start and the earliest end is some
committee's end, so that one pair already decides the
threshold. The nonempty hypothesis is essential and
proved so concretely: the empty list has overlap 0
while its pairwise condition is vacuous.

Honest limits, proved concretely
(`fresh_signer_list_helly_concrete`): five size-5
committees at offsets 0, 1, 2, 3, 4 share exactly 1
seat; five size-4 committees at the same offsets share
0, although neighbours overlap by 3 — neighbouring-pair
checks alone are not enough, all pairs are. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority
claim is made. -/

/-- Latest start among a list of committees
    `(offset, size)`; 0 for the empty list. -/
def freshListStart : List (Nat × Nat) → Nat
  | [] => 0
  | (o, _) :: xs => max o (freshListStart xs)

/-- Earliest end, accumulating the running minimum so
    the empty tail needs no sentinel. -/
def freshListEndFrom (init : Nat) : List (Nat × Nat) → Nat
  | [] => init
  | (o, n) :: xs => freshListEndFrom (min init (o + n)) xs

/-- Earliest end among a list of committees; 0 for the
    empty list. -/
def freshListEnd : List (Nat × Nat) → Nat
  | [] => 0
  | (o, n) :: xs => freshListEndFrom (o + n) xs

/-- Seats common to every committee in the list: the
    interval from the latest start to the earliest end,
    truncated to 0. The empty list counts 0. -/
def freshListOverlapCount (xs : List (Nat × Nat)) : Nat :=
  freshListEnd xs - freshListStart xs

private theorem le_freshListStart {c : Nat × Nat}
    {xs : List (Nat × Nat)} (h : c ∈ xs) :
    c.1 ≤ freshListStart xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp only [freshListStart]
      omega
    · have := ih h
      simp only [freshListStart]
      omega

private theorem exists_freshListStart
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    ∃ c ∈ xs, c.1 = freshListStart xs := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    by_cases hxs' : xs = []
    · subst hxs'
      exact ⟨(o, n), by simp, by simp [freshListStart]⟩
    · obtain ⟨c, hc, hceq⟩ := ih hxs'
      by_cases hle : freshListStart xs ≤ o
      · refine ⟨(o, n), by simp, ?_⟩
        simp only [freshListStart]
        omega
      · refine ⟨c, List.mem_cons_of_mem _ hc, ?_⟩
        simp only [freshListStart]
        omega

private theorem freshListEndFrom_le_init
    (xs : List (Nat × Nat)) (init : Nat) :
    freshListEndFrom init xs ≤ init := by
  induction xs generalizing init with
  | nil => simp [freshListEndFrom]
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    simp only [freshListEndFrom]
    have := ih (min init (o + n))
    omega

private theorem freshListEndFrom_le_of_mem
    {c : Nat × Nat} {xs : List (Nat × Nat)} (h : c ∈ xs)
    (init : Nat) :
    freshListEndFrom init xs ≤ c.1 + c.2 := by
  induction xs generalizing init with
  | nil => simp at h
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp only [freshListEndFrom]
      have := freshListEndFrom_le_init xs (min init (o + n))
      omega
    · simp only [freshListEndFrom]
      exact ih h _

private theorem freshListEndFrom_eq_init_or_exists
    (xs : List (Nat × Nat)) (init : Nat) :
    freshListEndFrom init xs = init
      ∨ ∃ c ∈ xs, freshListEndFrom init xs = c.1 + c.2 := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    simp only [freshListEndFrom]
    rcases ih (min init (o + n)) with h | ⟨c, hc, hceq⟩
    · by_cases hle : init ≤ o + n
      · exact Or.inl (by rw [h]; omega)
      · refine Or.inr ⟨(o, n), by simp, ?_⟩
        rw [h]
        simp
        omega
    · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, hceq⟩

private theorem freshListEnd_le_of_mem {c : Nat × Nat}
    {xs : List (Nat × Nat)} (h : c ∈ xs) :
    freshListEnd xs ≤ c.1 + c.2 := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    obtain ⟨o, n⟩ := a
    simp only [List.mem_cons] at h
    simp only [freshListEnd]
    rcases h with rfl | h
    · simp
      exact freshListEndFrom_le_init xs (o + n)
    · exact freshListEndFrom_le_of_mem h _

private theorem exists_freshListEnd
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    ∃ c ∈ xs, c.1 + c.2 = freshListEnd xs := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a xs =>
    obtain ⟨o, n⟩ := a
    simp only [freshListEnd]
    rcases freshListEndFrom_eq_init_or_exists xs (o + n)
      with h | ⟨c, hc, hceq⟩
    · exact ⟨(o, n), by simp, h.symm⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, hceq.symm⟩

/-- Threshold Helly for any nonempty list of committees:
    all committees together share at least `t` seats iff
    every pair of committees shares at least `t` seats.
    A pairwise audit at threshold `t` and a whole-list
    quorum at threshold `t` are the same check, for any
    number of committees. -/
theorem freshListOverlapCount_ge_iff_pairwise
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) {t : Nat} :
    t ≤ freshListOverlapCount xs
    ↔ ∀ a ∈ xs, ∀ b ∈ xs,
        t ≤ freshOverlapCount a.1 a.2 b.1 b.2 := by
  constructor
  · intro h a ha b hb
    by_cases ht : t = 0
    · subst ht
      exact Nat.zero_le _
    · rw [freshOverlapCount_ge_iff]
      right
      have h1 := le_freshListStart ha
      have h2 := le_freshListStart hb
      have h3 := freshListEnd_le_of_mem ha
      have h4 := freshListEnd_le_of_mem hb
      simp only [freshListOverlapCount] at h
      omega
  · intro h
    by_cases ht : t = 0
    · subst ht
      exact Nat.zero_le _
    · obtain ⟨a, ha, haeq⟩ := exists_freshListStart hxs
      obtain ⟨b, hb, hbeq⟩ := exists_freshListEnd hxs
      have hab := h a ha b hb
      rw [freshOverlapCount_ge_iff] at hab
      have hab := hab.resolve_left ht
      simp only [freshListOverlapCount]
      omega

/-- Qualitative Helly for a list: the common overlap is
    positive iff every pairwise overlap is positive. -/
theorem freshListOverlapCount_pos_iff_pairwise
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    0 < freshListOverlapCount xs
    ↔ ∀ a ∈ xs, ∀ b ∈ xs,
        0 < freshOverlapCount a.1 a.2 b.1 b.2 := by
  have h := freshListOverlapCount_ge_iff_pairwise hxs
    (t := 1)
  constructor
  · intro hpos a ha b hb
    have := (h.mp hpos) a ha b hb
    omega
  · intro hpair
    apply h.mpr
    intro a ha b hb
    have := hpair a ha b hb
    omega

/-- A single seat sits in every committee of a nonempty
    list iff every pair of committees shares a seat. -/
theorem freshBlockFrom_commonList_iff_pairwise
    {base : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    (∃ x, ∀ c ∈ xs, x ∈ freshBlockFrom (base + c.1) c.2)
    ↔ ∀ a ∈ xs, ∀ b ∈ xs,
        0 < freshOverlapCount a.1 a.2 b.1 b.2 := by
  constructor
  · rintro ⟨x, hx⟩ a ha b hb
    have hxa := hx a ha
    have hxb := hx b hb
    rw [mem_freshBlockFrom] at hxa hxb
    simp only [freshOverlapCount]
    omega
  · intro h
    have h1 : 1 ≤ freshListOverlapCount xs :=
      (freshListOverlapCount_ge_iff_pairwise hxs).mpr
        (fun a ha b hb => h a ha b hb)
    refine ⟨base + freshListStart xs, fun c hc => ?_⟩
    rw [mem_freshBlockFrom]
    have h1' := le_freshListStart hc
    have h2' := freshListEnd_le_of_mem hc
    simp only [freshListOverlapCount] at h1
    omega

/-- The seats common to the whole list never exceed any
    single committee's size. -/
theorem freshListOverlapCount_le_of_mem {c : Nat × Nat}
    {xs : List (Nat × Nat)} (h : c ∈ xs) :
    freshListOverlapCount xs ≤ c.2 := by
  have h1 := le_freshListStart h
  have h2 := freshListEnd_le_of_mem h
  simp only [freshListOverlapCount]
  omega

/-- Honest limits, concretely: five size-5 committees at
    offsets 0-4 share exactly 1 seat; five size-4
    committees at the same offsets share 0 although
    neighbours overlap by 3; and the empty list has
    overlap 0 with a vacuous pairwise condition, so the
    nonempty hypothesis cannot be dropped. -/
theorem fresh_signer_list_helly_concrete :
    freshListOverlapCount
        [(0, 5), (1, 5), (2, 5), (3, 5), (4, 5)] = 1
    ∧ freshListOverlapCount
        [(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)] = 0
    ∧ freshOverlapCount 0 4 1 4 = 3
    ∧ freshListOverlapCount [] = 0
    ∧ ¬ 1 ≤ freshListOverlapCount []
    ∧ (∀ a ∈ ([] : List (Nat × Nat)),
        ∀ b ∈ ([] : List (Nat × Nat)),
          1 ≤ freshOverlapCount a.1 a.2 b.1 b.2) := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, ?_⟩
  intro a ha
  simp at ha

#print axioms freshListOverlapCount_ge_iff_pairwise
#print axioms freshListOverlapCount_pos_iff_pairwise
#print axioms freshBlockFrom_commonList_iff_pairwise
#print axioms freshListOverlapCount_le_of_mem
#print axioms fresh_signer_list_helly_concrete
