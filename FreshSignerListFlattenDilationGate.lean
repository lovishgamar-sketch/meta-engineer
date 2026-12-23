import FreshSignerListFlattenTranslationGate

/-! Phase 300: Fresh-signer list flatten dilation
gate — Phases 295-299 proved regrouping, enlarging,
squeezing, normalisation, and translation laws for the
six merged counts. Phase 300 proves the dilation law:
scaling every committee's offset and size by the same
factor `m` (`freshScale`, a change of seat unit) scales
all four endpoints by exactly `m`
(`freshListStart_map_scale`, `freshListEnd_map_scale`,
`freshListFirstStart_map_scale`,
`freshListLastEnd_map_scale`), so each of the six counts
— overlap, span, gap, left, right, separation — is
scaled by exactly `m` (`freshList_counts_map_scale`),
for a single roster and for a whole flattened batch
(`freshList_counts_flatten_map_scale`). A unit change
therefore cannot create or destroy a verdict: for
`m > 0`, scaled overlap is zero iff the original overlap
is zero, and likewise for separation
(`freshListOverlapCount_map_scale_eq_zero_iff`,
`freshListSeparationCount_map_scale_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_dilation_concrete`): the
counts themselves are not unit-invariant — offsets 0, 2
(size 5) give overlap 3, span 7, gap 4, left 2, right 2,
separation 0, while the same batch scaled by 3 gives
exactly triple, 9, 21, 12, 6, 6, 0, so raw counts from
different units are never comparable without dividing
out the unit; and scaling by 0 collapses every count to
0, destroying all information, so a zero unit certifies
nothing. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. -/

/-- Scale a committee `(offset, size)` by `m`, a change
    of seat unit. -/
def freshScale (m : Nat) (c : Nat × Nat) : Nat × Nat :=
  (m * c.1, m * c.2)

private theorem freshListEndFrom_map_scale
    (m : Nat) (xs : List (Nat × Nat)) (init : Nat) :
    freshListEndFrom (m * init) (xs.map (freshScale m))
      = m * freshListEndFrom init xs := by
  induction xs generalizing init with
  | nil => simp [freshListEndFrom]
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    have hmin : min (m * init) (m * o + m * n)
        = m * min init (o + n) := by
      rw [← Nat.mul_add, Nat.mul_min_mul_left]
    simp only [List.map_cons, freshScale, freshListEndFrom]
    rw [hmin]
    exact ih (min init (o + n))

private theorem freshListFirstStartFrom_map_scale
    (m : Nat) (xs : List (Nat × Nat)) (init : Nat) :
    freshListFirstStartFrom (m * init)
        (xs.map (freshScale m))
      = m * freshListFirstStartFrom init xs := by
  induction xs generalizing init with
  | nil => simp [freshListFirstStartFrom]
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    have hmin : min (m * init) (m * o)
        = m * min init o := Nat.mul_min_mul_left m init o
    simp only [List.map_cons, freshScale,
      freshListFirstStartFrom]
    rw [hmin]
    exact ih (min init o)

/-- Scaling every committee scales the latest start by
    exactly the factor. -/
theorem freshListStart_map_scale
    {m : Nat} {xs : List (Nat × Nat)} :
    freshListStart (xs.map (freshScale m))
      = m * freshListStart xs := by
  induction xs with
  | nil => simp [freshListStart]
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    simp only [List.map_cons, freshScale, freshListStart, ih,
      Nat.mul_max_mul_left]

/-- Scaling every committee scales the latest end by
    exactly the factor. -/
theorem freshListLastEnd_map_scale
    {m : Nat} {xs : List (Nat × Nat)} :
    freshListLastEnd (xs.map (freshScale m))
      = m * freshListLastEnd xs := by
  induction xs with
  | nil => simp [freshListLastEnd]
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    have hsum : m * o + m * n = m * (o + n) := by
      rw [Nat.mul_add]
    simp only [List.map_cons, freshScale, freshListLastEnd,
      ih, hsum, Nat.mul_max_mul_left]

/-- Scaling every committee scales the earliest end by
    exactly the factor. -/
theorem freshListEnd_map_scale
    {m : Nat} {xs : List (Nat × Nat)} :
    freshListEnd (xs.map (freshScale m))
      = m * freshListEnd xs := by
  cases xs with
  | nil => simp [freshListEnd]
  | cons a xs =>
    obtain ⟨o, n⟩ := a
    have h := freshListEndFrom_map_scale m xs (o + n)
    have hsum : m * o + m * n = m * (o + n) := by
      rw [Nat.mul_add]
    simp only [List.map_cons, freshScale, freshListEnd, hsum]
    exact h

/-- Scaling every committee scales the earliest start by
    exactly the factor. -/
theorem freshListFirstStart_map_scale
    {m : Nat} {xs : List (Nat × Nat)} :
    freshListFirstStart (xs.map (freshScale m))
      = m * freshListFirstStart xs := by
  cases xs with
  | nil => simp [freshListFirstStart]
  | cons a xs =>
    obtain ⟨o, n⟩ := a
    have h := freshListFirstStartFrom_map_scale m xs o
    simp only [List.map_cons, freshScale, freshListFirstStart]
    exact h

/-- Dilation law for one roster: scaling every offset and
    size by `m` scales each of the six counts by exactly
    `m`. -/
theorem freshList_counts_map_scale
    {m : Nat} {xs : List (Nat × Nat)} :
    freshListOverlapCount (xs.map (freshScale m))
        = m * freshListOverlapCount xs
    ∧ freshListSpanCount (xs.map (freshScale m))
        = m * freshListSpanCount xs
    ∧ freshListGapCount (xs.map (freshScale m))
        = m * freshListGapCount xs
    ∧ freshListLeftGapCount (xs.map (freshScale m))
        = m * freshListLeftGapCount xs
    ∧ freshListRightGapCount (xs.map (freshScale m))
        = m * freshListRightGapCount xs
    ∧ freshListSeparationCount (xs.map (freshScale m))
        = m * freshListSeparationCount xs := by
  have h1 := freshListStart_map_scale (m := m) (xs := xs)
  have h2 := freshListLastEnd_map_scale (m := m) (xs := xs)
  have h3 := freshListEnd_map_scale (m := m) (xs := xs)
  have h4 := freshListFirstStart_map_scale (m := m) (xs := xs)
  have hover : freshListOverlapCount (xs.map (freshScale m))
      = m * freshListOverlapCount xs := by
    simp only [freshListOverlapCount, h1, h3, Nat.mul_sub]
  have hspan : freshListSpanCount (xs.map (freshScale m))
      = m * freshListSpanCount xs := by
    simp only [freshListSpanCount, h2, h4, Nat.mul_sub]
  refine ⟨hover, hspan, ?_, ?_, ?_, ?_⟩
  · simp only [freshListGapCount, hover, hspan, Nat.mul_sub]
  · simp only [freshListLeftGapCount, h1, h4, Nat.mul_sub]
  · simp only [freshListRightGapCount, h2, h3, Nat.mul_sub]
  · simp only [freshListSeparationCount, h1, h3, Nat.mul_sub]

private theorem flatten_map_map_scale
    (m : Nat) (X : List (List (Nat × Nat))) :
    (X.map (fun xs => xs.map (freshScale m))).flatten
      = X.flatten.map (freshScale m) := by
  induction X with
  | nil => rfl
  | cons xs X ih =>
    simp only [List.map_cons, List.flatten_cons, ih,
      List.map_append]

/-- Dilation law for a whole batch: scaling every
    committee in every roster by `m` scales each of the
    six merged counts by exactly `m`. -/
theorem freshList_counts_flatten_map_scale
    {m : Nat} {X : List (List (Nat × Nat))} :
    freshListOverlapCount
          (X.map (fun xs => xs.map (freshScale m))).flatten
        = m * freshListOverlapCount X.flatten
    ∧ freshListSpanCount
          (X.map (fun xs => xs.map (freshScale m))).flatten
        = m * freshListSpanCount X.flatten
    ∧ freshListGapCount
          (X.map (fun xs => xs.map (freshScale m))).flatten
        = m * freshListGapCount X.flatten
    ∧ freshListLeftGapCount
          (X.map (fun xs => xs.map (freshScale m))).flatten
        = m * freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount
          (X.map (fun xs => xs.map (freshScale m))).flatten
        = m * freshListRightGapCount X.flatten
    ∧ freshListSeparationCount
          (X.map (fun xs => xs.map (freshScale m))).flatten
        = m * freshListSeparationCount X.flatten := by
  rw [flatten_map_map_scale]
  exact freshList_counts_map_scale

/-- A positive unit change cannot create or destroy an
    overlap verdict: scaled overlap is zero iff the
    original overlap is zero. -/
theorem freshListOverlapCount_map_scale_eq_zero_iff
    {m : Nat} {xs : List (Nat × Nat)} (hm : 0 < m) :
    freshListOverlapCount (xs.map (freshScale m)) = 0
      ↔ freshListOverlapCount xs = 0 := by
  rw [freshList_counts_map_scale.1, Nat.mul_eq_zero]
  omega

/-- A positive unit change cannot create or destroy a
    separation verdict: scaled separation is zero iff the
    original separation is zero. -/
theorem freshListSeparationCount_map_scale_eq_zero_iff
    {m : Nat} {xs : List (Nat × Nat)} (hm : 0 < m) :
    freshListSeparationCount (xs.map (freshScale m)) = 0
      ↔ freshListSeparationCount xs = 0 := by
  rw [freshList_counts_map_scale.2.2.2.2.2, Nat.mul_eq_zero]
  omega

/-- Honest limits, concretely: scaling by 3 triples every
    count, so raw counts are not unit-invariant, and
    scaling by 0 collapses overlap and span to 0 although
    the originals are 3 and 7. -/
theorem fresh_signer_list_flatten_dilation_concrete :
    freshListOverlapCount [[(0, 5)], [(2, 5)]].flatten = 3
    ∧ freshListSpanCount [[(0, 5)], [(2, 5)]].flatten = 7
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshScale 3))).flatten = 9
    ∧ freshListSpanCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshScale 3))).flatten = 21
    ∧ freshListGapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshScale 3))).flatten = 12
    ∧ freshListLeftGapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshScale 3))).flatten = 6
    ∧ freshListRightGapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshScale 3))).flatten = 6
    ∧ freshListSeparationCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshScale 3))).flatten = 0
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshScale 0))).flatten = 0
    ∧ freshListSpanCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshScale 0))).flatten = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshListStart_map_scale
#print axioms freshListLastEnd_map_scale
#print axioms freshListEnd_map_scale
#print axioms freshListFirstStart_map_scale
#print axioms freshList_counts_map_scale
#print axioms freshList_counts_flatten_map_scale
#print axioms freshListOverlapCount_map_scale_eq_zero_iff
#print axioms freshListSeparationCount_map_scale_eq_zero_iff
#print axioms fresh_signer_list_flatten_dilation_concrete
