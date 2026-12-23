import FreshSignerListFlattenNormalisationGate

/-! Phase 299: Fresh-signer list flatten translation
gate — Phases 295-298 proved regrouping, enlarging,
squeezing, and normalisation laws for the six merged
counts. Phase 299 proves translation invariance: shifting
every committee's offset by the same amount `k`
(`freshShift`) moves all four endpoints — earliest start,
latest start, earliest end, latest end — by exactly `k`
(`freshListFirstStart_map_shift`,
`freshListStart_map_shift`, `freshListEnd_map_shift`,
`freshListLastEnd_map_shift`), so all six counts
(overlap, span, gap, left, right, separation) are exactly
unchanged (`freshList_counts_map_shift`), for a single
roster and for a whole flattened batch
(`freshList_counts_flatten_map_shift`). The counts measure
only relative disagreement; no choice of origin or epoch
can inflate or deflate a merged report.

Honest limits, proved concretely
(`fresh_signer_list_flatten_translation_concrete`): the
same invariance means the counts cannot certify absolute
position — offsets 0, 2 (size 5) and offsets 100, 102
(size 5) both give overlap 3, span 7, gap 4, left 2,
right 2, separation 0, although their earliest starts
are 0 and 100, so which epoch or namespace a batch sits
in must be audited separately. Exact seat arithmetic
only: ids are deterministic from the certificate, so a
common id is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. -/

/-- Shift a committee `(offset, size)` by `k` seats,
    keeping its size. -/
def freshShift (k : Nat) (c : Nat × Nat) : Nat × Nat :=
  (c.1 + k, c.2)

private theorem freshListEndFrom_map_shift
    (k : Nat) (xs : List (Nat × Nat)) (init : Nat) :
    freshListEndFrom (init + k) (xs.map (freshShift k))
      = freshListEndFrom init xs + k := by
  induction xs generalizing init with
  | nil => simp [freshListEndFrom]
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    have hmin : min (init + k) (o + k + n)
        = min init (o + n) + k := by omega
    simp only [List.map_cons, freshShift, freshListEndFrom]
    rw [hmin]
    exact ih (min init (o + n))

private theorem freshListFirstStartFrom_map_shift
    (k : Nat) (xs : List (Nat × Nat)) (init : Nat) :
    freshListFirstStartFrom (init + k)
        (xs.map (freshShift k))
      = freshListFirstStartFrom init xs + k := by
  induction xs generalizing init with
  | nil => simp [freshListFirstStartFrom]
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    have hmin : min (init + k) (o + k)
        = min init o + k := by omega
    simp only [List.map_cons, freshShift,
      freshListFirstStartFrom]
    rw [hmin]
    exact ih (min init o)

/-- Shifting every committee moves the latest start by
    exactly the shift. -/
theorem freshListStart_map_shift
    {k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListStart (xs.map (freshShift k))
      = freshListStart xs + k := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    by_cases htail : xs = []
    · subst htail
      simp [freshShift, freshListStart]
    · have h := ih htail
      simp only [List.map_cons, freshShift, freshListStart]
      omega

/-- Shifting every committee moves the latest end by
    exactly the shift. -/
theorem freshListLastEnd_map_shift
    {k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListLastEnd (xs.map (freshShift k))
      = freshListLastEnd xs + k := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons a xs ih =>
    obtain ⟨o, n⟩ := a
    by_cases htail : xs = []
    · subst htail
      simp [freshShift, freshListLastEnd]
      omega
    · have h := ih htail
      simp only [List.map_cons, freshShift,
        freshListLastEnd]
      omega

/-- Shifting every committee moves the earliest end by
    exactly the shift. -/
theorem freshListEnd_map_shift
    {k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListEnd (xs.map (freshShift k))
      = freshListEnd xs + k := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a xs =>
    obtain ⟨o, n⟩ := a
    have h := freshListEndFrom_map_shift k xs (o + n)
    simp only [List.map_cons, freshShift, freshListEnd]
    have hinit : o + k + n = (o + n) + k := by omega
    rw [hinit]
    exact h

/-- Shifting every committee moves the earliest start by
    exactly the shift. -/
theorem freshListFirstStart_map_shift
    {k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListFirstStart (xs.map (freshShift k))
      = freshListFirstStart xs + k := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a xs =>
    obtain ⟨o, n⟩ := a
    have h := freshListFirstStartFrom_map_shift k xs o
    simp only [List.map_cons, freshShift,
      freshListFirstStart]
    exact h

/-- Translation invariance for one roster: shifting every
    offset by `k` changes none of the six counts. -/
theorem freshList_counts_map_shift
    {k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListOverlapCount (xs.map (freshShift k))
        = freshListOverlapCount xs
    ∧ freshListSpanCount (xs.map (freshShift k))
        = freshListSpanCount xs
    ∧ freshListGapCount (xs.map (freshShift k))
        = freshListGapCount xs
    ∧ freshListLeftGapCount (xs.map (freshShift k))
        = freshListLeftGapCount xs
    ∧ freshListRightGapCount (xs.map (freshShift k))
        = freshListRightGapCount xs
    ∧ freshListSeparationCount (xs.map (freshShift k))
        = freshListSeparationCount xs := by
  have h1 := freshListStart_map_shift (k := k) hxs
  have h2 := freshListLastEnd_map_shift (k := k) hxs
  have h3 := freshListEnd_map_shift (k := k) hxs
  have h4 := freshListFirstStart_map_shift (k := k) hxs
  simp only [freshListOverlapCount, freshListSpanCount,
    freshListGapCount, freshListLeftGapCount,
    freshListRightGapCount, freshListSeparationCount,
    h1, h2, h3, h4]
  omega

private theorem flatten_map_map_shift
    (k : Nat) (X : List (List (Nat × Nat))) :
    (X.map (fun xs => xs.map (freshShift k))).flatten
      = X.flatten.map (freshShift k) := by
  induction X with
  | nil => rfl
  | cons xs X ih =>
    simp only [List.map_cons, List.flatten_cons, ih,
      List.map_append]

/-- Translation invariance for a whole batch: shifting
    every committee in every roster by `k` changes none
    of the six merged counts. -/
theorem freshList_counts_flatten_map_shift
    {k : Nat} {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount
          (X.map (fun xs => xs.map (freshShift k))).flatten
        = freshListOverlapCount X.flatten
    ∧ freshListSpanCount
          (X.map (fun xs => xs.map (freshShift k))).flatten
        = freshListSpanCount X.flatten
    ∧ freshListGapCount
          (X.map (fun xs => xs.map (freshShift k))).flatten
        = freshListGapCount X.flatten
    ∧ freshListLeftGapCount
          (X.map (fun xs => xs.map (freshShift k))).flatten
        = freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount
          (X.map (fun xs => xs.map (freshShift k))).flatten
        = freshListRightGapCount X.flatten
    ∧ freshListSeparationCount
          (X.map (fun xs => xs.map (freshShift k))).flatten
        = freshListSeparationCount X.flatten := by
  rw [flatten_map_map_shift]
  exact freshList_counts_map_shift hne

/-- Honest limits, concretely: offsets 0, 2 and offsets
    100, 102 (size 5) give identical six counts although
    their earliest starts differ, so the counts never
    certify absolute position or epoch. -/
theorem fresh_signer_list_flatten_translation_concrete :
    freshListFirstStart [[(0, 5)], [(2, 5)]].flatten = 0
    ∧ freshListFirstStart [[(100, 5)], [(102, 5)]].flatten
        = 100
    ∧ freshListOverlapCount [[(0, 5)], [(2, 5)]].flatten = 3
    ∧ freshListSpanCount [[(0, 5)], [(2, 5)]].flatten = 7
    ∧ freshListGapCount [[(0, 5)], [(2, 5)]].flatten = 4
    ∧ freshListLeftGapCount [[(0, 5)], [(2, 5)]].flatten = 2
    ∧ freshListRightGapCount [[(0, 5)], [(2, 5)]].flatten = 2
    ∧ freshListSeparationCount [[(0, 5)], [(2, 5)]].flatten
        = 0
    ∧ freshListOverlapCount
        [[(100, 5)], [(102, 5)]].flatten = 3
    ∧ freshListSpanCount [[(100, 5)], [(102, 5)]].flatten = 7
    ∧ freshListGapCount [[(100, 5)], [(102, 5)]].flatten = 4
    ∧ freshListLeftGapCount
        [[(100, 5)], [(102, 5)]].flatten = 2
    ∧ freshListRightGapCount
        [[(100, 5)], [(102, 5)]].flatten = 2
    ∧ freshListSeparationCount
        [[(100, 5)], [(102, 5)]].flatten = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

#print axioms freshListStart_map_shift
#print axioms freshListLastEnd_map_shift
#print axioms freshListEnd_map_shift
#print axioms freshListFirstStart_map_shift
#print axioms freshList_counts_map_shift
#print axioms freshList_counts_flatten_map_shift
#print axioms fresh_signer_list_flatten_translation_concrete
