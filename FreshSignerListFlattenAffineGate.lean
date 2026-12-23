import FreshSignerListFlattenDilationGate

/-! Phase 301: Fresh-signer list flatten affine gate —
Phase 299 proved translation invariance (shift `k` changes
no count) and Phase 300 proved the dilation law (scale
`m` multiplies every count by `m`). Phase 301 composes
them: the affine reparameterisation `freshAffine m k`
(offset `o ↦ m*o + k`, size `n ↦ m*n` — a change of seat
unit together with a change of origin) moves all four
endpoints to `m * endpoint + k`
(`freshListStart_map_affine`,
`freshListLastEnd_map_affine`, `freshListEnd_map_affine`,
`freshListFirstStart_map_affine`), so each of the six
counts is scaled by exactly `m` and the shift `k` is
invisible to them (`freshList_counts_map_affine`), for a
single roster and for a whole flattened batch
(`freshList_counts_flatten_map_affine`). For `m > 0` an
affine change of unit and origin therefore cannot create
or destroy an overlap or separation verdict
(`freshListOverlapCount_map_affine_eq_zero_iff`,
`freshListSeparationCount_map_affine_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_concrete`): the counts
see neither the origin nor, beyond the factor `m`, the
unit — offsets 0, 2 (size 5) under `m = 3, k = 100` give
exactly triple the original counts although the batch now
sits at offset 100; composition order matters, since
scaling after shifting (`o ↦ m*(o+k)`) lands at a
different absolute position (300, not 100) with the same
counts, so absolute position is still not certified; and
`m = 0` collapses the whole batch to a single point at
`k`, overlap and span 0, destroying all information.
Exact seat arithmetic only: ids are deterministic from
the certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. -/

/-- Affine reparameterisation of a committee `(offset,
    size)`: scale by `m`, then shift by `k`. -/
def freshAffine (m k : Nat) (c : Nat × Nat) : Nat × Nat :=
  (m * c.1 + k, m * c.2)

theorem freshAffine_eq_shift_scale (m k : Nat)
    (c : Nat × Nat) :
    freshAffine m k c = freshShift k (freshScale m c) := rfl

theorem map_freshAffine (m k : Nat)
    (xs : List (Nat × Nat)) :
    xs.map (freshAffine m k)
      = (xs.map (freshScale m)).map (freshShift k) := by
  rw [List.map_map]
  rfl

private theorem map_scale_ne_nil {m : Nat}
    {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    xs.map (freshScale m) ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a xs => simp

/-- An affine change moves the latest start to
    `m * start + k`. -/
theorem freshListStart_map_affine
    {m k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListStart (xs.map (freshAffine m k))
      = m * freshListStart xs + k := by
  rw [map_freshAffine,
    freshListStart_map_shift (map_scale_ne_nil hxs),
    freshListStart_map_scale]

/-- An affine change moves the latest end to
    `m * lastEnd + k`. -/
theorem freshListLastEnd_map_affine
    {m k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListLastEnd (xs.map (freshAffine m k))
      = m * freshListLastEnd xs + k := by
  rw [map_freshAffine,
    freshListLastEnd_map_shift (map_scale_ne_nil hxs),
    freshListLastEnd_map_scale]

/-- An affine change moves the earliest end to
    `m * end + k`. -/
theorem freshListEnd_map_affine
    {m k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListEnd (xs.map (freshAffine m k))
      = m * freshListEnd xs + k := by
  rw [map_freshAffine,
    freshListEnd_map_shift (map_scale_ne_nil hxs),
    freshListEnd_map_scale]

/-- An affine change moves the earliest start to
    `m * firstStart + k`. -/
theorem freshListFirstStart_map_affine
    {m k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListFirstStart (xs.map (freshAffine m k))
      = m * freshListFirstStart xs + k := by
  rw [map_freshAffine,
    freshListFirstStart_map_shift (map_scale_ne_nil hxs),
    freshListFirstStart_map_scale]

/-- Affine law for one roster: scaling by `m` and
    shifting by `k` scales each of the six counts by
    exactly `m`; `k` is invisible to them. -/
theorem freshList_counts_map_affine
    {m k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListOverlapCount (xs.map (freshAffine m k))
        = m * freshListOverlapCount xs
    ∧ freshListSpanCount (xs.map (freshAffine m k))
        = m * freshListSpanCount xs
    ∧ freshListGapCount (xs.map (freshAffine m k))
        = m * freshListGapCount xs
    ∧ freshListLeftGapCount (xs.map (freshAffine m k))
        = m * freshListLeftGapCount xs
    ∧ freshListRightGapCount (xs.map (freshAffine m k))
        = m * freshListRightGapCount xs
    ∧ freshListSeparationCount (xs.map (freshAffine m k))
        = m * freshListSeparationCount xs := by
  rw [map_freshAffine]
  have hshift := freshList_counts_map_shift
    (k := k) (xs := xs.map (freshScale m))
    (map_scale_ne_nil hxs)
  have hscale := freshList_counts_map_scale
    (m := m) (xs := xs)
  exact ⟨by rw [hshift.1, hscale.1],
    by rw [hshift.2.1, hscale.2.1],
    by rw [hshift.2.2.1, hscale.2.2.1],
    by rw [hshift.2.2.2.1, hscale.2.2.2.1],
    by rw [hshift.2.2.2.2.1, hscale.2.2.2.2.1],
    by rw [hshift.2.2.2.2.2, hscale.2.2.2.2.2]⟩

private theorem flatten_map_map_affine
    (m k : Nat) (X : List (List (Nat × Nat))) :
    (X.map (fun xs => xs.map (freshAffine m k))).flatten
      = X.flatten.map (freshAffine m k) := by
  induction X with
  | nil => rfl
  | cons xs X ih =>
    simp only [List.map_cons, List.flatten_cons, ih,
      List.map_append]

/-- Affine law for a whole batch: scaling and shifting
    every committee in every roster scales each of the
    six merged counts by exactly `m`, shift invisible. -/
theorem freshList_counts_flatten_map_affine
    {m k : Nat} {X : List (List (Nat × Nat))}
    (hne : X.flatten ≠ []) :
    freshListOverlapCount
          (X.map (fun xs => xs.map (freshAffine m k))).flatten
        = m * freshListOverlapCount X.flatten
    ∧ freshListSpanCount
          (X.map (fun xs => xs.map (freshAffine m k))).flatten
        = m * freshListSpanCount X.flatten
    ∧ freshListGapCount
          (X.map (fun xs => xs.map (freshAffine m k))).flatten
        = m * freshListGapCount X.flatten
    ∧ freshListLeftGapCount
          (X.map (fun xs => xs.map (freshAffine m k))).flatten
        = m * freshListLeftGapCount X.flatten
    ∧ freshListRightGapCount
          (X.map (fun xs => xs.map (freshAffine m k))).flatten
        = m * freshListRightGapCount X.flatten
    ∧ freshListSeparationCount
          (X.map (fun xs => xs.map (freshAffine m k))).flatten
        = m * freshListSeparationCount X.flatten := by
  rw [flatten_map_map_affine]
  exact freshList_counts_map_affine hne

/-- A positive affine change cannot create or destroy an
    overlap verdict. -/
theorem freshListOverlapCount_map_affine_eq_zero_iff
    {m k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ [])
    (hm : 0 < m) :
    freshListOverlapCount (xs.map (freshAffine m k)) = 0
      ↔ freshListOverlapCount xs = 0 := by
  rw [(freshList_counts_map_affine hxs).1, Nat.mul_eq_zero]
  omega

/-- A positive affine change cannot create or destroy a
    separation verdict. -/
theorem freshListSeparationCount_map_affine_eq_zero_iff
    {m k : Nat} {xs : List (Nat × Nat)} (hxs : xs ≠ [])
    (hm : 0 < m) :
    freshListSeparationCount (xs.map (freshAffine m k)) = 0
      ↔ freshListSeparationCount xs = 0 := by
  rw [(freshList_counts_map_affine hxs).2.2.2.2.2,
    Nat.mul_eq_zero]
  omega

/-- Honest limits, concretely: `m = 3, k = 100` triples
    every count while moving the batch to offset 100;
    scaling after shifting lands at 300 with the same
    overlap, so absolute position is not certified; and
    `m = 0` collapses overlap and span to 0. -/
theorem fresh_signer_list_flatten_affine_concrete :
    freshListFirstStart
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshAffine 3 100))).flatten
        = 100
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshAffine 3 100))).flatten = 9
    ∧ freshListSpanCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshAffine 3 100))).flatten = 21
    ∧ freshListGapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshAffine 3 100))).flatten = 12
    ∧ freshListLeftGapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshAffine 3 100))).flatten = 6
    ∧ freshListRightGapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshAffine 3 100))).flatten = 6
    ∧ freshListSeparationCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshAffine 3 100))).flatten = 0
    ∧ freshListFirstStart
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => (xs.map (freshShift 100)).map
            (freshScale 3))).flatten = 300
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => (xs.map (freshShift 100)).map
            (freshScale 3))).flatten = 9
    ∧ freshListOverlapCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshAffine 0 100))).flatten = 0
    ∧ freshListSpanCount
        ([[(0, 5)], [(2, 5)]].map
          (fun xs => xs.map (freshAffine 0 100))).flatten
        = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

#print axioms freshAffine_eq_shift_scale
#print axioms map_freshAffine
#print axioms freshListStart_map_affine
#print axioms freshListLastEnd_map_affine
#print axioms freshListEnd_map_affine
#print axioms freshListFirstStart_map_affine
#print axioms freshList_counts_map_affine
#print axioms freshList_counts_flatten_map_affine
#print axioms freshListOverlapCount_map_affine_eq_zero_iff
#print axioms freshListSeparationCount_map_affine_eq_zero_iff
#print axioms fresh_signer_list_flatten_affine_concrete
