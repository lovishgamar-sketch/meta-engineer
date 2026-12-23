import FreshSignerListGapMonotonicityGate

/-! Phase 288: Fresh-signer list gap append gate —
Phase 287 proved each gap component (left shift, right
extension, separation) is monotone under enlarging the
committee list. Phase 288 gives the exact composition
law for merging two rosters: the extrema of an append
are the max/min of the two sides' extrema
(`freshListStart_append`, `freshListFirstStart_append`,
`freshListEnd_append`, `freshListLastEnd_append`), so
each merged component is determined exactly by the two
sides' extrema (`freshListLeftGapCount_append`,
`freshListRightGapCount_append`,
`freshListSeparationCount_append`). Merging is
commutative for all three components
(`freshListLeftGapCount_append_comm` and siblings), and
each side's components never exceed the merged ones
(`freshList_gap_components_le_append_left`,
`freshList_gap_components_le_append_right`).

Honest limits, proved concretely
(`fresh_signer_list_gap_append_concrete`): merging two
internally unanimous singleton rosters at offsets 0 and
10 (size 5), each with all components zero, creates left
10, right 10, separation 5 — the merged component is
neither the max nor the sum of the two sides'
components, so per-roster component reports alone cannot
certify the merged disagreement; the extrema are needed.
Conversely merging an interior committee changes
nothing. Exact seat arithmetic only: ids are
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

/-- The latest start of a merged roster is the later of
    the two sides' latest starts. -/
theorem freshListStart_append
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListStart (xs ++ ys)
      = max (freshListStart xs) (freshListStart ys) := by
  have hne : xs ++ ys ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hxs
    | cons c cs => simp
  obtain ⟨a, ha, haeq⟩ := exists_freshListStart hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListStart hys
  obtain ⟨d, hd, hdeq⟩ := exists_freshListStart hne
  have h1 : freshListStart xs
      ≤ freshListStart (xs ++ ys) := by
    rw [← haeq]
    exact le_freshListStart (List.mem_append_left ys ha)
  have h2 : freshListStart ys
      ≤ freshListStart (xs ++ ys) := by
    rw [← hbeq]
    exact le_freshListStart (List.mem_append_right xs hb)
  have h3 : freshListStart (xs ++ ys)
      ≤ max (freshListStart xs) (freshListStart ys) := by
    rw [← hdeq]
    rcases List.mem_append.mp hd with hd | hd
    · have := le_freshListStart hd; omega
    · have := le_freshListStart hd; omega
  omega

/-- The earliest start of a merged roster is the earlier
    of the two sides' earliest starts. -/
theorem freshListFirstStart_append
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListFirstStart (xs ++ ys)
      = min (freshListFirstStart xs)
          (freshListFirstStart ys) := by
  have hne : xs ++ ys ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hxs
    | cons c cs => simp
  obtain ⟨a, ha, haeq⟩ := exists_freshListFirstStart hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListFirstStart hys
  obtain ⟨d, hd, hdeq⟩ := exists_freshListFirstStart hne
  have h1 : freshListFirstStart (xs ++ ys)
      ≤ freshListFirstStart xs := by
    rw [← haeq]
    exact freshListFirstStart_le_of_mem
      (List.mem_append_left ys ha)
  have h2 : freshListFirstStart (xs ++ ys)
      ≤ freshListFirstStart ys := by
    rw [← hbeq]
    exact freshListFirstStart_le_of_mem
      (List.mem_append_right xs hb)
  have h3 : min (freshListFirstStart xs)
        (freshListFirstStart ys)
      ≤ freshListFirstStart (xs ++ ys) := by
    rw [← hdeq]
    rcases List.mem_append.mp hd with hd | hd
    · have := freshListFirstStart_le_of_mem hd; omega
    · have := freshListFirstStart_le_of_mem hd; omega
  omega

/-- The earliest end of a merged roster is the earlier of
    the two sides' earliest ends. -/
theorem freshListEnd_append
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListEnd (xs ++ ys)
      = min (freshListEnd xs) (freshListEnd ys) := by
  have hne : xs ++ ys ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hxs
    | cons c cs => simp
  obtain ⟨a, ha, haeq⟩ := exists_freshListEnd hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListEnd hys
  obtain ⟨d, hd, hdeq⟩ := exists_freshListEnd hne
  have h1 : freshListEnd (xs ++ ys)
      ≤ freshListEnd xs := by
    rw [← haeq]
    exact freshListEnd_le_of_mem
      (List.mem_append_left ys ha)
  have h2 : freshListEnd (xs ++ ys)
      ≤ freshListEnd ys := by
    rw [← hbeq]
    exact freshListEnd_le_of_mem
      (List.mem_append_right xs hb)
  have h3 : min (freshListEnd xs) (freshListEnd ys)
      ≤ freshListEnd (xs ++ ys) := by
    rw [← hdeq]
    rcases List.mem_append.mp hd with hd | hd
    · have := freshListEnd_le_of_mem hd; omega
    · have := freshListEnd_le_of_mem hd; omega
  omega

/-- The latest end of a merged roster is the later of the
    two sides' latest ends. -/
theorem freshListLastEnd_append
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListLastEnd (xs ++ ys)
      = max (freshListLastEnd xs)
          (freshListLastEnd ys) := by
  have hne : xs ++ ys ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hxs
    | cons c cs => simp
  obtain ⟨a, ha, haeq⟩ := exists_freshListLastEnd hxs
  obtain ⟨b, hb, hbeq⟩ := exists_freshListLastEnd hys
  obtain ⟨d, hd, hdeq⟩ := exists_freshListLastEnd hne
  have h1 : freshListLastEnd xs
      ≤ freshListLastEnd (xs ++ ys) := by
    rw [← haeq]
    exact le_freshListLastEnd (List.mem_append_left ys ha)
  have h2 : freshListLastEnd ys
      ≤ freshListLastEnd (xs ++ ys) := by
    rw [← hbeq]
    exact le_freshListLastEnd (List.mem_append_right xs hb)
  have h3 : freshListLastEnd (xs ++ ys)
      ≤ max (freshListLastEnd xs)
          (freshListLastEnd ys) := by
    rw [← hdeq]
    rcases List.mem_append.mp hd with hd | hd
    · have := le_freshListLastEnd hd; omega
    · have := le_freshListLastEnd hd; omega
  omega

/-- Exact merged left shift, from the two sides'
    extrema. -/
theorem freshListLeftGapCount_append
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListLeftGapCount (xs ++ ys)
      = max (freshListStart xs) (freshListStart ys)
        - min (freshListFirstStart xs)
            (freshListFirstStart ys) := by
  simp only [freshListLeftGapCount,
    freshListStart_append hxs hys,
    freshListFirstStart_append hxs hys]

/-- Exact merged right extension, from the two sides'
    extrema. -/
theorem freshListRightGapCount_append
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListRightGapCount (xs ++ ys)
      = max (freshListLastEnd xs) (freshListLastEnd ys)
        - min (freshListEnd xs) (freshListEnd ys) := by
  simp only [freshListRightGapCount,
    freshListLastEnd_append hxs hys,
    freshListEnd_append hxs hys]

/-- Exact merged separation, from the two sides'
    extrema. -/
theorem freshListSeparationCount_append
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    freshListSeparationCount (xs ++ ys)
      = max (freshListStart xs) (freshListStart ys)
        - min (freshListEnd xs) (freshListEnd ys) := by
  simp only [freshListSeparationCount,
    freshListStart_append hxs hys,
    freshListEnd_append hxs hys]

/-- Merging rosters in either order gives the same left
    shift. -/
theorem freshListLeftGapCount_append_comm
    {xs ys : List (Nat × Nat)} :
    freshListLeftGapCount (xs ++ ys)
      = freshListLeftGapCount (ys ++ xs) := by
  by_cases hxs : xs = []
  · subst hxs; simp
  · have hne : xs ++ ys ≠ [] := by
      cases xs with
      | nil => exact absurd rfl hxs
      | cons c cs => simp
    exact freshListLeftGapCount_eq_of_mem_iff hne
      (fun c => by simp [List.mem_append, or_comm])

/-- Merging rosters in either order gives the same right
    extension. -/
theorem freshListRightGapCount_append_comm
    {xs ys : List (Nat × Nat)} :
    freshListRightGapCount (xs ++ ys)
      = freshListRightGapCount (ys ++ xs) := by
  by_cases hxs : xs = []
  · subst hxs; simp
  · have hne : xs ++ ys ≠ [] := by
      cases xs with
      | nil => exact absurd rfl hxs
      | cons c cs => simp
    exact freshListRightGapCount_eq_of_mem_iff hne
      (fun c => by simp [List.mem_append, or_comm])

/-- Merging rosters in either order gives the same
    separation. -/
theorem freshListSeparationCount_append_comm
    {xs ys : List (Nat × Nat)} :
    freshListSeparationCount (xs ++ ys)
      = freshListSeparationCount (ys ++ xs) := by
  by_cases hxs : xs = []
  · subst hxs; simp
  · have hne : xs ++ ys ≠ [] := by
      cases xs with
      | nil => exact absurd rfl hxs
      | cons c cs => simp
    exact freshListSeparationCount_eq_of_mem_iff hne
      (fun c => by simp [List.mem_append, or_comm])

/-- The left roster's components never exceed the merged
    roster's. -/
theorem freshList_gap_components_le_append_left
    {xs ys : List (Nat × Nat)} (hxs : xs ≠ []) :
    freshListLeftGapCount xs
        ≤ freshListLeftGapCount (xs ++ ys)
    ∧ freshListRightGapCount xs
        ≤ freshListRightGapCount (xs ++ ys)
    ∧ freshListSeparationCount xs
        ≤ freshListSeparationCount (xs ++ ys) :=
  ⟨freshListLeftGapCount_le_of_subset hxs
      (fun _ hc => List.mem_append_left ys hc),
    freshListRightGapCount_le_of_subset hxs
      (fun _ hc => List.mem_append_left ys hc),
    freshListSeparationCount_le_of_subset hxs
      (fun _ hc => List.mem_append_left ys hc)⟩

/-- The right roster's components never exceed the merged
    roster's. -/
theorem freshList_gap_components_le_append_right
    {xs ys : List (Nat × Nat)} (hys : ys ≠ []) :
    freshListLeftGapCount ys
        ≤ freshListLeftGapCount (xs ++ ys)
    ∧ freshListRightGapCount ys
        ≤ freshListRightGapCount (xs ++ ys)
    ∧ freshListSeparationCount ys
        ≤ freshListSeparationCount (xs ++ ys) :=
  ⟨freshListLeftGapCount_le_of_subset hys
      (fun _ hc => List.mem_append_right xs hc),
    freshListRightGapCount_le_of_subset hys
      (fun _ hc => List.mem_append_right xs hc),
    freshListSeparationCount_le_of_subset hys
      (fun _ hc => List.mem_append_right xs hc)⟩

/-- Honest limits, concretely: merging the unanimous
    singletons at offsets 0 and 10 (size 5), each with
    all components zero, creates left 10, right 10,
    separation 5 — neither max nor sum of the sides'
    components; merging an interior committee into
    offsets 0 and 2 changes nothing. -/
theorem fresh_signer_list_gap_append_concrete :
    freshListLeftGapCount [(0, 5)] = 0
    ∧ freshListLeftGapCount [(10, 5)] = 0
    ∧ freshListLeftGapCount ([(0, 5)] ++ [(10, 5)]) = 10
    ∧ freshListRightGapCount ([(0, 5)] ++ [(10, 5)]) = 10
    ∧ freshListSeparationCount ([(0, 5)] ++ [(10, 5)])
        = 5
    ∧ freshListLeftGapCount ([(0, 5), (2, 5)] ++ [(1, 5)])
        = 2
    ∧ freshListRightGapCount ([(0, 5), (2, 5)] ++ [(1, 5)])
        = 2
    ∧ freshListSeparationCount
        ([(0, 5), (2, 5)] ++ [(1, 5)]) = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms freshListStart_append
#print axioms freshListFirstStart_append
#print axioms freshListEnd_append
#print axioms freshListLastEnd_append
#print axioms freshListLeftGapCount_append
#print axioms freshListRightGapCount_append
#print axioms freshListSeparationCount_append
#print axioms freshListLeftGapCount_append_comm
#print axioms freshListRightGapCount_append_comm
#print axioms freshListSeparationCount_append_comm
#print axioms freshList_gap_components_le_append_left
#print axioms freshList_gap_components_le_append_right
#print axioms fresh_signer_list_gap_append_concrete
