import StageOrderGate

/-! Phase 228: Stage refinement gate — splitting
one stage, or merging two stage reports, cannot
change the complete claim.

Phase 226 pooled any finite stage list and Phase
227 showed reporting order is irrelevant. A
reporter could still try granularity: cut one
stage into two stages judged at the same fraction,
or present two separately staged reports and merge
them, hoping the rescaling in `stageNum`/`stageDen`
quotes something stronger. Phase 228 closes that.

Merging is exact composition: pooled trials,
common denominator and earned numerator of an
appended stage list are determined by the two
halves (`stageTrials_append`, `stageDen_append`,
`stageNum_append`), disjointness of a merge is
exactly disjointness inside each half plus no
accepted task shared across the halves
(`stageDisjoint_append`, `stageDisjoint_append_cross`),
and the merged complete claim is the cross-rescaled
combination of the two halves, at-least and strict
(`pairedFraction_stage_list_append`,
`pairedStrict_stage_list_append`).

Splitting is exact refinement: cutting the head
stage `(p, q, a ++ b)` into `(p, q, a)` and
`(p, q, b)` leaves the pooled trials identical
(`stageTrials_split_head`) and the quoted fraction
cross-multiplicatively identical
(`stage_split_cross`), so with positive denominators
the complete at-least and strict verdicts before
and after the cut are equivalent
(`pairedFraction_stage_split_head_iff`,
`pairedStrict_stage_split_head_iff`). Finer cuts
quote the same claim, never a stronger one.

Honest limits, proved: refinement does not create
the hypotheses. If the two halves of a cut share
an accepted task, the split stage list is not
disjoint (`stage_split_shared_task_not_disjoint`),
so a cut cannot launder task reuse into two
apparently separate stages; and a merge that is
disjoint really had no cross-half reuse to hide
(`stageDisjoint_append_cross`). Whether each
sub-stage meets its own fraction, that the stage
list really is every trial run, each part was
judged on the same sealed tasks, one honest spend
unit, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has
been run against one, and no lower-cost, margin,
or superiority claim is made. -/

/-- Merging two stage reports pools their trials. -/
theorem stageTrials_append
    (xs ys : List (Nat × Nat × List Trial)) :
    stageTrials (xs ++ ys)
      = stageTrials xs ++ stageTrials ys := by
  induction xs with
  | nil => simp [stageTrials]
  | cons x rest ih =>
    simp only [List.cons_append, stageTrials, ih,
      List.append_assoc]

/-- Merging two stage reports multiplies their
    common denominators. -/
theorem stageDen_append
    (xs ys : List (Nat × Nat × List Trial)) :
    stageDen (xs ++ ys)
      = stageDen xs * stageDen ys := by
  induction xs with
  | nil => simp [stageDen]
  | cons x rest ih =>
    simp only [List.cons_append, stageDen, ih]
    ac_rfl

/-- Merging two stage reports cross-rescales their
    earned numerators: each half's numerator is
    scaled by the other half's denominator. -/
theorem stageNum_append
    (xs ys : List (Nat × Nat × List Trial)) :
    stageNum (xs ++ ys)
      = stageNum xs * stageDen ys
        + stageDen xs * stageNum ys := by
  induction xs with
  | nil => simp [stageNum, stageDen]
  | cons x rest ih =>
    obtain ⟨p, q, a⟩ := x
    simp only [List.cons_append, stageNum, stageDen,
      ih, stageDen_append, Nat.mul_add, Nat.add_mul]
    ac_rfl

/-- A merge is disjoint if each half is disjoint
    and no accepted task is shared across halves. -/
theorem stageDisjoint_append
    {xs ys : List (Nat × Nat × List Trial)}
    (hxs : stageDisjoint xs)
    (hys : stageDisjoint ys)
    (hcross : ∀ x ∈ xs, ∀ y ∈ ys,
      ∀ t ∈ x.2.2.flatMap Trial.acceptedTasks,
        t ∉ y.2.2.flatMap Trial.acceptedTasks) :
    stageDisjoint (xs ++ ys) := by
  induction xs with
  | nil => simpa using hys
  | cons x rest ih =>
    rw [List.cons_append]
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro z hz
      rw [List.mem_append] at hz
      cases hz with
      | inl hz =>
        exact (List.pairwise_cons.mp hxs).1 z hz
      | inr hz =>
        exact hcross x (by simp) z hz
    · exact ih (List.pairwise_cons.mp hxs).2
        (fun u hu => hcross u (by simp [hu]))

/-- A disjoint merge really had no cross-half
    reuse: merging cannot hide a shared accepted
    task between the two reports. -/
theorem stageDisjoint_append_cross
    {xs ys : List (Nat × Nat × List Trial)}
    (h : stageDisjoint (xs ++ ys)) :
    ∀ x ∈ xs, ∀ y ∈ ys,
      ∀ t ∈ x.2.2.flatMap Trial.acceptedTasks,
        t ∉ y.2.2.flatMap Trial.acceptedTasks := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons x rest ih =>
    intro u hu y hy
    simp only [List.mem_cons] at hu
    rw [List.cons_append] at h
    cases hu with
    | inl hu =>
      subst hu
      exact (List.pairwise_cons.mp h).1 y
        (List.mem_append.mpr (Or.inr hy))
    | inr hu =>
      exact ih (List.pairwise_cons.mp h).2 u hu y hy

/-- Merged complete claim, at-least: two staged
    reports merge to the cross-rescaled combination
    of their earned numerators over the product
    denominator and the pooled trial count. -/
theorem pairedFraction_stage_list_append
    {k : Nat} {tuning heldout : List Nat}
    {xs ys : List (Nat × Nat × List Trial)}
    (hne : xs ++ ys ≠ [])
    (hparts : ∀ x ∈ xs ++ ys,
      pairedFractionVerdict x.1 x.2.1 k tuning
        heldout x.2.2)
    (hdisj : stageDisjoint (xs ++ ys)) :
    pairedFractionVerdict
      (stageNum xs * stageDen ys
        + stageDen xs * stageNum ys)
      ((stageDen xs * stageDen ys)
        * (stageTrials xs ++ stageTrials ys).length)
      k tuning heldout
      (stageTrials xs ++ stageTrials ys) := by
  have h := pairedFraction_stage_list hne hparts
    hdisj
  rwa [stageNum_append, stageDen_append,
    stageTrials_append] at h

/-- Merged complete claim, strict. -/
theorem pairedStrict_stage_list_append
    {k : Nat} {tuning heldout : List Nat}
    {xs ys : List (Nat × Nat × List Trial)}
    (hne : xs ++ ys ≠ [])
    (hparts : ∀ x ∈ xs ++ ys, 0 < x.2.1
      ∧ pairedStrictFractionVerdict x.1 x.2.1 k
        tuning heldout x.2.2)
    (hdisj : stageDisjoint (xs ++ ys)) :
    pairedStrictFractionVerdict
      (stageNum xs * stageDen ys
        + stageDen xs * stageNum ys)
      ((stageDen xs * stageDen ys)
        * (stageTrials xs ++ stageTrials ys).length)
      k tuning heldout
      (stageTrials xs ++ stageTrials ys) := by
  have h := pairedStrict_stage_list hne hparts
    hdisj
  rwa [stageNum_append, stageDen_append,
    stageTrials_append] at h

/-- Cutting the head stage in two leaves the pooled
    trials exactly the same list. -/
theorem stageTrials_split_head
    (p q : Nat) (a b : List Trial)
    (rest : List (Nat × Nat × List Trial)) :
    stageTrials ((p, q, a) :: (p, q, b) :: rest)
      = stageTrials ((p, q, a ++ b) :: rest) := by
  simp only [stageTrials, List.append_assoc]

/-- Cutting the head stage in two leaves the quoted
    fraction cross-multiplicatively identical: the
    extra denominator factor rescales numerator and
    denominator alike. -/
theorem stage_split_cross
    (p q : Nat) (a b : List Trial)
    (rest : List (Nat × Nat × List Trial)) :
    stageNum ((p, q, a) :: (p, q, b) :: rest)
        * stageDen ((p, q, a ++ b) :: rest)
      = stageNum ((p, q, a ++ b) :: rest)
        * stageDen ((p, q, a) :: (p, q, b) :: rest) := by
  simp only [stageNum, stageDen, List.length_append,
    Nat.mul_add, Nat.add_mul]
  ac_rfl

/-- With positive denominators, the complete
    at-least verdict after cutting the head stage
    is equivalent to the verdict before the cut:
    finer granularity quotes the same claim. -/
theorem pairedFraction_stage_split_head_iff
    {p q k : Nat} {tuning heldout : List Nat}
    {a b : List Trial}
    {rest : List (Nat × Nat × List Trial)}
    (hq : 0 < q)
    (hrest : ∀ x ∈ rest, 0 < x.2.1)
    (hlen : 0 < (stageTrials
      ((p, q, a ++ b) :: rest)).length) :
    pairedFractionVerdict
        (stageNum ((p, q, a) :: (p, q, b) :: rest))
        (stageDen ((p, q, a) :: (p, q, b) :: rest)
          * (stageTrials
            ((p, q, a) :: (p, q, b) :: rest)).length)
        k tuning heldout
        (stageTrials ((p, q, a) :: (p, q, b) :: rest))
      ↔ pairedFractionVerdict
        (stageNum ((p, q, a ++ b) :: rest))
        (stageDen ((p, q, a ++ b) :: rest)
          * (stageTrials
            ((p, q, a ++ b) :: rest)).length)
        k tuning heldout
        (stageTrials ((p, q, a ++ b) :: rest)) := by
  have htrials := stageTrials_split_head p q a b rest
  have hlen' : (stageTrials
        ((p, q, a) :: (p, q, b) :: rest)).length
      = (stageTrials ((p, q, a ++ b) :: rest)).length := by
    rw [htrials]
  have hden_rest : 0 < stageDen rest :=
    stageDen_pos hrest
  have hden_orig : 0 < stageDen ((p, q, a ++ b) :: rest)
      * (stageTrials ((p, q, a ++ b) :: rest)).length := by
    apply Nat.mul_pos _ hlen
    simp only [stageDen]
    exact Nat.mul_pos hq hden_rest
  have hden_split : 0 < stageDen
        ((p, q, a) :: (p, q, b) :: rest)
      * (stageTrials
        ((p, q, a) :: (p, q, b) :: rest)).length := by
    rw [hlen']
    apply Nat.mul_pos _ hlen
    simp only [stageDen]
    exact Nat.mul_pos hq (Nat.mul_pos hq hden_rest)
  have hcross := stage_split_cross p q a b rest
  have hfrac : stageNum ((p, q, a) :: (p, q, b) :: rest)
        * (stageDen ((p, q, a ++ b) :: rest)
          * (stageTrials
            ((p, q, a ++ b) :: rest)).length)
      = stageNum ((p, q, a ++ b) :: rest)
        * (stageDen ((p, q, a) :: (p, q, b) :: rest)
          * (stageTrials
            ((p, q, a) :: (p, q, b) :: rest)).length) := by
    rw [hlen']
    calc stageNum ((p, q, a) :: (p, q, b) :: rest)
          * (stageDen ((p, q, a ++ b) :: rest)
            * (stageTrials
              ((p, q, a ++ b) :: rest)).length)
        = (stageNum ((p, q, a) :: (p, q, b) :: rest)
            * stageDen ((p, q, a ++ b) :: rest))
          * (stageTrials
              ((p, q, a ++ b) :: rest)).length := by
          ac_rfl
      _ = (stageNum ((p, q, a ++ b) :: rest)
            * stageDen ((p, q, a) :: (p, q, b) :: rest))
          * (stageTrials
              ((p, q, a ++ b) :: rest)).length := by
          rw [hcross]
      _ = stageNum ((p, q, a ++ b) :: rest)
          * (stageDen ((p, q, a) :: (p, q, b) :: rest)
            * (stageTrials
              ((p, q, a ++ b) :: rest)).length) := by
          ac_rfl
  rw [hlen'] at hden_split hfrac
  rw [htrials]
  constructor
  · intro h
    exact pairedFractionVerdict_mono hden_orig
      hden_split (Nat.le_of_eq hfrac.symm) h
  · intro h
    exact pairedFractionVerdict_mono hden_split
      hden_orig (Nat.le_of_eq hfrac) h

/-- With positive denominators, the complete strict
    verdict after cutting the head stage is likewise
    equivalent to the verdict before the cut. -/
theorem pairedStrict_stage_split_head_iff
    {p q k : Nat} {tuning heldout : List Nat}
    {a b : List Trial}
    {rest : List (Nat × Nat × List Trial)}
    (hq : 0 < q)
    (hrest : ∀ x ∈ rest, 0 < x.2.1)
    (hlen : 0 < (stageTrials
      ((p, q, a ++ b) :: rest)).length) :
    pairedStrictFractionVerdict
        (stageNum ((p, q, a) :: (p, q, b) :: rest))
        (stageDen ((p, q, a) :: (p, q, b) :: rest)
          * (stageTrials
            ((p, q, a) :: (p, q, b) :: rest)).length)
        k tuning heldout
        (stageTrials ((p, q, a) :: (p, q, b) :: rest))
      ↔ pairedStrictFractionVerdict
        (stageNum ((p, q, a ++ b) :: rest))
        (stageDen ((p, q, a ++ b) :: rest)
          * (stageTrials
            ((p, q, a ++ b) :: rest)).length)
        k tuning heldout
        (stageTrials ((p, q, a ++ b) :: rest)) := by
  have htrials := stageTrials_split_head p q a b rest
  have hlen' : (stageTrials
        ((p, q, a) :: (p, q, b) :: rest)).length
      = (stageTrials ((p, q, a ++ b) :: rest)).length := by
    rw [htrials]
  have hden_rest : 0 < stageDen rest :=
    stageDen_pos hrest
  have hden_orig : 0 < stageDen ((p, q, a ++ b) :: rest)
      * (stageTrials ((p, q, a ++ b) :: rest)).length := by
    apply Nat.mul_pos _ hlen
    simp only [stageDen]
    exact Nat.mul_pos hq hden_rest
  have hden_split : 0 < stageDen
        ((p, q, a) :: (p, q, b) :: rest)
      * (stageTrials
        ((p, q, a) :: (p, q, b) :: rest)).length := by
    rw [hlen']
    apply Nat.mul_pos _ hlen
    simp only [stageDen]
    exact Nat.mul_pos hq (Nat.mul_pos hq hden_rest)
  have hcross := stage_split_cross p q a b rest
  have hfrac : stageNum ((p, q, a) :: (p, q, b) :: rest)
        * (stageDen ((p, q, a ++ b) :: rest)
          * (stageTrials
            ((p, q, a ++ b) :: rest)).length)
      = stageNum ((p, q, a ++ b) :: rest)
        * (stageDen ((p, q, a) :: (p, q, b) :: rest)
          * (stageTrials
            ((p, q, a) :: (p, q, b) :: rest)).length) := by
    rw [hlen']
    calc stageNum ((p, q, a) :: (p, q, b) :: rest)
          * (stageDen ((p, q, a ++ b) :: rest)
            * (stageTrials
              ((p, q, a ++ b) :: rest)).length)
        = (stageNum ((p, q, a) :: (p, q, b) :: rest)
            * stageDen ((p, q, a ++ b) :: rest))
          * (stageTrials
              ((p, q, a ++ b) :: rest)).length := by
          ac_rfl
      _ = (stageNum ((p, q, a ++ b) :: rest)
            * stageDen ((p, q, a) :: (p, q, b) :: rest))
          * (stageTrials
              ((p, q, a ++ b) :: rest)).length := by
          rw [hcross]
      _ = stageNum ((p, q, a ++ b) :: rest)
          * (stageDen ((p, q, a) :: (p, q, b) :: rest)
            * (stageTrials
              ((p, q, a ++ b) :: rest)).length) := by
          ac_rfl
  rw [hlen'] at hden_split hfrac
  rw [htrials]
  constructor
  · intro h
    exact pairedStrictFractionVerdict_mono hden_orig
      hden_split (Nat.le_of_eq hfrac.symm) h
  · intro h
    exact pairedStrictFractionVerdict_mono hden_split
      hden_orig (Nat.le_of_eq hfrac) h

/-- Honest limit: a cut does not create disjointness.
    If the two halves share an accepted task, the
    split stage list is not disjoint, so refinement
    cannot launder task reuse into separate stages. -/
theorem stage_split_shared_task_not_disjoint
    {p q : Nat} {a b : List Trial}
    {rest : List (Nat × Nat × List Trial)}
    {t : Nat}
    (ha : t ∈ a.flatMap Trial.acceptedTasks)
    (hb : t ∈ b.flatMap Trial.acceptedTasks) :
    ¬ stageDisjoint ((p, q, a) :: (p, q, b) :: rest) := by
  intro h
  exact (List.pairwise_cons.mp h).1 (p, q, b)
    (by simp) t ha hb

#print axioms stageTrials_append
#print axioms stageDen_append
#print axioms stageNum_append
#print axioms stageDisjoint_append
#print axioms stageDisjoint_append_cross
#print axioms pairedFraction_stage_list_append
#print axioms pairedStrict_stage_list_append
#print axioms stageTrials_split_head
#print axioms stage_split_cross
#print axioms pairedFraction_stage_split_head_iff
#print axioms pairedStrict_stage_split_head_iff
#print axioms stage_split_shared_task_not_disjoint
