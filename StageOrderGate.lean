import ArbitraryStagedOmissionGate

/-! Phase 227: Stage order gate — reordering the
cuts cannot change the complete claim.

Phase 226 pooled any finite stage list to the
exact length-weighted average, and said in prose
that no staging order changes what the complete
run earned. That order claim was not itself a
theorem: `stageNum` and `stageDen` are defined by
recursion down the list, so a sceptic could still
ask whether reporting the same stages in a
different order — worst batch first, best batch
last, reversed — quotes a different numerator or
denominator. Phase 227 closes that gap formally.

What is proved. A winning sublist survives any
permutation of the batch
(`exists_sublist_perm_of_perm`: some sublist of
the permuted batch is a permutation of the
original wins, so wins are neither created nor
destroyed by reordering), and therefore both the
at-least and the strict paired fraction verdicts
are invariant under permuting the trial list
(`pairedFractionVerdict_perm_iff`,
`pairedStrictFractionVerdict_perm_iff`). At the
stage level, permuting the stage list permutes
the pooled trials (`stageTrials_perm`), leaves
the common denominator and the earned numerator
exactly unchanged (`stageDen_perm`,
`stageNum_perm` — the swap case is the algebra
that rescaling by every other denominator is
order-free), and preserves pairwise disjointness
of accepted tasks (`stageDisjoint_perm`), because
disjointness is symmetric. Hence the complete
claim quoted from any ordering of the same
stages is the same claim, numerator, denominator
and trial count alike
(`pairedFraction_stage_list_perm`,
`pairedStrict_stage_list_perm`), and in
particular reversing the stage list changes
nothing (`pairedFraction_stage_list_reverse`).

Honest limits, proved concretely. Order
invariance is not omission invariance: the
Phase 226 example — one winning trial and three
clean stalls in three dropped stages — still
meets exactly at-least one-quarter and neither
strict one-quarter nor at-least one-third when
the stages are reported in reverse order
(`stage_order_cannot_inflate_concrete`), so
reordering cannot launder a diluted claim into
a stronger one. And a stage list with an extra
stage is never a permutation of the original
(`stage_list_extra_not_perm`): dropping or
adding a stage is a different complete run, not
a reordering, and Phase 223 dilution still
applies to it. That the stage list really is
every trial run, each part was judged on the
same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- A sublist survives permuting the ambient list:
    some sublist of the permuted list is a
    permutation of the original sublist. Wins are
    neither created nor destroyed by reordering. -/
theorem exists_sublist_perm_of_perm {α : Type}
    {wins l l' : List α}
    (hsub : List.Sublist wins l)
    (hperm : List.Perm l l') :
    ∃ wins' : List α,
      List.Sublist wins' l'
        ∧ List.Perm wins' wins := by
  induction hperm generalizing wins with
  | nil =>
    have : wins = [] := List.sublist_nil.mp hsub
    exact ⟨[], List.Sublist.refl [], by
      rw [this]⟩
  | cons a _ ih =>
    rw [List.sublist_cons_iff] at hsub
    cases hsub with
    | inl hsub =>
      obtain ⟨wins', hsub', hperm'⟩ := ih hsub
      exact ⟨wins', hsub'.cons a, hperm'⟩
    | inr hsub =>
      obtain ⟨r, rfl, hr⟩ := hsub
      obtain ⟨wins', hsub', hperm'⟩ := ih hr
      exact ⟨a :: wins', hsub'.cons_cons a,
        hperm'.cons a⟩
  | swap y x l =>
    rw [List.sublist_cons_iff] at hsub
    cases hsub with
    | inl hsub =>
      rw [List.sublist_cons_iff] at hsub
      cases hsub with
      | inl hsub =>
        exact ⟨wins,
          (hsub.cons x).cons y, List.Perm.refl _⟩
      | inr hsub =>
        obtain ⟨r, rfl, hr⟩ := hsub
        exact ⟨y :: r, (hr.cons x).cons_cons y,
          List.Perm.refl _⟩
    | inr hsub =>
      obtain ⟨r, rfl, hr⟩ := hsub
      rw [List.sublist_cons_iff] at hr
      cases hr with
      | inl hr =>
        exact ⟨x :: r,
          (hr.cons_cons x).cons y,
          List.Perm.refl _⟩
      | inr hr =>
        obtain ⟨s, rfl, hs⟩ := hr
        exact ⟨y :: x :: s,
          (hs.cons_cons x).cons_cons y,
          List.Perm.swap x y s⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨wins', hsub', hperm'⟩ := ih1 hsub
    obtain ⟨wins'', hsub'', hperm''⟩ := ih2 hsub'
    exact ⟨wins'', hsub'', hperm''.trans hperm'⟩

/-- Permuting a list permutes any flatMap over it. -/
theorem perm_flatMap_list {α β : Type}
    (f : α → List β) {l l' : List α}
    (h : List.Perm l l') :
    List.Perm (l.flatMap f) (l'.flatMap f) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
    simp only [List.flatMap_cons]
    exact List.Perm.append (List.Perm.refl _) ih
  | swap x y l =>
    simp only [List.flatMap_cons]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append List.perm_append_comm
      (List.Perm.refl _)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The at-least paired fraction verdict transfers
    across a permutation of the trial list. -/
theorem pairedFractionVerdict_of_perm
    {p q k : Nat} {tuning heldout : List Nat}
    {trials trials' : List Trial}
    (hperm : List.Perm trials trials')
    (h : pairedFractionVerdict p q k tuning
      heldout trials) :
    pairedFractionVerdict p q k tuning heldout
      trials' := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  obtain ⟨wins', hsub', hpermw⟩ :=
    exists_sublist_perm_of_perm hsub hperm
  refine ⟨?_, h.2.1, ?_, ?_, wins', hsub', ?_, ?_⟩
  · intro he
    apply h.1
    have hlen' := hperm.length_eq
    rw [he] at hlen'
    exact List.length_eq_zero_iff.mp (by simpa using hlen')
  · exact (perm_flatMap_list Trial.acceptedTasks
      hperm).nodup_iff.mp h.2.2.1
  · intro tr hm
    exact h.2.2.2.1 tr (hperm.mem_iff.mpr hm)
  · rw [← hperm.length_eq, hpermw.length_eq]
    exact hlen
  · intro tr hm
    exact hwin tr (hpermw.mem_iff.mp hm)

/-- The at-least paired fraction verdict is
    invariant under permuting the trial list:
    trial order carries no information. -/
theorem pairedFractionVerdict_perm_iff
    {p q k : Nat} {tuning heldout : List Nat}
    {trials trials' : List Trial}
    (hperm : List.Perm trials trials') :
    pairedFractionVerdict p q k tuning heldout
        trials
      ↔ pairedFractionVerdict p q k tuning
          heldout trials' :=
  ⟨pairedFractionVerdict_of_perm hperm,
    pairedFractionVerdict_of_perm hperm.symm⟩

/-- The strict paired fraction verdict transfers
    across a permutation of the trial list. -/
theorem pairedStrictFractionVerdict_of_perm
    {p q k : Nat} {tuning heldout : List Nat}
    {trials trials' : List Trial}
    (hperm : List.Perm trials trials')
    (h : pairedStrictFractionVerdict p q k tuning
      heldout trials) :
    pairedStrictFractionVerdict p q k tuning
      heldout trials' := by
  obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
  obtain ⟨wins', hsub', hpermw⟩ :=
    exists_sublist_perm_of_perm hsub hperm
  refine ⟨?_, h.2.1, ?_, ?_, wins', hsub', ?_, ?_⟩
  · intro he
    apply h.1
    have hlen' := hperm.length_eq
    rw [he] at hlen'
    exact List.length_eq_zero_iff.mp (by simpa using hlen')
  · exact (perm_flatMap_list Trial.acceptedTasks
      hperm).nodup_iff.mp h.2.2.1
  · intro tr hm
    exact h.2.2.2.1 tr (hperm.mem_iff.mpr hm)
  · rw [← hperm.length_eq, hpermw.length_eq]
    exact hlen
  · intro tr hm
    exact hwin tr (hpermw.mem_iff.mp hm)

/-- The strict paired fraction verdict is
    invariant under permuting the trial list. -/
theorem pairedStrictFractionVerdict_perm_iff
    {p q k : Nat} {tuning heldout : List Nat}
    {trials trials' : List Trial}
    (hperm : List.Perm trials trials') :
    pairedStrictFractionVerdict p q k tuning
        heldout trials
      ↔ pairedStrictFractionVerdict p q k tuning
          heldout trials' :=
  ⟨pairedStrictFractionVerdict_of_perm hperm,
    pairedStrictFractionVerdict_of_perm
      hperm.symm⟩

/-- The pooled trials of a stage list are the
    flatMap of the parts' trial lists. -/
theorem stageTrials_eq_flatMap
    (parts : List (Nat × Nat × List Trial)) :
    stageTrials parts
      = parts.flatMap (fun x => x.2.2) := by
  induction parts with
  | nil => rfl
  | cons x rest ih =>
    simp only [stageTrials, List.flatMap_cons, ih]

/-- Permuting the stages permutes the pooled
    trials, and nothing else. -/
theorem stageTrials_perm
    {parts parts' : List (Nat × Nat × List Trial)}
    (hperm : List.Perm parts parts') :
    List.Perm (stageTrials parts)
      (stageTrials parts') := by
  rw [stageTrials_eq_flatMap,
    stageTrials_eq_flatMap]
  exact perm_flatMap_list _ hperm

/-- The common denominator is order-free: it is a
    product, and products do not care which stage
    was reported first. -/
theorem stageDen_perm
    {parts parts' : List (Nat × Nat × List Trial)}
    (hperm : List.Perm parts parts') :
    stageDen parts = stageDen parts' := by
  induction hperm with
  | nil => rfl
  | cons x _ ih =>
    simp only [stageDen, ih]
  | swap x y l =>
    simp only [stageDen]
    ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The earned numerator is order-free: rescaling
    each part by every other part's denominator
    gives the same total in any reporting order.
    The swap case is the whole content. -/
theorem stageNum_perm
    {parts parts' : List (Nat × Nat × List Trial)}
    (hperm : List.Perm parts parts') :
    stageNum parts = stageNum parts' := by
  induction hperm with
  | nil => rfl
  | cons x h ih =>
    simp only [stageNum, ih, stageDen_perm h]
  | swap x y l =>
    simp only [stageNum, stageDen, Nat.mul_add]
    ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Pairwise disjointness of accepted tasks
    survives permuting the stages, because
    disjointness is symmetric: a task shared in
    one direction is shared in the other. -/
theorem stageDisjoint_perm
    {parts parts' : List (Nat × Nat × List Trial)}
    (hperm : List.Perm parts parts')
    (h : stageDisjoint parts) :
    stageDisjoint parts' :=
  hperm.pairwise h (fun hxy t ht htx =>
    hxy t htx ht)

/-- The complete at-least claim is the same from
    any ordering of the same stages: same earned
    numerator, same common denominator, same trial
    count, trials merely reordered. Reporting the
    best stage last, or first, quotes nothing
    different. -/
theorem pairedFraction_stage_list_perm
    {k : Nat} {tuning heldout : List Nat}
    {parts parts' : List (Nat × Nat × List Trial)}
    (hperm : List.Perm parts parts')
    (hne : parts ≠ [])
    (hparts : ∀ x ∈ parts,
      pairedFractionVerdict x.1 x.2.1 k tuning
        heldout x.2.2)
    (hdisj : stageDisjoint parts) :
    pairedFractionVerdict (stageNum parts)
      (stageDen parts * (stageTrials parts).length)
      k tuning heldout (stageTrials parts') := by
  have h := pairedFraction_stage_list
    (parts := parts')
    (by
      intro he
      apply hne
      have hlen' := hperm.length_eq
      rw [he] at hlen'
      exact List.length_eq_zero_iff.mp (by simpa using hlen'))
    (fun x hx =>
      hparts x (hperm.mem_iff.mpr hx))
    (stageDisjoint_perm hperm hdisj)
  rwa [← stageNum_perm hperm,
    ← stageDen_perm hperm,
    ← (stageTrials_perm hperm).length_eq] at h

/-- The complete strict claim is likewise the
    same from any ordering of the same stages. -/
theorem pairedStrict_stage_list_perm
    {k : Nat} {tuning heldout : List Nat}
    {parts parts' : List (Nat × Nat × List Trial)}
    (hperm : List.Perm parts parts')
    (hne : parts ≠ [])
    (hparts : ∀ x ∈ parts, 0 < x.2.1
      ∧ pairedStrictFractionVerdict x.1 x.2.1 k
        tuning heldout x.2.2)
    (hdisj : stageDisjoint parts) :
    pairedStrictFractionVerdict (stageNum parts)
      (stageDen parts * (stageTrials parts).length)
      k tuning heldout (stageTrials parts') := by
  have h := pairedStrict_stage_list
    (parts := parts')
    (by
      intro he
      apply hne
      have hlen' := hperm.length_eq
      rw [he] at hlen'
      exact List.length_eq_zero_iff.mp (by simpa using hlen'))
    (fun x hx =>
      hparts x (hperm.mem_iff.mpr hx))
    (stageDisjoint_perm hperm hdisj)
  rwa [← stageNum_perm hperm,
    ← stageDen_perm hperm,
    ← (stageTrials_perm hperm).length_eq] at h

/-- Reversing the stage list — worst cut first,
    reported part last — quotes exactly the same
    complete claim. -/
theorem pairedFraction_stage_list_reverse
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    (hne : parts ≠ [])
    (hparts : ∀ x ∈ parts,
      pairedFractionVerdict x.1 x.2.1 k tuning
        heldout x.2.2)
    (hdisj : stageDisjoint parts) :
    pairedFractionVerdict (stageNum parts)
      (stageDen parts * (stageTrials parts).length)
      k tuning heldout (stageTrials parts.reverse) :=
  pairedFraction_stage_list_perm
    (List.reverse_perm parts).symm hne hparts hdisj

/-- Honest limit, concretely: reordering cannot
    inflate. The Phase 226 stages — one winning
    trial reported at 1/1, three clean stalls
    dropped in three stages judged at 0/1 — meet
    exactly at-least one-quarter over the complete
    run even reported in reverse order, and still
    neither strict one-quarter nor at-least
    one-third. -/
theorem stage_order_cannot_inflate_concrete :
    ∃ parts : List (Nat × Nat × List Trial),
      (∀ x ∈ parts,
        pairedFractionVerdict x.1 x.2.1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] x.2.2)
      ∧ stageDisjoint parts
      ∧ pairedFractionVerdict 1 4 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (stageTrials parts.reverse)
      ∧ ¬ pairedStrictFractionVerdict 1 4 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (stageTrials parts.reverse)
      ∧ ¬ pairedFractionVerdict 1 3 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (stageTrials parts.reverse) := by
  obtain ⟨parts, hparts, hdisj, h14, hstrict,
    h13⟩ := arbitrary_staged_omission_sharp_concrete
  have hperm : List.Perm (stageTrials parts)
      (stageTrials parts.reverse) :=
    stageTrials_perm (List.reverse_perm parts).symm
  exact ⟨parts, hparts, hdisj,
    (pairedFractionVerdict_perm_iff hperm).mp h14,
    fun h => hstrict
      ((pairedStrictFractionVerdict_perm_iff
        hperm).mpr h),
    fun h => h13
      ((pairedFractionVerdict_perm_iff hperm).mpr
        h)⟩

/-- A stage list with an extra stage is never a
    reordering of the original: dropping or adding
    a stage changes the complete run itself, and
    no order-invariance theorem covers it. -/
theorem stage_list_extra_not_perm
    (x : Nat × Nat × List Trial)
    (parts : List (Nat × Nat × List Trial)) :
    ¬ List.Perm parts (x :: parts) := by
  intro h
  have hlen' := h.length_eq
  simp at hlen'

#print axioms exists_sublist_perm_of_perm
#print axioms perm_flatMap_list
#print axioms pairedFractionVerdict_of_perm
#print axioms pairedFractionVerdict_perm_iff
#print axioms pairedStrictFractionVerdict_of_perm
#print axioms pairedStrictFractionVerdict_perm_iff
#print axioms stageTrials_eq_flatMap
#print axioms stageTrials_perm
#print axioms stageDen_perm
#print axioms stageNum_perm
#print axioms stageDisjoint_perm
#print axioms pairedFraction_stage_list_perm
#print axioms pairedStrict_stage_list_perm
#print axioms pairedFraction_stage_list_reverse
#print axioms stage_order_cannot_inflate_concrete
#print axioms stage_list_extra_not_perm
