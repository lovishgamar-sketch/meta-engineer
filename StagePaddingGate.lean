import StageRefinementGate

/-! Phase 229: Stage padding gate — empty,
duplicated, or zero-denominator stages cannot
inflate the complete claim.

Phases 226-228 pooled any finite stage list and
showed order and granularity do not matter. A
reporter could still try padding: add an empty
stage judged at a high fraction, list the same
winning stage twice, or hide behind a stage
judged at a zero denominator. Phase 229 closes
all three.

An empty stage meets no fraction at all, at-least
or strict, because both verdicts require a
non-empty trial list
(`stage_part_trials_nonempty`,
`stage_part_trials_nonempty_strict`); so every
stage that meets its fraction contributes at
least one real trial, and the pooled run is at
least as long as the stage list
(`stageTrials_length_ge_parts`) — padding with
stages cannot shrink the denominator count.

Duplication is blocked by occurrence-aware
disjointness: the same stage twice is not
disjoint as soon as it accepted any task
(`stage_duplicate_not_disjoint`), and a stage
list that stays disjoint when appended to itself
accepted nothing anywhere
(`stageDisjoint_append_self_no_accepted`), so a
winning stage cannot be counted twice.

A zero denominator poisons rather than inflates:
one zero-denominator part makes the common
denominator zero (`stageDen_eq_zero_of_mem`),
such a part meeting its fraction must have
numerator zero
(`stage_part_num_eq_zero_of_den_zero`), and then
the whole earned numerator collapses to zero
(`stageNum_eq_zero_of_zero_den_part`). At zero
denominator no positive numerator is quotable
at-least (`pairedFraction_pos_num_zero_den_fails`)
and nothing is quotable strict
(`pairedStrict_zero_den_fails`).

Honest limits, proved concretely: duplicating
the concrete winning stage is not disjoint
(`stage_duplicate_winning_concrete`), and padding
it with a clean stall stage judged at 0/0 leaves
every part meeting its fraction and the list
disjoint, yet the quoted numerator and
denominator are both zero and the complete run
meets neither at-least 1/1 nor strict 0/0
(`stage_padding_zero_den_concrete`) — the padding
destroyed the quotable fraction instead of
inflating it. That the stage list really is
every trial run, each part was judged on the
same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- A stage meeting its at-least fraction ran at
    least one trial: an empty stage meets no
    fraction. -/
theorem stage_part_trials_nonempty
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedFractionVerdict p q k tuning
      heldout trials) :
    trials ≠ [] :=
  h.1

/-- A stage meeting its strict fraction likewise
    ran at least one trial. -/
theorem stage_part_trials_nonempty_strict
    {p q k : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedStrictFractionVerdict p q k tuning
      heldout trials) :
    trials ≠ [] :=
  h.1

/-- If every stage ran at least one trial, the
    pooled run is at least as long as the stage
    list: padding with stages cannot shrink the
    trial count the fraction is quoted over. -/
theorem stageTrials_length_ge_parts
    {parts : List (Nat × Nat × List Trial)}
    (h : ∀ x ∈ parts, x.2.2 ≠ []) :
    parts.length ≤ (stageTrials parts).length := by
  induction parts with
  | nil => simp [stageTrials]
  | cons x rest ih =>
    have hx : x.2.2 ≠ [] := h x (by simp)
    have ihr := ih (fun y hy => h y (by simp [hy]))
    obtain ⟨a, as, ha⟩ :=
      List.exists_cons_of_ne_nil hx
    simp only [stageTrials, List.length_append,
      List.length_cons, ha]
    simp
    omega

/-- Listing the same stage twice is not disjoint
    as soon as that stage accepted any task:
    a winning stage cannot be counted twice. -/
theorem stage_duplicate_not_disjoint
    {x : Nat × Nat × List Trial}
    {rest : List (Nat × Nat × List Trial)}
    {t : Nat}
    (ht : t ∈ x.2.2.flatMap Trial.acceptedTasks) :
    ¬ stageDisjoint (x :: x :: rest) := by
  intro h
  exact (List.pairwise_cons.mp h).1 x (by simp)
    t ht ht

/-- A stage list that stays disjoint when appended
    to itself accepted nothing anywhere: the only
    duplicable stages are stages that earned no
    accepted task. -/
theorem stageDisjoint_append_self_no_accepted
    {xs : List (Nat × Nat × List Trial)}
    (h : stageDisjoint (xs ++ xs)) :
    ∀ x ∈ xs,
      x.2.2.flatMap Trial.acceptedTasks = [] := by
  intro x hx
  match hlist : x.2.2.flatMap
      Trial.acceptedTasks with
  | [] => rfl
  | t :: ts =>
    have ht : t ∈ x.2.2.flatMap
        Trial.acceptedTasks := by
      rw [hlist]
      simp
    exact absurd ht
      (stageDisjoint_append_cross h x hx x hx t ht)

/-- One zero-denominator part makes the whole
    common denominator zero. -/
theorem stageDen_eq_zero_of_mem
    {parts : List (Nat × Nat × List Trial)}
    {x : Nat × Nat × List Trial}
    (hx : x ∈ parts) (hq : x.2.1 = 0) :
    stageDen parts = 0 := by
  induction parts with
  | nil => simp at hx
  | cons y rest ih =>
    simp only [List.mem_cons] at hx
    cases hx with
    | inl hx =>
      subst hx
      simp [stageDen, hq]
    | inr hx =>
      simp [stageDen, ih hx]

/-- A zero-denominator part meeting its fraction
    must have numerator zero: no positive
    numerator is earned over a zero denominator. -/
theorem stage_part_num_eq_zero_of_den_zero
    {p k : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedFractionVerdict p 0 k tuning
      heldout trials) :
    p = 0 := by
  obtain ⟨wins, -, hlen, -⟩ := h.2.2.2.2
  simp at hlen
  cases Nat.mul_eq_zero.mp hlen with
  | inl hp => exact hp
  | inr hlen0 =>
    exact absurd (List.length_eq_zero_iff.mp hlen0)
      h.1

/-- If every part meets its fraction and one part
    has denominator zero, the whole earned
    numerator collapses to zero: zero-denominator
    padding destroys the quoted fraction rather
    than inflating it. -/
theorem stageNum_eq_zero_of_zero_den_part
    {k : Nat} {tuning heldout : List Nat} :
    ∀ parts : List (Nat × Nat × List Trial),
      (∀ x ∈ parts,
        pairedFractionVerdict x.1 x.2.1 k tuning
          heldout x.2.2)
      → (∃ x ∈ parts, x.2.1 = 0)
      → stageNum parts = 0 := by
  intro parts
  induction parts with
  | nil =>
    intro _ hzero
    obtain ⟨x, hx, -⟩ := hzero
    simp at hx
  | cons y rest ih =>
    intro hparts hzero
    obtain ⟨x, hx, hq⟩ := hzero
    simp only [List.mem_cons] at hx
    cases hx with
    | inl hx =>
      subst hx
      have hv := hparts x (by simp)
      rw [hq] at hv
      have hp : x.1 = 0 :=
        stage_part_num_eq_zero_of_den_zero hv
      simp [stageNum, hp, hq]
    | inr hx =>
      have hnum_rest : stageNum rest = 0 :=
        ih (fun z hz => hparts z (by simp [hz]))
          ⟨x, hx, hq⟩
      have hden_rest : stageDen rest = 0 :=
        stageDen_eq_zero_of_mem hx hq
      simp [stageNum, hnum_rest, hden_rest]

/-- At zero denominator no positive numerator is
    quotable at-least over a non-empty run. -/
theorem pairedFraction_pos_num_zero_den_fails
    {p k : Nat} {tuning heldout : List Nat}
    {trials : List Trial}
    (hp : 0 < p) (_hne : trials ≠ []) :
    ¬ pairedFractionVerdict p 0 k tuning
        heldout trials := by
  intro h
  exact absurd
    (stage_part_num_eq_zero_of_den_zero h)
    (Nat.pos_iff_ne_zero.mp hp)

/-- At zero denominator nothing is quotable
    strict, whatever the numerator. -/
theorem pairedStrict_zero_den_fails
    (p k : Nat) (tuning heldout : List Nat)
    (trials : List Trial) :
    ¬ pairedStrictFractionVerdict p 0 k tuning
        heldout trials := by
  intro h
  obtain ⟨wins, -, hlen, -⟩ := h.2.2.2.2
  simp at hlen

/-- Honest limit, concretely: duplicating the
    concrete winning stage is not disjoint, so
    it cannot be pooled twice. -/
theorem stage_duplicate_winning_concrete :
    ¬ stageDisjoint
      [(1, 1,
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]),
       (1, 1,
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩])] :=
  stage_duplicate_not_disjoint (t := 1) (by simp)

/-- Honest limit, concretely: padding the winning
    stage with a clean stall stage judged at 0/0
    keeps every part meeting its fraction and the
    list disjoint, yet the quoted numerator and
    denominator are both zero and the complete
    run meets neither at-least 1/1 nor strict
    0/0. -/
theorem stage_padding_zero_den_concrete :
    ∃ parts : List (Nat × Nat × List Trial),
      (∀ x ∈ parts,
        pairedFractionVerdict x.1 x.2.1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] x.2.2)
      ∧ stageDisjoint parts
      ∧ stageNum parts = 0
      ∧ stageDen parts = 0
      ∧ ¬ pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (stageTrials parts)
      ∧ ¬ pairedStrictFractionVerdict 0 0 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (stageTrials parts) := by
  have hrep : pairedFractionVerdict 1 1 8 [100]
      [1, 2, 3, 4, 5, 6, 7, 8]
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩] :=
    paired_imp_pairedFraction (Nat.le_refl 1)
      paired_not_pairedStrict11_concrete.1
  have hstall : pairedFractionVerdict 0 0 8 [100]
      [1, 2, 3, 4, 5, 6, 7, 8]
      [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
          ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩] := by
    rw [pairedFraction_zero_numerator_iff]
    refine ⟨by simp, ?_, by simp, ?_⟩
    · intro t ht
      simp at ht
      subst ht
      simp
    · intro tr hm
      simp at hm
      subst hm
      exact ⟨rfl, Nat.le_refl 10⟩
  refine ⟨[(1, 1,
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩]),
    (0, 0,
      [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
          ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩])],
    ?_, by simp [stageDisjoint], by decide,
    by decide, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact hrep
    · exact hstall
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    have hnd : wins.Nodup :=
      hsub.nodup (by decide)
    have hsubset : wins ⊆
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩] := by
      intro tr hm
      have hmem := hsub.subset hm
      simp only [stageTrials, List.cons_append,
        List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      cases hmem with
      | inl hmem =>
        simp [hmem]
      | inr hmem =>
        subst hmem
        exact absurd (hwin _ hm).2
          (strictlyBeats_irrefl _)
    have hle := List.Nodup.length_le_of_subset
      hnd hsubset
    simp [stageTrials] at hlen
    simp at hle
    omega
  · exact pairedStrict_zero_den_fails 0 8 [100]
      [1, 2, 3, 4, 5, 6, 7, 8] _

#print axioms stage_part_trials_nonempty
#print axioms stage_part_trials_nonempty_strict
#print axioms stageTrials_length_ge_parts
#print axioms stage_duplicate_not_disjoint
#print axioms stageDisjoint_append_self_no_accepted
#print axioms stageDen_eq_zero_of_mem
#print axioms stage_part_num_eq_zero_of_den_zero
#print axioms stageNum_eq_zero_of_zero_den_part
#print axioms pairedFraction_pos_num_zero_den_fails
#print axioms pairedStrict_zero_den_fails
#print axioms stage_duplicate_winning_concrete
#print axioms stage_padding_zero_den_concrete
