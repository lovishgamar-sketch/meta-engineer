import StagedOmissionGate

/-! Phase 226: Arbitrary staged omission gate —
any finite number of cuts, one exact average.

Phase 225 closed staged omission at three parts:
a reported part and two omitted stages. Real
cherry-picking has no fixed number of cuts, so
Phase 226 removes the bound. A stage list is a
list of parts, each part a numerator, a
denominator and its trial list. `stageTrials`
concatenates the parts, `stageDen` is the product
of the denominators, and `stageNum` is the earned
numerator rescaled to that common denominator:
each part contributes its numerator times its
length times every other part's denominator.
If every part meets its own at-least fraction and
no two parts share an accepted task
(`stageDisjoint`, occurrence-aware via
`List.Pairwise`, so listing the same part twice
cannot hide reuse), the complete run meets
exactly `stageNum / (stageDen * total.length)`
(`pairedFraction_stage_list`): the length-weighted
average of however many stage fractions there
were. No staging order and no number of stages
changes what the complete run earned; a stage
judged at zero contributes nothing, a stage
judged at the reported fraction dilutes nothing.

Strictness survives any number of stages too:
every part strict with a positive denominator
gives a strict complete claim
(`pairedStrict_stage_list`), positivity being
what lets each part's slack survive rescaling by
the other denominators. The empty stage list
meets nothing (`stage_list_empty_fails`): there
is no complete run to quote.

Honest limit, proved concretely: the average is
sharp at four stages. One winning trial reported
at 1/1 and three clean stalls dropped in three
stages, each judged at 0/1, give exactly at-least
one-quarter over the complete run — not strict
one-quarter, not at-least one-third
(`arbitrary_staged_omission_sharp_concrete`).
More stages dilute exactly as much as the dropped
trials earned, no less. That the stage list really
is every trial run, each part was judged on the
same sealed tasks, one honest spend unit, faithful
counts, a real frontier baseline, sealing, and
the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- All trials in a stage list, in stage order. -/
def stageTrials :
    List (Nat × Nat × List Trial) → List Trial
  | [] => []
  | x :: rest => x.2.2 ++ stageTrials rest

/-- Common denominator of a stage list: the
    product of the part denominators. -/
def stageDen :
    List (Nat × Nat × List Trial) → Nat
  | [] => 1
  | x :: rest => x.2.1 * stageDen rest

/-- Earned numerator of a stage list at the
    common denominator: each part contributes its
    numerator times its length, rescaled by every
    other part's denominator. -/
def stageNum :
    List (Nat × Nat × List Trial) → Nat
  | [] => 0
  | x :: rest =>
      x.1 * stageDen rest * x.2.2.length
        + x.2.1 * stageNum rest

/-- No two stage occurrences share an accepted
    task. `List.Pairwise` is occurrence-aware:
    the same part listed twice must still be
    disjoint from itself. -/
def stageDisjoint
    (parts : List (Nat × Nat × List Trial)) :
    Prop :=
  parts.Pairwise (fun x y =>
    ∀ t ∈ x.2.2.flatMap Trial.acceptedTasks,
      t ∉ y.2.2.flatMap Trial.acceptedTasks)

/-- An accepted task of the pooled trials comes
    from some one stage. -/
theorem mem_stageTrials_accepted
    {parts : List (Nat × Nat × List Trial)}
    {t : Nat} :
    t ∈ (stageTrials parts).flatMap
        Trial.acceptedTasks
      ↔ ∃ x ∈ parts,
          t ∈ x.2.2.flatMap
            Trial.acceptedTasks := by
  induction parts with
  | nil => simp [stageTrials]
  | cons x rest ih =>
    simp only [stageTrials, List.flatMap_append,
      List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨y, hy, ht⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨y, Or.inr hy, ht⟩
    · rintro ⟨y, rfl | hy, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨y, hy, ht⟩

/-- Positive denominators give a positive common
    denominator, so strict slack survives
    rescaling at any number of stages. -/
theorem stageDen_pos
    {parts : List (Nat × Nat × List Trial)}
    (h : ∀ x ∈ parts, 0 < x.2.1) :
    0 < stageDen parts := by
  induction parts with
  | nil => simp [stageDen]
  | cons x rest ih =>
    simp only [stageDen]
    exact Nat.mul_pos (h x (by simp))
      (ih (fun y hy => h y (by simp [hy])))

/-- Induction core, at-least: hygiene over the
    pooled trials plus a winning sublist whose
    length covers the rescaled numerator. -/
theorem stage_list_aux {k : Nat}
    {tuning heldout : List Nat} :
    ∀ parts : List (Nat × Nat × List Trial),
      parts ≠ []
      → (∀ x ∈ parts,
          pairedFractionVerdict x.1 x.2.1 k tuning
            heldout x.2.2)
      → stageDisjoint parts
      → stageTrials parts ≠ []
        ∧ disjointTasks tuning heldout
        ∧ ((stageTrials parts).flatMap
            Trial.acceptedTasks).Nodup
        ∧ (∀ tr ∈ stageTrials parts,
            runClean tr.system)
        ∧ ∃ wins : List Trial,
            List.Sublist wins (stageTrials parts)
            ∧ stageNum parts
                ≤ stageDen parts * wins.length
            ∧ ∀ tr ∈ wins,
                heldoutVerdict k tuning heldout
                  tr.acceptedTasks tr.system
                ∧ strictlyBeats tr.system
                  tr.baseline := by
  intro parts
  induction parts with
  | nil => intro hne; exact absurd rfl hne
  | cons x rest ih =>
    intro _ hparts hdisj
    obtain ⟨p, q, a⟩ := x
    have ha : pairedFractionVerdict p q k tuning
        heldout a := hparts (p, q, a) (by simp)
    obtain ⟨wa, hsuba, hlena, hwina⟩ :=
      ha.2.2.2.2
    cases rest with
    | nil =>
      refine ⟨?_, ha.2.1, ?_, ?_, wa, ?_, ?_,
        hwina⟩
      · simpa [stageTrials] using ha.1
      · simpa [stageTrials] using ha.2.2.1
      · intro tr hm
        simp only [stageTrials, List.append_nil]
          at hm
        exact ha.2.2.2.1 tr hm
      · simpa [stageTrials] using hsuba
      · simp only [stageNum, stageDen, Nat.mul_one,
          Nat.mul_zero, Nat.add_zero]
        exact hlena
    | cons y rest' =>
      have hrest := ih (by simp)
        (fun z hz => hparts z (by simp [hz]))
        (List.pairwise_cons.mp hdisj).2
      obtain ⟨hne, hdisj', hnd, hclean, wr, hsubr,
        hlenr, hwinr⟩ := hrest
      have hcross : ∀ t ∈ a.flatMap
            Trial.acceptedTasks,
          t ∉ (stageTrials (y :: rest')).flatMap
            Trial.acceptedTasks := by
        intro t ht hmem
        rw [mem_stageTrials_accepted] at hmem
        obtain ⟨z, hz, htz⟩ := hmem
        exact (List.pairwise_cons.mp hdisj).1 z hz
          t ht htz
      obtain ⟨hne', hdisj'', hnd', hclean'⟩ :=
        pool_hygiene ha.1 ha.2.1 ha.2.2.1 hnd
          ha.2.2.2.1 hclean hcross
      refine ⟨hne', hdisj'', hnd', hclean',
        wa ++ wr, hsuba.append hsubr, ?_, ?_⟩
      · calc stageNum ((p, q, a) :: y :: rest')
            = stageDen (y :: rest')
                * (p * a.length)
              + q * stageNum (y :: rest') := by
              simp only [stageNum]; ac_rfl
          _ ≤ stageDen (y :: rest')
                * (q * wa.length)
              + q * (stageDen (y :: rest')
                * wr.length) :=
            Nat.add_le_add
              (Nat.mul_le_mul_left _ hlena)
              (Nat.mul_le_mul_left q hlenr)
          _ = stageDen ((p, q, a) :: y :: rest')
                * (wa ++ wr).length := by
              simp only [stageDen, List.length_append,
                Nat.mul_add]; ac_rfl
      · intro tr hm
        rw [List.mem_append] at hm
        cases hm with
        | inl hm => exact hwina tr hm
        | inr hm => exact hwinr tr hm

/-- Arbitrary staged omission, at-least: any
    finite stage list, each part meeting its own
    fraction and sharing no accepted task with
    another, pools to the exact length-weighted
    average over the complete run. -/
theorem pairedFraction_stage_list {k : Nat}
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    (hne : parts ≠ [])
    (hparts : ∀ x ∈ parts,
      pairedFractionVerdict x.1 x.2.1 k tuning
        heldout x.2.2)
    (hdisj : stageDisjoint parts) :
    pairedFractionVerdict (stageNum parts)
      (stageDen parts * (stageTrials parts).length)
      k tuning heldout (stageTrials parts) := by
  obtain ⟨hne', hdisj', hnd, hclean, wins, hsub,
    hlen, hwin⟩ :=
    stage_list_aux parts hne hparts hdisj
  refine ⟨hne', hdisj', hnd, hclean, wins, hsub,
    ?_, hwin⟩
  calc stageNum parts * (stageTrials parts).length
      = (stageTrials parts).length
          * stageNum parts := by ac_rfl
    _ ≤ (stageTrials parts).length
          * (stageDen parts * wins.length) :=
        Nat.mul_le_mul_left _ hlen
    _ = (stageDen parts
          * (stageTrials parts).length)
          * wins.length := by ac_rfl

/-- Induction core, strict: as the at-least core,
    with strict slack at every stage. -/
theorem stage_list_strict_aux {k : Nat}
    {tuning heldout : List Nat} :
    ∀ parts : List (Nat × Nat × List Trial),
      parts ≠ []
      → (∀ x ∈ parts, 0 < x.2.1
          ∧ pairedStrictFractionVerdict x.1 x.2.1
            k tuning heldout x.2.2)
      → stageDisjoint parts
      → stageTrials parts ≠ []
        ∧ disjointTasks tuning heldout
        ∧ ((stageTrials parts).flatMap
            Trial.acceptedTasks).Nodup
        ∧ (∀ tr ∈ stageTrials parts,
            runClean tr.system)
        ∧ ∃ wins : List Trial,
            List.Sublist wins (stageTrials parts)
            ∧ stageNum parts
                < stageDen parts * wins.length
            ∧ ∀ tr ∈ wins,
                heldoutVerdict k tuning heldout
                  tr.acceptedTasks tr.system
                ∧ strictlyBeats tr.system
                  tr.baseline := by
  intro parts
  induction parts with
  | nil => intro hne; exact absurd rfl hne
  | cons x rest ih =>
    intro _ hparts hdisj
    obtain ⟨p, q, a⟩ := x
    have ha := hparts (p, q, a) (by simp)
    obtain ⟨wa, hsuba, hlena, hwina⟩ :=
      ha.2.2.2.2.2
    cases rest with
    | nil =>
      refine ⟨?_, ha.2.2.1, ?_, ?_, wa, ?_, ?_,
        hwina⟩
      · simpa [stageTrials] using ha.2.1
      · simpa [stageTrials] using ha.2.2.2.1
      · intro tr hm
        simp only [stageTrials, List.append_nil]
          at hm
        exact ha.2.2.2.2.1 tr hm
      · simpa [stageTrials] using hsuba
      · simp only [stageNum, stageDen, Nat.mul_one,
          Nat.mul_zero, Nat.add_zero]
        exact hlena
    | cons y rest' =>
      have hrest := ih (by simp)
        (fun z hz => hparts z (by simp [hz]))
        (List.pairwise_cons.mp hdisj).2
      obtain ⟨hne, hdisj', hnd, hclean, wr, hsubr,
        hlenr, hwinr⟩ := hrest
      have hcross : ∀ t ∈ a.flatMap
            Trial.acceptedTasks,
          t ∉ (stageTrials (y :: rest')).flatMap
            Trial.acceptedTasks := by
        intro t ht hmem
        rw [mem_stageTrials_accepted] at hmem
        obtain ⟨z, hz, htz⟩ := hmem
        exact (List.pairwise_cons.mp hdisj).1 z hz
          t ht htz
      obtain ⟨hne', hdisj'', hnd', hclean'⟩ :=
        pool_hygiene ha.2.1 ha.2.2.1 ha.2.2.2.1 hnd
          ha.2.2.2.2.1 hclean hcross
      have hdenpos : 0 < stageDen (y :: rest') :=
        stageDen_pos (fun z hz =>
          (hparts z (by simp [hz])).1)
      refine ⟨hne', hdisj'', hnd', hclean',
        wa ++ wr, hsuba.append hsubr, ?_, ?_⟩
      · calc stageNum ((p, q, a) :: y :: rest')
            = stageDen (y :: rest')
                * (p * a.length)
              + q * stageNum (y :: rest') := by
              simp only [stageNum]; ac_rfl
          _ < stageDen (y :: rest')
                * (q * wa.length)
              + q * (stageDen (y :: rest')
                * wr.length) :=
            Nat.add_lt_add
              ((Nat.mul_lt_mul_left hdenpos).mpr
                hlena)
              ((Nat.mul_lt_mul_left ha.1).mpr hlenr)
          _ = stageDen ((p, q, a) :: y :: rest')
                * (wa ++ wr).length := by
              simp only [stageDen, List.length_append,
                Nat.mul_add]; ac_rfl
      · intro tr hm
        rw [List.mem_append] at hm
        cases hm with
        | inl hm => exact hwina tr hm
        | inr hm => exact hwinr tr hm

/-- Arbitrary staged omission, strict: every part
    strict with a positive denominator gives a
    strict complete claim at the exact weighted
    average, however many stages there were. -/
theorem pairedStrict_stage_list {k : Nat}
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    (hne : parts ≠ [])
    (hparts : ∀ x ∈ parts, 0 < x.2.1
      ∧ pairedStrictFractionVerdict x.1 x.2.1 k
        tuning heldout x.2.2)
    (hdisj : stageDisjoint parts) :
    pairedStrictFractionVerdict (stageNum parts)
      (stageDen parts * (stageTrials parts).length)
      k tuning heldout (stageTrials parts) := by
  obtain ⟨hne', hdisj', hnd, hclean, wins, hsub,
    hlen, hwin⟩ :=
    stage_list_strict_aux parts hne hparts hdisj
  have hpos : 0 < (stageTrials parts).length := by
    cases h : stageTrials parts with
    | nil => exact absurd h hne'
    | cons _ _ => simp
  refine ⟨hne', hdisj', hnd, hclean, wins, hsub,
    ?_, hwin⟩
  calc stageNum parts * (stageTrials parts).length
      = (stageTrials parts).length
          * stageNum parts := by ac_rfl
    _ < (stageTrials parts).length
          * (stageDen parts * wins.length) :=
        (Nat.mul_lt_mul_left hpos).mpr hlen
    _ = (stageDen parts
          * (stageTrials parts).length)
          * wins.length := by ac_rfl

/-- The empty stage list meets nothing: no trials
    ran, so there is no complete claim to quote. -/
theorem stage_list_empty_fails (p q k : Nat)
    (tuning heldout : List Nat) :
    ¬ pairedFractionVerdict p q k tuning heldout
        (stageTrials []) := by
  intro h
  exact h.1 rfl

/-- Honest limit, concretely: the arbitrary-stage
    average is sharp. One winning trial reported
    at 1/1 and three clean stalls dropped in three
    stages, each judged at 0/1, give exactly
    at-least one-quarter over the complete run —
    not strict one-quarter, not at-least
    one-third. -/
theorem arbitrary_staged_omission_sharp_concrete :
    ∃ parts : List (Nat × Nat × List Trial),
      (∀ x ∈ parts,
        pairedFractionVerdict x.1 x.2.1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] x.2.2)
      ∧ stageDisjoint parts
      ∧ pairedFractionVerdict 1 4 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (stageTrials parts)
      ∧ ¬ pairedStrictFractionVerdict 1 4 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (stageTrials parts)
      ∧ ¬ pairedFractionVerdict 1 3 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          (stageTrials parts) := by
  have hrep : pairedFractionVerdict 1 1 8 [100]
      [1, 2, 3, 4, 5, 6, 7, 8]
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩] :=
    paired_imp_pairedFraction (Nat.le_refl 1)
      paired_not_pairedStrict11_concrete.1
  have hstall : ∀ c : Nat,
      pairedFractionVerdict 0 1 8 [100]
        [1, 2, 3, 4, 5, 6, 7, 8]
        [⟨⟨0, 8, 0, 0, 100, c, c⟩,
            ⟨0, 8, 0, 0, 100, c, c⟩, []⟩] := by
    intro c
    rw [pairedFraction_zero_numerator_iff]
    refine ⟨by simp, ?_, by simp, ?_⟩
    · intro t ht
      simp at ht
      subst ht
      simp
    · intro tr hm
      simp at hm
      subst hm
      exact ⟨rfl, Nat.le_refl c⟩
  -- At most one trial in the complete run wins:
  -- the three stalls cannot strictly beat
  -- themselves.
  have hwins_le : ∀ wins : List Trial,
      List.Sublist wins
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩,
         ⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
            ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩,
         ⟨⟨0, 8, 0, 0, 100, 11, 11⟩,
            ⟨0, 8, 0, 0, 100, 11, 11⟩, []⟩,
         ⟨⟨0, 8, 0, 0, 100, 12, 12⟩,
            ⟨0, 8, 0, 0, 100, 12, 12⟩, []⟩]
      → (∀ tr ∈ wins,
          strictlyBeats tr.system tr.baseline)
      → wins.length ≤ 1 := by
    intro wins hsub hwin
    have hnd : wins.Nodup :=
      hsub.nodup (by decide)
    have hsubset : wins ⊆
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩] := by
      intro tr hm
      have hmem := hsub.subset hm
      simp only [List.mem_cons, List.not_mem_nil,
        or_false] at hmem ⊢
      cases hmem with
      | inl h => exact h
      | inr h =>
        cases h with
        | inl h =>
          subst h
          exact absurd (hwin _ hm)
            (strictlyBeats_irrefl _)
        | inr h =>
          cases h with
          | inl h =>
            subst h
            exact absurd (hwin _ hm)
              (strictlyBeats_irrefl _)
          | inr h =>
            subst h
            exact absurd (hwin _ hm)
              (strictlyBeats_irrefl _)
    have hle := List.Nodup.length_le_of_subset
      hnd hsubset
    simpa using hle
  refine ⟨[(1, 1,
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩]),
    (0, 1,
      [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
          ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩]),
    (0, 1,
      [⟨⟨0, 8, 0, 0, 100, 11, 11⟩,
          ⟨0, 8, 0, 0, 100, 11, 11⟩, []⟩]),
    (0, 1,
      [⟨⟨0, 8, 0, 0, 100, 12, 12⟩,
          ⟨0, 8, 0, 0, 100, 12, 12⟩, []⟩])],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hrep
    · exact hstall 10
    · exact hstall 11
    · exact hstall 12
  · simp [stageDisjoint]
  · have hparts : ∀ x ∈ [(1, 1,
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]),
      (0, 1,
        [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
            ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩]),
      (0, 1,
        [⟨⟨0, 8, 0, 0, 100, 11, 11⟩,
            ⟨0, 8, 0, 0, 100, 11, 11⟩, []⟩]),
      (0, 1,
        [⟨⟨0, 8, 0, 0, 100, 12, 12⟩,
            ⟨0, 8, 0, 0, 100, 12, 12⟩, []⟩])],
        pairedFractionVerdict x.1 x.2.1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8] x.2.2 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hrep
      · exact hstall 10
      · exact hstall 11
      · exact hstall 12
    have h := pairedFraction_stage_list
      (by simp) hparts (by simp [stageDisjoint])
    simpa [stageTrials, stageNum, stageDen]
      using h
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    have hle := hwins_le wins
      (by simpa [stageTrials] using hsub)
      (fun tr hm => (hwin tr hm).2)
    simp [stageTrials] at hlen
    omega
  · intro h
    obtain ⟨wins, hsub, hlen, hwin⟩ := h.2.2.2.2
    have hle := hwins_le wins
      (by simpa [stageTrials] using hsub)
      (fun tr hm => (hwin tr hm).2)
    simp [stageTrials] at hlen
    omega

#print axioms mem_stageTrials_accepted
#print axioms stageDen_pos
#print axioms stage_list_aux
#print axioms pairedFraction_stage_list
#print axioms stage_list_strict_aux
#print axioms pairedStrict_stage_list
#print axioms stage_list_empty_fails
#print axioms arbitrary_staged_omission_sharp_concrete
