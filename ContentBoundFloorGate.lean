import CommittedRosterFloorGate

/-! Phase 245: Content-bound floor gate —
Phase 244's committed roster binds trial tags,
not record contents: relabelling a copy of the
strong record with the weak trial's tag quoted 7.
Phase 245 binds contents: the pre-committed
roster now lists the exact expected records
(tag and full trial), and the quote is the
order-free floor only when every expected record
is presented verbatim; any missing or altered
record collapses the quote to 0
(`contentBoundFloor_eq_zero_of_missing`). The
content-bound quote never exceeds Phase 244's
tag-only quote over the same roster
(`contentBoundFloor_le_committed`), so binding
contents can only tighten, never loosen.

Honest limits, proved concretely
(`content_bound_floor_concrete`): a duplicated
expected record is covered by one presented copy,
so the committed roster itself must be distinct;
and a roster committed after results are known
can simply list only the strong record and quote
7 — this gate binds the report to the roster, it
cannot prove the roster was lodged before the
results existed. Lodgement timing, roster
distinctness, coverage truth, sealed tasks,
honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- Every committed expected record is presented
    verbatim in the report (computable check). -/
def contentCovered (roster l : List TaggedTrial) :
    Bool :=
  roster.all fun p => decide (p ∈ l)

/-- The coverage check means what it says. -/
theorem contentCovered_iff
    {roster l : List TaggedTrial} :
    contentCovered roster l = true
      ↔ ∀ p ∈ roster, p ∈ l := by
  unfold contentCovered
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    exact of_decide_eq_true (h p hp)
  · intro h p hp
    exact decide_eq_true (h p hp)

/-- The content-bound quote: the order-free floor
    when a non-empty committed roster of exact
    records is fully presented, otherwise 0. -/
def contentBoundFloor (roster l : List TaggedTrial) :
    Nat :=
  if roster = [] then 0
  else if contentCovered roster l then
    orderFreeFloor l
  else 0

/-- A fully presented non-empty roster quotes
    exactly the order-free floor. -/
theorem contentBoundFloor_of_covered
    {roster l : List TaggedTrial}
    (hne : roster ≠ [])
    (hcov : ∀ p ∈ roster, p ∈ l) :
    contentBoundFloor roster l
      = orderFreeFloor l := by
  unfold contentBoundFloor
  rw [if_neg hne,
      if_pos (contentCovered_iff.mpr hcov)]

/-- Omission or alteration collapses the quote:
    if any expected record is not presented
    verbatim, the quote is 0 however strong the
    presented records are. A relabelled or edited
    copy is a different record, so it does not
    cover the expectation. -/
theorem contentBoundFloor_eq_zero_of_missing
    {roster l : List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    contentBoundFloor roster l = 0 := by
  unfold contentBoundFloor
  have hne : roster ≠ [] := by
    rintro rfl; cases hp
  rw [if_neg hne, if_neg]
  intro hcov
  exact hmiss (contentCovered_iff.mp hcov p hp)

/-- No commitment, no quote. -/
theorem contentBoundFloor_empty_roster
    (l : List TaggedTrial) :
    contentBoundFloor [] l = 0 := rfl

/-- The content-bound quote never exceeds the
    order-free floor of what was presented. -/
theorem contentBoundFloor_le_orderFree
    (roster l : List TaggedTrial) :
    contentBoundFloor roster l
      ≤ orderFreeFloor l := by
  unfold contentBoundFloor
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

/-- Binding contents only tightens: the
    content-bound quote never exceeds Phase 244's
    tag-only committed quote over the same
    roster's tags. -/
theorem contentBoundFloor_le_committed
    (roster l : List TaggedTrial) :
    contentBoundFloor roster l
      ≤ committedFloor (roster.map Prod.fst) l := by
  by_cases hne : roster = []
  · subst hne
    simp [contentBoundFloor_empty_roster]
  · by_cases hcov : ∀ p ∈ roster, p ∈ l
    · have htag : ∀ id ∈ roster.map Prod.fst,
          ∃ q ∈ l, q.1 = id := by
        intro id hid
        obtain ⟨p, hp, rfl⟩ :=
          List.mem_map.mp hid
        exact ⟨p, hcov p hp, rfl⟩
      have hne' : roster.map Prod.fst ≠ [] := by
        intro he
        apply hne
        exact List.map_eq_nil_iff.mp he
      rw [contentBoundFloor_of_covered hne hcov,
          committedFloor_of_covered hne' htag]
      exact Nat.le_refl _
    · have hex : ∃ p, p ∈ roster ∧ p ∉ l :=
        Classical.byContradiction fun hnex =>
          hcov fun p hp =>
            Classical.byContradiction fun hmiss =>
              hnex ⟨p, hp, hmiss⟩
      obtain ⟨p, hp, hmiss⟩ := hex
      rw [contentBoundFloor_eq_zero_of_missing
        hp hmiss]
      exact Nat.zero_le _

/-- Coverage is preserved by appending records. -/
theorem contentCovered_append_of_left
    {roster l extra : List TaggedTrial}
    (hcov : ∀ p ∈ roster, p ∈ l) :
    ∀ p ∈ roster, p ∈ l ++ extra :=
  fun p hp =>
    List.mem_append_left extra (hcov p hp)

/-- Once covered, appending records never raises
    the quote. -/
theorem contentBoundFloor_append_le_of_covered
    {roster l extra : List TaggedTrial}
    (hne : roster ≠ [])
    (hcov : ∀ p ∈ roster, p ∈ l) :
    contentBoundFloor roster (l ++ extra)
      ≤ contentBoundFloor roster l := by
  rw [contentBoundFloor_of_covered hne
        (contentCovered_append_of_left hcov),
      contentBoundFloor_of_covered hne hcov]
  have hl : l ≠ [] := by
    cases roster with
    | nil => exact absurd rfl hne
    | cons p rest =>
      have hp := hcov p (by simp)
      cases l with
      | nil => cases hp
      | cons q qs => simp
  exact orderFreeFloor_append_le hl

/-- Reordering the report cannot move the
    content-bound quote. -/
theorem contentBoundFloor_perm_l
    {roster l m : List TaggedTrial}
    (h : List.Perm l m) :
    contentBoundFloor roster l
      = contentBoundFloor roster m := by
  by_cases hne : roster = []
  · subst hne
    rw [contentBoundFloor_empty_roster,
        contentBoundFloor_empty_roster]
  · by_cases hcov : ∀ p ∈ roster, p ∈ l
    · have hcovm : ∀ p ∈ roster, p ∈ m :=
        fun p hp => h.subset (hcov p hp)
      rw [contentBoundFloor_of_covered hne hcov,
          contentBoundFloor_of_covered hne hcovm,
          orderFreeFloor_perm h]
    · have hnotm : ¬ ∀ p ∈ roster, p ∈ m := by
        intro hm
        apply hcov
        exact fun p hp => h.symm.subset (hm p hp)
      unfold contentBoundFloor
      rw [if_neg hne, if_neg hne,
          if_neg (fun hc =>
            hcov (contentCovered_iff.mp hc)),
          if_neg (fun hc =>
            hnotm (contentCovered_iff.mp hc))]

/-- Reordering the committed roster cannot move
    the quote either. -/
theorem contentBoundFloor_perm_roster
    {roster roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    contentBoundFloor roster l
      = contentBoundFloor roster' l := by
  by_cases hne : roster = []
  · have hne' : roster' = [] := by
      have hlen := h.length_eq
      rw [hne] at hlen
      exact List.length_eq_zero_iff.mp hlen.symm
    subst hne; subst hne'; rfl
  · have hne' : roster' ≠ [] := by
      intro he
      apply hne
      have hlen := h.length_eq
      rw [he] at hlen
      exact List.length_eq_zero_iff.mp hlen
    by_cases hcov : ∀ p ∈ roster, p ∈ l
    · have hcov' : ∀ p ∈ roster', p ∈ l :=
        fun p hp => hcov p (h.symm.subset hp)
      rw [contentBoundFloor_of_covered hne hcov,
          contentBoundFloor_of_covered hne' hcov']
    · have hnot' : ¬ ∀ p ∈ roster', p ∈ l := by
        intro hm
        apply hcov
        exact fun p hp => hm p (h.subset hp)
      unfold contentBoundFloor
      rw [if_neg hne, if_neg hne',
          if_neg (fun hc =>
            hcov (contentCovered_iff.mp hc)),
          if_neg (fun hc =>
            hnot' (contentCovered_iff.mp hc))]

/-- Under a covered roster, every expected record
    caps the quote by its own score: the weakest
    committed trial still bounds the headline,
    now by content, not just by tag. -/
theorem contentBoundFloor_le_expected_score
    {roster l : List TaggedTrial}
    {p : TaggedTrial} (hne : roster ≠ [])
    (hcov : ∀ q ∈ roster, q ∈ l)
    (hp : p ∈ roster) :
    contentBoundFloor roster l
      ≤ trialScore p.2 := by
  rw [contentBoundFloor_of_covered hne hcov]
  exact orderFreeFloor_le_score (hcov p hp)

/-- Honest limits, concretely: the full roster
    quotes 2; omitting the weak record quotes 0;
    Phase 244's relabelling forgery — a copy of
    the strong record carrying the weak tag —
    now quotes 0, not 7; but a duplicated
    expected record is covered by one copy, and
    a roster listing only the strong record
    quotes 7, so distinctness and lodgement
    before results remain outside this gate. -/
theorem content_bound_floor_concrete :
    contentBoundFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
      = 2
    ∧ contentBoundFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0
    ∧ contentBoundFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0
    ∧ contentBoundFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7
    ∧ contentBoundFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms contentCovered_iff
#print axioms contentBoundFloor_of_covered
#print axioms contentBoundFloor_eq_zero_of_missing
#print axioms contentBoundFloor_empty_roster
#print axioms contentBoundFloor_le_orderFree
#print axioms contentBoundFloor_le_committed
#print axioms contentCovered_append_of_left
#print axioms contentBoundFloor_append_le_of_covered
#print axioms contentBoundFloor_perm_l
#print axioms contentBoundFloor_perm_roster
#print axioms contentBoundFloor_le_expected_score
#print axioms content_bound_floor_concrete
