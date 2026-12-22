import ContentBoundFloorGate

/-! Phase 246: Distinct-roster floor gate —
Phase 245 binds report contents to the committed
roster, but a duplicated expected record is
covered by one presented copy, so a roster can
pad itself with copies of the strong record and
still quote 7 from a single presentation. Phase
246 requires the committed roster itself to be
duplicate-free (`List.Nodup`): `distinctFloor`
quotes the content-bound floor only for a
duplicate-free roster, and any duplicated
expected record collapses the quote to 0
(`distinctFloor_eq_zero_of_dup`). The distinct
quote never exceeds Phase 245's content-bound
quote (`distinctFloor_le_contentBound`) — the
distinctness requirement only tightens.

Honest limits, proved concretely
(`distinct_roster_floor_concrete`): the full
distinct roster quotes 2, omission quotes 0, the
relabelling forgery quotes 0, and the duplicated
strong roster that quoted 7 in Phase 245 now
quotes 0; but a roster listing only the strong
record is duplicate-free and still quotes 7, so
lodgement before results are known — proving the
roster was not chosen after seeing outcomes —
remains outside this gate. Lodgement timing,
coverage truth, sealed tasks, honest spend,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- The distinct-roster quote: the content-bound
    floor when the committed roster has no
    duplicated expected record, otherwise 0. -/
def distinctFloor (roster l : List TaggedTrial) :
    Nat :=
  if decide roster.Nodup then
    contentBoundFloor roster l
  else 0

/-- A duplicate-free roster quotes exactly the
    content-bound floor. -/
theorem distinctFloor_of_nodup
    {roster l : List TaggedTrial}
    (hnd : roster.Nodup) :
    distinctFloor roster l
      = contentBoundFloor roster l := by
  unfold distinctFloor
  rw [if_pos (decide_eq_true hnd)]

/-- A duplicated expected record collapses the
    quote to 0, however strong the presented
    records are. -/
theorem distinctFloor_eq_zero_of_dup
    {roster l : List TaggedTrial}
    (hdup : ¬ roster.Nodup) :
    distinctFloor roster l = 0 := by
  unfold distinctFloor
  rw [if_neg]
  intro h
  exact hdup (of_decide_eq_true h)

/-- No commitment, no quote (the empty roster is
    duplicate-free but Phase 245 already quotes
    0 for it). -/
theorem distinctFloor_empty_roster
    (l : List TaggedTrial) :
    distinctFloor [] l = 0 := by
  rw [distinctFloor_of_nodup List.nodup_nil,
      contentBoundFloor_empty_roster]

/-- Distinctness only tightens: the distinct
    quote never exceeds Phase 245's content-bound
    quote over the same roster. -/
theorem distinctFloor_le_contentBound
    (roster l : List TaggedTrial) :
    distinctFloor roster l
      ≤ contentBoundFloor roster l := by
  unfold distinctFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never exceeds the order-free
    floor of what was presented. -/
theorem distinctFloor_le_orderFree
    (roster l : List TaggedTrial) :
    distinctFloor roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans (distinctFloor_le_contentBound _ _)
    (contentBoundFloor_le_orderFree _ _)

/-- A fully presented, non-empty, duplicate-free
    roster quotes exactly the order-free floor. -/
theorem distinctFloor_of_covered
    {roster l : List TaggedTrial}
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    distinctFloor roster l = orderFreeFloor l := by
  rw [distinctFloor_of_nodup hnd,
      contentBoundFloor_of_covered hne hcov]

/-- Omission still collapses the quote. -/
theorem distinctFloor_eq_zero_of_missing
    {roster l : List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    distinctFloor roster l = 0 := by
  unfold distinctFloor
  split
  · exact contentBoundFloor_eq_zero_of_missing
      hp hmiss
  · rfl

/-- Once covered under a duplicate-free roster,
    appending records never raises the quote. -/
theorem distinctFloor_append_le_of_covered
    {roster l extra : List TaggedTrial}
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    distinctFloor roster (l ++ extra)
      ≤ distinctFloor roster l := by
  rw [distinctFloor_of_nodup hnd,
      distinctFloor_of_nodup hnd]
  exact contentBoundFloor_append_le_of_covered
    hne hcov

/-- Reordering the report cannot move the
    distinct quote. -/
theorem distinctFloor_perm_l
    {roster l m : List TaggedTrial}
    (h : List.Perm l m) :
    distinctFloor roster l
      = distinctFloor roster m := by
  unfold distinctFloor
  split
  · exact contentBoundFloor_perm_l h
  · rfl

/-- Reordering the committed roster cannot move
    the quote either: duplicate-freeness is
    permutation-invariant. -/
theorem distinctFloor_perm_roster
    {roster roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    distinctFloor roster l
      = distinctFloor roster' l := by
  by_cases hnd : roster.Nodup
  · have hnd' : roster'.Nodup :=
      h.nodup_iff.mp hnd
    rw [distinctFloor_of_nodup hnd,
        distinctFloor_of_nodup hnd',
        contentBoundFloor_perm_roster h]
  · have hnd' : ¬ roster'.Nodup :=
      fun hd => hnd (h.nodup_iff.mpr hd)
    rw [distinctFloor_eq_zero_of_dup hnd,
        distinctFloor_eq_zero_of_dup hnd']

/-- Under a covered duplicate-free roster, every
    expected record caps the quote by its own
    score. -/
theorem distinctFloor_le_expected_score
    {roster l : List TaggedTrial}
    {p : TaggedTrial} (hne : roster ≠ [])
    (hnd : roster.Nodup)
    (hcov : ∀ q ∈ roster, q ∈ l)
    (hp : p ∈ roster) :
    distinctFloor roster l ≤ trialScore p.2 := by
  rw [distinctFloor_of_nodup hnd]
  exact contentBoundFloor_le_expected_score
    hne hcov hp

/-- Honest limits, concretely: the full distinct
    roster quotes 2; omitting the weak record
    quotes 0; the relabelling forgery quotes 0;
    the duplicated strong roster that quoted 7
    under Phase 245 now quotes 0; but a roster
    listing only the strong record is
    duplicate-free and still quotes 7, so
    lodgement before results remain outside this
    gate. -/
theorem distinct_roster_floor_concrete :
    distinctFloor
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
    ∧ distinctFloor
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
    ∧ distinctFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0
    ∧ distinctFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms distinctFloor_of_nodup
#print axioms distinctFloor_eq_zero_of_dup
#print axioms distinctFloor_empty_roster
#print axioms distinctFloor_le_contentBound
#print axioms distinctFloor_le_orderFree
#print axioms distinctFloor_of_covered
#print axioms distinctFloor_eq_zero_of_missing
#print axioms distinctFloor_append_le_of_covered
#print axioms distinctFloor_perm_l
#print axioms distinctFloor_perm_roster
#print axioms distinctFloor_le_expected_score
#print axioms distinct_roster_floor_concrete
