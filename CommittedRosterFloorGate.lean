import OmissionFloorGate

/-! Phase 244: Committed roster floor gate —
Phase 243 proved omission is the only lever left
on the order-free quote, and that omission is
undetectable from inside the report. Phase 244
moves the check outside the report: a roster of
trial identities is committed before the report
is quoted, and the quote is the order-free floor
only when every roster identity is actually
presented; a missing identity collapses the
quote to 0 (`committedFloor_eq_zero_of_missing`),
an empty roster quotes 0
(`committedFloor_empty_roster`), and duplicating
a strong record cannot substitute for the missing
weak one. Once covered, appending more records
never raises the quote
(`committedFloor_append_le_of_covered`), and the
quote is invariant under reordering either the
report or the roster.

Honest limits, proved concretely
(`committed_roster_floor_concrete`): the roster
binds tags, not record contents — relabelling a
copy of the strong record with the weak trial's
tag quotes 7, so content binding (a hash or
signature over the record, lodged before results
are known) remains necessary and stays in the
TCB. A roster with a duplicated identity is
covered by one record, so the committed roster
itself must be distinct and lodged honestly.
Roster commitment, tag assignment, content
binding, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- Every committed roster identity is presented
    by some record in the report (computable
    check). -/
def rosterCovered (roster : List Nat)
    (l : List TaggedTrial) : Bool :=
  roster.all fun id => l.any fun p => p.1 == id

/-- The coverage check means what it says. -/
theorem rosterCovered_iff
    {roster : List Nat} {l : List TaggedTrial} :
    rosterCovered roster l = true
      ↔ ∀ id ∈ roster, ∃ p ∈ l, p.1 = id := by
  unfold rosterCovered
  rw [List.all_eq_true]
  constructor
  · intro h id hid
    have := h id hid
    rw [List.any_eq_true] at this
    obtain ⟨p, hp, hpid⟩ := this
    exact ⟨p, hp, by simpa using hpid⟩
  · intro h id hid
    rw [List.any_eq_true]
    obtain ⟨p, hp, hpid⟩ := h id hid
    exact ⟨p, hp, by simp [hpid]⟩

/-- The committed-roster quote: the order-free
    floor when a non-empty committed roster is
    fully presented, otherwise 0. -/
def committedFloor (roster : List Nat)
    (l : List TaggedTrial) : Nat :=
  if roster = [] then 0
  else if rosterCovered roster l then
    orderFreeFloor l
  else 0

/-- A fully presented non-empty roster quotes
    exactly the order-free floor: nothing is lost
    beyond Phase 242's conservatism. -/
theorem committedFloor_of_covered
    {roster : List Nat} {l : List TaggedTrial}
    (hne : roster ≠ [])
    (hcov : ∀ id ∈ roster, ∃ p ∈ l, p.1 = id) :
    committedFloor roster l = orderFreeFloor l := by
  unfold committedFloor
  rw [if_neg hne,
      if_pos (rosterCovered_iff.mpr hcov)]

/-- Omission collapses the quote: if any roster
    identity is presented by no record, the quote
    is 0 however strong the presented records
    are. -/
theorem committedFloor_eq_zero_of_missing
    {roster : List Nat} {l : List TaggedTrial}
    {id : Nat} (hid : id ∈ roster)
    (hmiss : ∀ p ∈ l, p.1 ≠ id) :
    committedFloor roster l = 0 := by
  unfold committedFloor
  have hne : roster ≠ [] := by
    rintro rfl; cases hid
  rw [if_neg hne, if_neg]
  intro hcov
  obtain ⟨p, hp, hpid⟩ :=
    rosterCovered_iff.mp hcov id hid
  exact hmiss p hp hpid

/-- No commitment, no quote: an empty roster
    quotes 0 even over a strong report. -/
theorem committedFloor_empty_roster
    (l : List TaggedTrial) :
    committedFloor [] l = 0 := rfl

/-- The committed quote never exceeds the
    order-free floor of what was presented. -/
theorem committedFloor_le_orderFree
    (roster : List Nat) (l : List TaggedTrial) :
    committedFloor roster l ≤ orderFreeFloor l := by
  unfold committedFloor
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

/-- Coverage is preserved by appending records:
    completion can only be gained, not lost. -/
theorem rosterCovered_append_of_left
    {roster : List Nat} {l extra : List TaggedTrial}
    (hcov : (∀ id ∈ roster, ∃ p ∈ l, p.1 = id)) :
    (∀ id ∈ roster, ∃ p ∈ l ++ extra, p.1 = id) := by
  intro id hid
  obtain ⟨p, hp, hpid⟩ := hcov id hid
  exact ⟨p, List.mem_append_left extra hp, hpid⟩

/-- Once the roster is covered, appending records
    never raises the quote: padding a complete
    report buys nothing, and a weaker appended
    record still caps it. -/
theorem committedFloor_append_le_of_covered
    {roster : List Nat} {l extra : List TaggedTrial}
    (hne : roster ≠ [])
    (hcov : (∀ id ∈ roster, ∃ p ∈ l, p.1 = id)) :
    committedFloor roster (l ++ extra)
      ≤ committedFloor roster l := by
  rw [committedFloor_of_covered hne
        (rosterCovered_append_of_left hcov),
      committedFloor_of_covered hne hcov]
  have hl : l ≠ [] := by
    cases roster with
    | nil => exact absurd rfl hne
    | cons id rest =>
      obtain ⟨p, hp, -⟩ := hcov id (by simp)
      cases l with
      | nil => cases hp
      | cons q qs => simp
  exact orderFreeFloor_append_le hl

/-- Reordering the report cannot move the
    committed quote. -/
theorem committedFloor_perm_l
    {roster : List Nat} {l m : List TaggedTrial}
    (h : List.Perm l m) :
    committedFloor roster l
      = committedFloor roster m := by
  by_cases hne : roster = []
  · subst hne
    rw [committedFloor_empty_roster,
        committedFloor_empty_roster]
  · by_cases hcov :
        ∀ id ∈ roster, ∃ p ∈ l, p.1 = id
    · have hcovm :
          ∀ id ∈ roster, ∃ p ∈ m, p.1 = id := by
        intro id hid
        obtain ⟨p, hp, hpid⟩ := hcov id hid
        exact ⟨p, h.subset hp, hpid⟩
      rw [committedFloor_of_covered hne hcov,
          committedFloor_of_covered hne hcovm,
          orderFreeFloor_perm h]
    · have hnotm :
          ¬ ∀ id ∈ roster, ∃ p ∈ m, p.1 = id := by
        intro hm
        apply hcov
        intro id hid
        obtain ⟨p, hp, hpid⟩ := hm id hid
        exact ⟨p, h.symm.subset hp, hpid⟩
      unfold committedFloor
      rw [if_neg hne, if_neg hne,
          if_neg (fun hc =>
            hcov (rosterCovered_iff.mp hc)),
          if_neg (fun hc =>
            hnotm (rosterCovered_iff.mp hc))]

/-- Reordering the committed roster cannot move
    the quote either. -/
theorem committedFloor_perm_roster
    {roster roster' : List Nat}
    {l : List TaggedTrial}
    (h : List.Perm roster roster') :
    committedFloor roster l
      = committedFloor roster' l := by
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
    by_cases hcov :
        ∀ id ∈ roster, ∃ p ∈ l, p.1 = id
    · have hcov' :
          ∀ id ∈ roster', ∃ p ∈ l, p.1 = id :=
        fun id hid => hcov id (h.symm.subset hid)
      rw [committedFloor_of_covered hne hcov,
          committedFloor_of_covered hne' hcov']
    · have hnot' :
          ¬ ∀ id ∈ roster', ∃ p ∈ l, p.1 = id := by
        intro hm
        apply hcov
        exact fun id hid => hm id (h.subset hid)
      unfold committedFloor
      rw [if_neg hne, if_neg hne',
          if_neg (fun hc =>
            hcov (rosterCovered_iff.mp hc)),
          if_neg (fun hc =>
            hnot' (rosterCovered_iff.mp hc))]

/-- Under a covered roster, every roster identity
    caps the quote through a presented record
    carrying its tag: the weakest committed trial
    still bounds the headline. -/
theorem committedFloor_le_roster_score
    {roster : List Nat} {l : List TaggedTrial}
    {id : Nat} (hne : roster ≠ [])
    (hcov : (∀ id ∈ roster, ∃ p ∈ l, p.1 = id))
    (hid : id ∈ roster) :
    ∃ p ∈ l, p.1 = id
      ∧ committedFloor roster l
          ≤ trialScore p.2 := by
  obtain ⟨p, hp, hpid⟩ := hcov id hid
  refine ⟨p, hp, hpid, ?_⟩
  rw [committedFloor_of_covered hne hcov]
  exact orderFreeFloor_le_score hp

/-- Honest limits, concretely: the full roster
    quotes 2; omitting the weak record collapses
    the quote to 0 where Phase 243 quoted 7;
    duplicating the strong record under its own
    tag still quotes 0; but relabelling that copy
    with the weak trial's tag quotes 7 — the
    roster binds tags, not contents. An empty
    roster quotes 0, and a duplicated roster
    identity is covered by a single record. -/
theorem committed_roster_floor_concrete :
    committedFloor [1, 2]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
      = 2
    ∧ committedFloor [1, 2]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0
    ∧ committedFloor [1, 2]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0
    ∧ committedFloor [1, 2]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7
    ∧ committedFloor []
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0
    ∧ committedFloor [1, 1]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms rosterCovered_iff
#print axioms committedFloor_of_covered
#print axioms committedFloor_eq_zero_of_missing
#print axioms committedFloor_empty_roster
#print axioms committedFloor_le_orderFree
#print axioms rosterCovered_append_of_left
#print axioms committedFloor_append_le_of_covered
#print axioms committedFloor_perm_l
#print axioms committedFloor_perm_roster
#print axioms committedFloor_le_roster_score
#print axioms committed_roster_floor_concrete
