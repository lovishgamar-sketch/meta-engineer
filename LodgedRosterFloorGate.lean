import DistinctRosterFloorGate

/-! Phase 247: Lodged-roster floor gate —
Phase 246 requires a duplicate-free, content-bound
roster, but a roster listing only the strong record
is duplicate-free and still quotes 7 if it was chosen
after seeing outcomes. Phase 247 adds lodgement
timing: `lodgedFloor` quotes the distinct floor only
when the roster was lodged strictly before results
were known (`lodgeTime < resultTime`); a roster
lodged at or after results collapses to 0
(`lodgedFloor_eq_zero_of_late`). The lodged quote
never exceeds Phase 246's distinct quote
(`lodgedFloor_le_distinct`) — timing only tightens.

Honest limits, proved concretely
(`lodged_roster_floor_concrete`): the full roster
lodged early quotes 2; the strong-only roster that
quoted 7 under Phase 246 now quotes 0 when lodged
late or exactly at results; but that same strong-only
roster lodged early still quotes 7, so this gate
proves ordering of the two supplied timestamps, not
that the roster was honestly chosen, complete, or
that either timestamp is authentic. Timestamp
authenticity, roster completeness, coverage truth,
sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no such trial
has run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- The lodged-roster quote: the distinct floor when
    the roster was lodged strictly before results,
    otherwise 0. -/
def lodgedFloor (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if lodgeTime < resultTime then
    distinctFloor roster l
  else 0

/-- A roster lodged before results quotes exactly
    the distinct floor. -/
theorem lodgedFloor_of_early
    {lodgeTime resultTime : Nat}
    {roster l : List TaggedTrial}
    (h : lodgeTime < resultTime) :
    lodgedFloor lodgeTime resultTime roster l
      = distinctFloor roster l := by
  unfold lodgedFloor
  rw [if_pos h]

/-- A roster lodged at or after results collapses
    the quote to 0, however strong the records. -/
theorem lodgedFloor_eq_zero_of_late
    {lodgeTime resultTime : Nat}
    {roster l : List TaggedTrial}
    (h : resultTime ≤ lodgeTime) :
    lodgedFloor lodgeTime resultTime roster l = 0 := by
  unfold lodgedFloor
  rw [if_neg (Nat.not_lt.mpr h)]

/-- Lodging exactly at results is already too late. -/
theorem lodgedFloor_at_results
    (t : Nat) (roster l : List TaggedTrial) :
    lodgedFloor t t roster l = 0 :=
  lodgedFloor_eq_zero_of_late (Nat.le_refl t)

/-- No commitment, no quote, even when early. -/
theorem lodgedFloor_empty_roster
    (lodgeTime resultTime : Nat)
    (l : List TaggedTrial) :
    lodgedFloor lodgeTime resultTime [] l = 0 := by
  unfold lodgedFloor
  split
  · exact distinctFloor_empty_roster l
  · rfl

/-- Timing only tightens: never above Phase 246. -/
theorem lodgedFloor_le_distinct
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    lodgedFloor lodgeTime resultTime roster l
      ≤ distinctFloor roster l := by
  unfold lodgedFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free floor. -/
theorem lodgedFloor_le_orderFree
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    lodgedFloor lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans (lodgedFloor_le_distinct _ _ _ _)
    (distinctFloor_le_orderFree _ _)

/-- Early, covered, non-empty, duplicate-free:
    quotes exactly the order-free floor (liveness —
    the gate does not reject everything). -/
theorem lodgedFloor_of_covered
    {lodgeTime resultTime : Nat}
    {roster l : List TaggedTrial}
    (ht : lodgeTime < resultTime)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    lodgedFloor lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [lodgedFloor_of_early ht,
      distinctFloor_of_covered hne hnd hcov]

/-- Omission still collapses the quote. -/
theorem lodgedFloor_eq_zero_of_missing
    {lodgeTime resultTime : Nat}
    {roster l : List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    lodgedFloor lodgeTime resultTime roster l = 0 := by
  unfold lodgedFloor
  split
  · exact distinctFloor_eq_zero_of_missing hp hmiss
  · rfl

/-- Once covered early, appending never raises it. -/
theorem lodgedFloor_append_le_of_covered
    {lodgeTime resultTime : Nat}
    {roster l extra : List TaggedTrial}
    (ht : lodgeTime < resultTime)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    lodgedFloor lodgeTime resultTime roster
        (l ++ extra)
      ≤ lodgedFloor lodgeTime resultTime roster l := by
  rw [lodgedFloor_of_early ht, lodgedFloor_of_early ht]
  exact distinctFloor_append_le_of_covered
    hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem lodgedFloor_perm_l
    {lodgeTime resultTime : Nat}
    {roster l m : List TaggedTrial}
    (h : List.Perm l m) :
    lodgedFloor lodgeTime resultTime roster l
      = lodgedFloor lodgeTime resultTime roster m := by
  unfold lodgedFloor
  split
  · exact distinctFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem lodgedFloor_perm_roster
    {lodgeTime resultTime : Nat}
    {roster roster' l : List TaggedTrial}
    (h : List.Perm roster roster') :
    lodgedFloor lodgeTime resultTime roster l
      = lodgedFloor lodgeTime resultTime roster' l := by
  unfold lodgedFloor
  split
  · exact distinctFloor_perm_roster h
  · rfl

/-- Honest limits, concretely: full roster early
    quotes 2; strong-only roster late quotes 0 and
    at-results quotes 0 (Phase 246 quoted 7); but
    strong-only lodged early still quotes 7, so
    timestamp authenticity and roster completeness
    remain outside this gate. -/
theorem lodged_roster_floor_concrete :
    lodgedFloor 1 2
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
    ∧ lodgedFloor 3 2
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0
    ∧ lodgedFloor 2 2
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0
    ∧ lodgedFloor 1 2
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms lodgedFloor_of_early
#print axioms lodgedFloor_eq_zero_of_late
#print axioms lodgedFloor_at_results
#print axioms lodgedFloor_empty_roster
#print axioms lodgedFloor_le_distinct
#print axioms lodgedFloor_le_orderFree
#print axioms lodgedFloor_of_covered
#print axioms lodgedFloor_eq_zero_of_missing
#print axioms lodgedFloor_append_le_of_covered
#print axioms lodgedFloor_perm_l
#print axioms lodgedFloor_perm_roster
#print axioms lodged_roster_floor_concrete
