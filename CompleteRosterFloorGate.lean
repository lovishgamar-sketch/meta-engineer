import LodgedRosterFloorGate

/-! Phase 248: Complete-roster floor gate —
Phase 247 requires early lodgement, but a roster
listing only the strong record lodged early still
quotes 7. Phase 248 adds roster completeness
against a declared universe: `completeFloor`
quotes the lodged floor only when the declared universe is
non-empty and every declared record is in the
roster; a declared record missing from the roster
collapses the quote to 0
(`completeFloor_eq_zero_of_missing_universe`), as
does an empty declared universe. The complete quote never
exceeds Phase 247's lodged quote
(`completeFloor_le_lodged`) — completeness only
tightens.

Honest limits, proved concretely
(`complete_roster_floor_concrete`): the full
universe and roster lodged early quotes 2; the
strong-only roster lodged early now quotes 0
against the full universe (Phase 247 quoted 7);
but if the declared universe itself lists only
the strong record, it still quotes 7, so this
gate proves roster ⊇ declared universe, not that
the declared universe was honestly or completely
chosen. Universe authenticity/completeness,
timestamp authenticity, coverage truth, sealed
tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no such
trial has run against one, and no lower-cost,
margin, or superiority claim is made. -/

/-- The complete-roster quote: the lodged floor
    when the declared universe is non-empty and
    every declared record is in the roster,
    otherwise 0. -/
def completeFloor (declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  if (!declared.isEmpty
      && declared.all (fun p => roster.contains p))
  then lodgedFloor lodgeTime resultTime roster l
  else 0

/-- A non-empty declared fully contained in the
    roster quotes exactly the lodged floor. -/
theorem completeFloor_of_complete
    {declared roster l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (hne : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster) :
    completeFloor declared lodgeTime resultTime
        roster l
      = lodgedFloor lodgeTime resultTime roster l := by
  unfold completeFloor
  rw [if_pos]
  rw [Bool.and_eq_true]
  constructor
  · cases declared with
    | nil => exact absurd rfl hne
    | cons a t => rfl
  · rw [List.all_eq_true]
    intro p hp
    exact List.contains_iff_mem.mpr (hsub p hp)

/-- A declared record missing from the roster
    collapses the quote to 0, however early the
    lodgement and however strong the roster. -/
theorem completeFloor_eq_zero_of_missing_universe
    {declared roster l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    {p : TaggedTrial} (hp : p ∈ declared)
    (hmiss : p ∉ roster) :
    completeFloor declared lodgeTime resultTime
        roster l = 0 := by
  unfold completeFloor
  rw [if_neg]
  intro hc
  have hall := (Bool.and_eq_true _ _).mp hc |>.2
  have hmem := List.contains_iff_mem.mp
    (List.all_eq_true.mp hall p hp)
  exact hmiss hmem

/-- An empty declared universe quotes nothing:
    completeness cannot be vacuous. -/
theorem completeFloor_empty_universe
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    completeFloor [] lodgeTime resultTime roster l
      = 0 := by
  unfold completeFloor
  simp

/-- Completeness only tightens: never above
    Phase 247. -/
theorem completeFloor_le_lodged
    (declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    completeFloor declared lodgeTime resultTime
        roster l
      ≤ lodgedFloor lodgeTime resultTime roster l := by
  unfold completeFloor
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- And therefore never above the order-free
    floor. -/
theorem completeFloor_le_orderFree
    (declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    completeFloor declared lodgeTime resultTime
        roster l
      ≤ orderFreeFloor l :=
  Nat.le_trans (completeFloor_le_lodged _ _ _ _ _)
    (lodgedFloor_le_orderFree _ _ _ _)

/-- Early, complete, covered, non-empty,
    duplicate-free: quotes exactly the order-free
    floor (liveness — the gate does not reject
    everything). -/
theorem completeFloor_of_covered
    {declared roster l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (ht : lodgeTime < resultTime)
    (hune : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    completeFloor declared lodgeTime resultTime
        roster l
      = orderFreeFloor l := by
  rw [completeFloor_of_complete hune hsub,
      lodgedFloor_of_covered ht hne hnd hcov]

/-- A roster record missing from the report still
    collapses the quote. -/
theorem completeFloor_eq_zero_of_missing_report
    {declared roster l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    completeFloor declared lodgeTime resultTime
        roster l = 0 := by
  unfold completeFloor
  split
  · exact lodgedFloor_eq_zero_of_missing hp hmiss
  · rfl

/-- Once complete and covered early, appending to
    the report never raises the quote. -/
theorem completeFloor_append_le_of_covered
    {declared roster l extra : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (ht : lodgeTime < resultTime)
    (hune : declared ≠ [])
    (hsub : ∀ p ∈ declared, p ∈ roster)
    (hne : roster ≠ []) (hnd : roster.Nodup)
    (hcov : ∀ p ∈ roster, p ∈ l) :
    completeFloor declared lodgeTime resultTime
        roster (l ++ extra)
      ≤ completeFloor declared lodgeTime resultTime
          roster l := by
  rw [completeFloor_of_complete hune hsub,
      completeFloor_of_complete hune hsub]
  exact lodgedFloor_append_le_of_covered
    ht hne hnd hcov

/-- Reordering the report cannot move the quote. -/
theorem completeFloor_perm_l
    {declared roster l m : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (h : List.Perm l m) :
    completeFloor declared lodgeTime resultTime
        roster l
      = completeFloor declared lodgeTime resultTime
          roster m := by
  unfold completeFloor
  split
  · exact lodgedFloor_perm_l h
  · rfl

/-- Reordering the roster cannot move it either. -/
theorem completeFloor_perm_roster
    {declared roster roster' l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (h : List.Perm roster roster') :
    completeFloor declared lodgeTime resultTime
        roster l
      = completeFloor declared lodgeTime resultTime
          roster' l := by
  unfold completeFloor
  have hcond :
      (!declared.isEmpty
        && declared.all
            (fun p => roster.contains p))
      = (!declared.isEmpty
          && declared.all
              (fun p => roster'.contains p)) := by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.contains_iff_mem]
    constructor
    · intro hall p hp
      exact h.mem_iff.mp (hall p hp)
    · intro hall p hp
      exact h.mem_iff.mpr (hall p hp)
  rw [hcond]
  split
  · exact lodgedFloor_perm_roster h
  · rfl

/-- Reordering the declared universe cannot move
    it either. -/
theorem completeFloor_perm_universe
    {declared declared' roster l : List TaggedTrial}
    {lodgeTime resultTime : Nat}
    (h : List.Perm declared declared') :
    completeFloor declared lodgeTime resultTime
        roster l
      = completeFloor declared' lodgeTime resultTime
          roster l := by
  unfold completeFloor
  have hcond :
      (!declared.isEmpty
        && declared.all
            (fun p => roster.contains p))
      = (!declared'.isEmpty
          && declared'.all
              (fun p => roster.contains p)) := by
    have hempty : declared.isEmpty
        = declared'.isEmpty := by
      cases declared with
      | nil =>
        cases declared' with
        | nil => rfl
        | cons a t =>
          exact absurd h.length_eq (by simp)
      | cons a t =>
        cases declared' with
        | nil =>
          exact absurd h.length_eq (by simp)
        | cons b s => rfl
    rw [hempty]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.contains_iff_mem]
    constructor
    · intro hall p hp
      exact hall p (h.mem_iff.mpr hp)
    · intro hall p hp
      exact hall p (h.mem_iff.mp hp)
  rw [hcond]

/-- Honest limits, concretely: full declared and
    roster early quotes 2; strong-only roster
    early against the full universe quotes 0
    (Phase 247 quoted 7); but a declared universe
    listing only the strong record still quotes 7,
    and an empty declared quotes 0, so declared
    authenticity/completeness remains outside
    this gate. -/
theorem complete_roster_floor_concrete :
    completeFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
        1 2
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
    ∧ completeFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
        1 2
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0
    ∧ completeFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        1 2
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7
    ∧ completeFloor [] 1 2
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms completeFloor_of_complete
#print axioms completeFloor_eq_zero_of_missing_universe
#print axioms completeFloor_empty_universe
#print axioms completeFloor_le_lodged
#print axioms completeFloor_le_orderFree
#print axioms completeFloor_of_covered
#print axioms completeFloor_eq_zero_of_missing_report
#print axioms completeFloor_append_le_of_covered
#print axioms completeFloor_perm_l
#print axioms completeFloor_perm_roster
#print axioms completeFloor_perm_universe
#print axioms complete_roster_floor_concrete
