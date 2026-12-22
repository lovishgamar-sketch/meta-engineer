import DedupFloorGate

/-! Phase 239: Dedup claim gate — inside a
positive covered claim, duplicate padding cannot
exist at all, so the deduplicated floor is exact,
not merely conservative.

Phase 238 made `dedupEarnedFloor` immune to
duplicate padding, but honestly left it a
conservative quote: it did not transfer a covered
claim, and genuinely identical records collapse.
Phase 239 closes that gap from the other side.
A covered claim at a positive floor forces every
trial's accepted-task list to be non-empty (its
length is the system accepted count, which clears
the positive floor) and forces all accepted tasks
across the complete run to be distinct. A repeated
trial would repeat its tasks, so the complete run
itself has no repeated trial
(`coveredHeadlineClaim_pos_nodup_complete`).
Hence, whenever a positive covered claim exists,
the deduplicated floor equals the raw earned
floor (`dedupEarnedFloor_eq_earned_of_pos_claim`),
the claim holds at exactly the deduplicated floor
(`coveredHeadlineClaim_dedup_of_pos_any`), its
successor fails
(`coveredHeadlineClaim_dedup_succ_fails_of_pos_any`),
and quotable floors are exactly those at most the
deduplicated floor
(`coveredHeadlineClaim_floor_iff_le_dedup_of_pos`).
Without positivity, transfer still holds in the
safe direction: any covered claim weakens to the
deduplicated floor
(`coveredHeadlineClaim_dedup_of_any`), since that
floor never exceeds the raw earned floor.

Honest limit, proved concretely: the Phase 237
winning trial duplicated carries no covered claim
at any floor or staging
(`duplicate_winning_trial_claim_fails`), because
its accepted tasks would be reused — the raw
floor gain from padding lives outside the quotable
claim, not inside it. The singleton carries the
claim at its deduplicated floor 7 and fails at 8
(`dedup_claim_concrete`). This is still reporting
arithmetic over a score record; it does not make
the record true. That a declared coverage really
is every trial run, each trial judged on the same
sealed tasks, spend one honest unit, counts
faithful, a real frontier baseline, sealing, and
the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- A list whose flattened task lists are distinct
    and each non-empty has no repeated element:
    a repeat would repeat its tasks. -/
theorem nodup_of_flatMap_nodup_of_nonempty
    {l : List Trial}
    (hnd : (l.flatMap Trial.acceptedTasks).Nodup)
    (hne : ∀ tr ∈ l, tr.acceptedTasks ≠ []) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons tr rest ih =>
    simp only [List.flatMap_cons, List.nodup_append]
      at hnd
    refine List.nodup_cons.mpr ⟨?_,
      ih hnd.2.1 (fun t ht =>
        hne t (List.mem_cons_of_mem tr ht))⟩
    intro hmem
    obtain ⟨t, ht⟩ :=
      List.exists_mem_of_ne_nil _
        (hne tr (by simp))
    exact hnd.2.2 t ht t
      (List.mem_flatMap.mpr ⟨tr, hmem, ht⟩) rfl

/-- A positive covered claim leaves no room for a
    repeated trial in the complete run: every
    trial accepted at least one task, and no
    accepted task is reused anywhere. Duplicate
    padding cannot enter a quotable claim. -/
theorem coveredHeadlineClaim_pos_nodup_complete
    {k : Nat} (hk : 0 < k)
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k tuning heldout
      parts complete) :
    complete.Nodup := by
  apply nodup_of_flatMap_nodup_of_nonempty
    h.2.1.2.2.2
  intro tr hm hnil
  obtain ⟨hheld, -⟩ := h.2.1.2.2.1 tr hm
  have hlen := hheld.2.2.2.2
  rw [hnil] at hlen
  simp only [List.length_nil] at hlen
  have hfloor := hheld.1.1
  omega

/-- Under a positive covered claim the
    deduplicated floor is the raw earned floor:
    there was no padding inside the claim to
    remove, so nothing is lost by deduplicating. -/
theorem dedupEarnedFloor_eq_earned_of_pos_claim
    {k : Nat} (hk : 0 < k)
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k tuning heldout
      parts complete) :
    dedupEarnedFloor complete
      = earnedFloor complete :=
  dedupEarnedFloor_of_nodup
    (coveredHeadlineClaim_pos_nodup_complete hk h)

/-- Safe transfer without positivity: any covered
    claim weakens to exactly the deduplicated
    floor, which never exceeds the raw earned
    floor the claim attains. -/
theorem coveredHeadlineClaim_dedup_of_any
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k tuning heldout
      parts complete) :
    coveredHeadlineClaim (dedupEarnedFloor complete)
      tuning heldout parts complete :=
  coveredHeadlineClaim_floor_mono
    (dedupEarnedFloor_le_raw complete)
    (coveredHeadlineClaim_earned_of_any h)

/-- Sharpness under positivity: the successor of
    the deduplicated floor is not quotable,
    because there it is the successor of the raw
    earned floor. -/
theorem coveredHeadlineClaim_dedup_succ_fails_of_pos_any
    {k : Nat} (hk : 0 < k)
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k tuning heldout
      parts complete) :
    ¬ coveredHeadlineClaim
        (dedupEarnedFloor complete + 1)
        tuning heldout parts complete := by
  rw [dedupEarnedFloor_eq_earned_of_pos_claim hk h]
  exact coveredHeadlineClaim_earned_succ_fails

/-- Quotable floors are exactly those at most the
    deduplicated floor, once a positive covered
    claim exists: the padding-immune quote is the
    canonical strongest quote, with no gap. -/
theorem coveredHeadlineClaim_floor_iff_le_dedup_of_pos
    {k k₀ : Nat} (hk₀ : 0 < k₀)
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {complete : List Trial}
    (h : coveredHeadlineClaim k₀ tuning heldout
      parts complete) :
    coveredHeadlineClaim k tuning heldout
        parts complete
      ↔ k ≤ dedupEarnedFloor complete := by
  rw [dedupEarnedFloor_eq_earned_of_pos_claim hk₀ h]
  exact coveredHeadlineClaim_floor_iff_le_earned h

/-- Honest limit, concretely: duplicating the
    Phase 237 winning trial carries no covered
    claim at any floor or staging, because its
    accepted tasks would be reused. The raw
    padding gain lives outside the quotable
    claim. -/
theorem duplicate_winning_trial_claim_fails
    (k : Nat) (tuning heldout : List Nat)
    (parts : List (Nat × Nat × List Trial)) :
    ¬ coveredHeadlineClaim k tuning heldout parts
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩,
       ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
          ⟨7, 8, 0, 8, 100, 10, 18⟩,
          [1, 2, 3, 4, 5, 6, 7, 8]⟩] := by
  intro h
  have hnd := h.2.1.2.2.2
  exact absurd hnd (by decide)

/-- The singleton winning trial carries the claim
    at exactly its deduplicated floor 7, and the
    successor 8 fails: inside a positive claim
    the deduplicated quote is attained and sharp. -/
theorem dedup_claim_concrete :
    dedupEarnedFloor
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩] = 7
    ∧ coveredHeadlineClaim 7 []
        [1, 2, 3, 4, 5, 6, 7, 8]
        [(1, 1,
          [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩])]
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]
    ∧ ¬ coveredHeadlineClaim 8 []
        [1, 2, 3, 4, 5, 6, 7, 8]
        [(1, 1,
          [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩])]
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩] :=
  ⟨dedup_floor_concrete.1,
    earned_floor_concrete.2.1,
    earned_floor_concrete.2.2⟩

#print axioms nodup_of_flatMap_nodup_of_nonempty
#print axioms coveredHeadlineClaim_pos_nodup_complete
#print axioms dedupEarnedFloor_eq_earned_of_pos_claim
#print axioms coveredHeadlineClaim_dedup_of_any
#print axioms coveredHeadlineClaim_dedup_succ_fails_of_pos_any
#print axioms coveredHeadlineClaim_floor_iff_le_dedup_of_pos
#print axioms duplicate_winning_trial_claim_fails
#print axioms dedup_claim_concrete
