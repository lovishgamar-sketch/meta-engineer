import IdentityTaggedFloorGate

/-! Phase 241: Tagged claim gate — forged identity
tags can inflate the tagged floor, but that
inflation cannot enter a covered claim.

Phase 240 honestly left tag assignment in the TCB:
two distinct tags carrying the identical winning
record earn tagged floor 8 where one trial earns 7.
Phase 241 closes the quotable side of that gap.
When tags are distinct, the tagged floor is exactly
the earned floor of the underlying records
(`taggedEarnedFloor_eq_earned_of_nodup_ids`), so a
covered claim over those records is attained at
exactly the tagged floor, its successor fails, and
quotable floors are exactly those at most the
tagged floor
(`coveredHeadlineClaim_floor_iff_le_tagged`).
Under a positive claim the tagged, earned, and
record-deduplicated floors all coincide
(`taggedEarnedFloor_eq_dedup_of_pos_claim`): inside
a quotable claim there is no identity premium.

Honest limit, proved concretely: the forged pair —
two distinct tags, one identical winning record —
still computes tagged floor 8, yet carries no
covered claim at any floor or staging
(`forged_tags_claim_fails`), because its accepted
tasks would be reused. The inflation lives outside
the quotable claim, exactly as duplicate padding
did in Phase 239. A tagged floor quoted without a
covered claim over the same records proves nothing.
Tag assignment, coverage truth, sealed tasks,
honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- With distinct tags nothing is dropped, so the
    tagged floor is the earned floor of the
    underlying records: no identity premium. -/
theorem taggedEarnedFloor_eq_earned_of_nodup_ids
    {l : List TaggedTrial}
    (hnd : (l.map Prod.fst).Nodup) :
    taggedEarnedFloor l
      = earnedFloor (l.map Prod.snd) := by
  unfold taggedEarnedFloor dedupById
  rw [dedupByIdGo_eq_self_of_nodup
    (fun p _ => by simp) hnd]

/-- A covered claim over the records of a
    distinct-tagged run is attained at exactly the
    tagged floor. -/
theorem coveredHeadlineClaim_tagged_of_nodup_ids
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {l : List TaggedTrial}
    (hnd : (l.map Prod.fst).Nodup)
    (h : coveredHeadlineClaim k tuning heldout
      parts (l.map Prod.snd)) :
    coveredHeadlineClaim (taggedEarnedFloor l)
      tuning heldout parts (l.map Prod.snd) := by
  rw [taggedEarnedFloor_eq_earned_of_nodup_ids hnd]
  exact coveredHeadlineClaim_earned_of_any h

/-- The successor of the tagged floor is never
    quotable for a distinct-tagged run. -/
theorem coveredHeadlineClaim_tagged_succ_fails
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {l : List TaggedTrial}
    (hnd : (l.map Prod.fst).Nodup) :
    ¬ coveredHeadlineClaim (taggedEarnedFloor l + 1)
        tuning heldout parts (l.map Prod.snd) := by
  rw [taggedEarnedFloor_eq_earned_of_nodup_ids hnd]
  exact coveredHeadlineClaim_earned_succ_fails

/-- Quotable floors for a distinct-tagged run are
    exactly those at most its tagged floor, once
    any floor is quotable: the tagged quote is
    canonical and sharp, with no identity gap. -/
theorem coveredHeadlineClaim_floor_iff_le_tagged
    {k k₀ : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {l : List TaggedTrial}
    (hnd : (l.map Prod.fst).Nodup)
    (h : coveredHeadlineClaim k₀ tuning heldout
      parts (l.map Prod.snd)) :
    coveredHeadlineClaim k tuning heldout
        parts (l.map Prod.snd)
      ↔ k ≤ taggedEarnedFloor l := by
  rw [taggedEarnedFloor_eq_earned_of_nodup_ids hnd]
  exact coveredHeadlineClaim_floor_iff_le_earned h

/-- Under a positive covered claim, the tagged
    floor equals the record-deduplicated floor:
    inside a quotable claim, identity tags buy
    nothing over plain record deduplication. -/
theorem taggedEarnedFloor_eq_dedup_of_pos_claim
    {k : Nat} (hk : 0 < k)
    {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {l : List TaggedTrial}
    (hnd : (l.map Prod.fst).Nodup)
    (h : coveredHeadlineClaim k tuning heldout
      parts (l.map Prod.snd)) :
    taggedEarnedFloor l
      = dedupEarnedFloor (l.map Prod.snd) := by
  rw [taggedEarnedFloor_eq_earned_of_nodup_ids hnd,
    ← dedupEarnedFloor_eq_earned_of_pos_claim hk h]

/-- Honest limit, concretely: forging a second
    distinct tag for the identical winning record
    raises the tagged floor to 8, yet the pair
    carries no covered claim at any floor or
    staging — the inflation is unquotable. -/
theorem forged_tags_claim_fails :
    taggedEarnedFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 8
    ∧ ∀ (k : Nat) (tuning heldout : List Nat)
        (parts : List (Nat × Nat × List Trial)),
        ¬ coveredHeadlineClaim k tuning heldout
          parts
          (List.map Prod.snd [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
                ⟨7, 8, 0, 8, 100, 10, 18⟩,
                [1, 2, 3, 4, 5, 6, 7, 8]⟩),
            (2, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
                ⟨7, 8, 0, 8, 100, 10, 18⟩,
                [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
) := by
  refine ⟨tagged_floor_concrete.1, ?_⟩
  intro k tuning heldout parts
  exact duplicate_winning_trial_claim_fails
    k tuning heldout parts

/-- The honest singleton: tagged floor 7, claim
    attained there, successor 8 fails. -/
theorem tagged_claim_concrete :
    taggedEarnedFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7
    ∧ coveredHeadlineClaim 7 []
        [1, 2, 3, 4, 5, 6, 7, 8]
        [(1, 1,
          [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩])]
        (List.map Prod.snd [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
)
    ∧ ¬ coveredHeadlineClaim 8 []
        [1, 2, 3, 4, 5, 6, 7, 8]
        [(1, 1,
          [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩])]
        (List.map Prod.snd [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
) :=
  ⟨by decide, dedup_claim_concrete.2.1,
    dedup_claim_concrete.2.2⟩

#print axioms taggedEarnedFloor_eq_earned_of_nodup_ids
#print axioms coveredHeadlineClaim_tagged_of_nodup_ids
#print axioms coveredHeadlineClaim_tagged_succ_fails
#print axioms coveredHeadlineClaim_floor_iff_le_tagged
#print axioms taggedEarnedFloor_eq_dedup_of_pos_claim
#print axioms forged_tags_claim_fails
#print axioms tagged_claim_concrete
