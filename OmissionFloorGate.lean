import OrderFreeFloorGate

/-! Phase 243: Omission floor gate — Phase 242's
order-free quote cannot be moved by reordering,
duplication, or tag forgery, but it can be moved
by omission: dropping the weakest record raises
it. Phase 243 makes that the only lever, and
quantifies it exactly. Appending two non-empty
reports quotes the minimum of their quotes
(`orderFreeFloor_append_eq_min`); hence a
superset report never quotes above a non-empty
subset (`orderFreeFloor_le_of_subset`), appending
records that are all at least as strong as the
current quote changes nothing
(`orderFreeFloor_append_ge_eq`), duplicating a
presented record changes nothing
(`orderFreeFloor_duplicate_eq`), and appending a
weaker report sets the quote to exactly that
report's quote (`orderFreeFloor_append_weaker_eq`).
So any rise in the quoted floor between two
reports over the same underlying run must come
from records present in one and absent in the
other — completeness of the report is exactly
the remaining lever, and it stays in the TCB.

Honest limit, proved concretely: omitting the
weak record of Phase 242 raises the quote from 2
to 7 (`omission_floor_concrete`), and no theorem
here detects the omission — a report containing
only the strong record is internally consistent.
Completeness, tag assignment, coverage truth,
sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no such trial has run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- A singleton report quotes its only record's
    score. -/
theorem orderFreeFloor_singleton
    (p : TaggedTrial) :
    orderFreeFloor [p] = trialScore p.2 := by
  unfold orderFreeFloor
  simp

/-- Appending two non-empty reports quotes the
    minimum of their quotes: neither side's
    weakest record can be hidden by the other. -/
theorem orderFreeFloor_append_eq_min
    {l extra : List TaggedTrial}
    (hl : l ≠ []) (he : extra ≠ []) :
    orderFreeFloor (l ++ extra)
      = min (orderFreeFloor l)
          (orderFreeFloor extra) := by
  apply Nat.le_antisymm
  · apply Nat.le_min.mpr
    constructor
    · exact orderFreeFloor_append_le hl
    · have hperm : List.Perm (l ++ extra)
          (extra ++ l) := List.perm_append_comm
      rw [orderFreeFloor_perm hperm]
      exact orderFreeFloor_append_le he
  · apply le_orderFreeFloor
    · cases l with
      | nil => exact absurd rfl hl
      | cons p rest => simp
    · intro p hp
      cases List.mem_append.mp hp with
      | inl h =>
        exact Nat.le_trans (Nat.min_le_left _ _)
          (orderFreeFloor_le_score h)
      | inr h =>
        exact Nat.le_trans (Nat.min_le_right _ _)
          (orderFreeFloor_le_score h)

/-- Subset monotonicity: a report that contains
    every record of a non-empty report never
    quotes above it. Raising the quote requires
    omitting a record. -/
theorem orderFreeFloor_le_of_subset
    {l m : List TaggedTrial} (hl : l ≠ [])
    (hsub : ∀ p ∈ l, p ∈ m) :
    orderFreeFloor m ≤ orderFreeFloor l := by
  obtain ⟨p, hp, hpp⟩ := orderFreeFloor_attained hl
  rw [hpp]
  exact orderFreeFloor_le_score (hsub p hp)

/-- Appending only records at least as strong as
    the current quote leaves the quote unchanged:
    padding with strong records buys nothing. -/
theorem orderFreeFloor_append_ge_eq
    {l extra : List TaggedTrial} (hl : l ≠ [])
    (hge : ∀ p ∈ extra,
      orderFreeFloor l ≤ trialScore p.2) :
    orderFreeFloor (l ++ extra)
      = orderFreeFloor l := by
  apply Nat.le_antisymm
  · exact orderFreeFloor_append_le hl
  · apply le_orderFreeFloor
    · cases l with
      | nil => exact absurd rfl hl
      | cons p rest => simp
    · intro p hp
      cases List.mem_append.mp hp with
      | inl h => exact orderFreeFloor_le_score h
      | inr h => exact hge p h

/-- Duplicating an already-presented record
    leaves the quote unchanged. -/
theorem orderFreeFloor_duplicate_eq
    {l : List TaggedTrial} {p : TaggedTrial}
    (hm : p ∈ l) :
    orderFreeFloor (p :: l) = orderFreeFloor l := by
  have hl : l ≠ [] := by
    cases l with
    | nil => cases hm
    | cons q rest => simp
  have h : p :: l = [p] ++ l := rfl
  rw [h, orderFreeFloor_append_eq_min (by simp) hl,
    orderFreeFloor_singleton]
  exact Nat.min_eq_right (orderFreeFloor_le_score hm)

/-- Appending a weaker-or-equal non-empty report
    sets the quote to exactly that report's
    quote: the weaker side always wins. -/
theorem orderFreeFloor_append_weaker_eq
    {l extra : List TaggedTrial}
    (hl : l ≠ []) (he : extra ≠ [])
    (hle : orderFreeFloor extra
      ≤ orderFreeFloor l) :
    orderFreeFloor (l ++ extra)
      = orderFreeFloor extra := by
  rw [orderFreeFloor_append_eq_min hl he]
  exact Nat.min_eq_right hle

/-- Prepending one record to a non-empty report
    quotes the minimum of its score and the
    report's quote. -/
theorem orderFreeFloor_cons
    {p : TaggedTrial} {l : List TaggedTrial}
    (hl : l ≠ []) :
    orderFreeFloor (p :: l)
      = min (trialScore p.2) (orderFreeFloor l) := by
  have h : p :: l = [p] ++ l := rfl
  rw [h, orderFreeFloor_append_eq_min (by simp) hl,
    orderFreeFloor_singleton]

/-- Exact characterisation for a non-empty
    report: a bound is under the quote iff it is
    under every presented record's score. -/
theorem le_orderFreeFloor_iff
    {l : List TaggedTrial} {k : Nat}
    (hl : l ≠ []) :
    k ≤ orderFreeFloor l
      ↔ ∀ p ∈ l, k ≤ trialScore p.2 := by
  constructor
  · intro hk p hp
    exact Nat.le_trans hk
      (orderFreeFloor_le_score hp)
  · intro hm
    exact le_orderFreeFloor hl hm

/-- Honest limit, concretely: omitting the weak
    record raises the quote 2 → 7, and the
    strong-only report is internally consistent —
    omission is undetectable from inside the
    report. Duplicating the strong record in the
    full report changes nothing. -/
theorem omission_floor_concrete :
    orderFreeFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (1, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
      = 2
    ∧ orderFreeFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7
    ∧ orderFreeFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (1, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
      = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

#print axioms orderFreeFloor_singleton
#print axioms orderFreeFloor_append_eq_min
#print axioms orderFreeFloor_le_of_subset
#print axioms orderFreeFloor_append_ge_eq
#print axioms orderFreeFloor_duplicate_eq
#print axioms orderFreeFloor_append_weaker_eq
#print axioms orderFreeFloor_cons
#print axioms le_orderFreeFloor_iff
#print axioms omission_floor_concrete
