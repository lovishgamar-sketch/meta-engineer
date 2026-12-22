import TaggedClaimGate

/-! Phase 242: Order-free floor gate — the tagged
quote of Phases 240-241 is first-occurrence-wins,
so it is order-sensitive: the same tagged records
in a different order can quote a different floor
when a tag is reused for a weaker record
(`tagged_floor_order_sensitive`, proved
concretely below: 7 one way, 2 the other). Whoever
orders the report could put the strong record
first. Phase 242 adds a quote no ordering can
move. `orderFreeFloor` is the minimum, over every
record presented, of that record's own score
`min system.accepted baseline.accepted` — tags,
duplication, and order are all ignored, so a
reused tag's weaker record still counts and a
forged extra tag carrying a copy buys nothing.

Laws: the quote is permutation-invariant
(`orderFreeFloor_perm`), appending records never
raises it (`orderFreeFloor_append_le`), it never
exceeds any presented record's score
(`orderFreeFloor_le_score`), and it is the
greatest such bound for a non-empty run
(`le_orderFreeFloor`). It sits under every
earlier quote: the earned floor of any non-empty
selection of the presented records
(`orderFreeFloor_le_earnedFloor_of_subset`), hence
under the tagged floor
(`orderFreeFloor_le_tagged`) and the
record-deduplicated floor
(`orderFreeFloor_le_dedup`) with no distinct-tag
assumption. And it is quotable: whenever a
covered claim holds at any floor over the
presented records, it holds at exactly the
order-free floor
(`coveredHeadlineClaim_orderFree_of_any`).

Honest limit, proved concretely: the forged pair
of Phase 241 quotes order-free floor 7, not the
tagged 8, and reordering a tag-reused pair moves
the tagged quote 7 → 2 while the order-free quote
stays 2 (`order_free_floor_concrete`). The price
is conservatism: two genuinely distinct winning
trials also quote 7 here where the tagged floor
quotes 8, because aggregates are ignored. This
canonicalises a conservative quote; it does not
make any record true. Tag assignment, coverage
truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and
the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier
LLM, no such trial has run against one, and no
lower-cost, margin, or superiority claim is
made. -/

/-- One record's own score: the weaker of its two
    accepted counts. -/
def trialScore (tr : Trial) : Nat :=
  min tr.system.accepted tr.baseline.accepted

/-- The order-free floor: the minimum score over
    every record presented, tags and order
    ignored. The fold seed is the sum of scores,
    which no single score exceeds, so a non-empty
    run quotes its weakest record and the empty
    run quotes 0. -/
def orderFreeFloor (l : List TaggedTrial) : Nat :=
  (l.map fun p => trialScore p.2).foldr min
    ((l.map fun p => trialScore p.2).foldr
      (· + ·) 0)

/-- A fold of minima never exceeds any member. -/
theorem foldr_min_le_of_mem {l : List Nat}
    {x b : Nat} (hm : x ∈ l) :
    l.foldr min b ≤ x := by
  induction l with
  | nil => cases hm
  | cons a rest ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact Nat.min_le_left _ _
    | inr h =>
      exact Nat.le_trans (Nat.min_le_right _ _)
        (ih h)

/-- Anything under the seed and every member is
    under the fold of minima. -/
theorem le_foldr_min {l : List Nat} {k b : Nat}
    (hb : k ≤ b) (hm : ∀ x ∈ l, k ≤ x) :
    k ≤ l.foldr min b := by
  induction l with
  | nil => exact hb
  | cons a rest ih =>
    simp only [List.foldr_cons]
    exact Nat.le_min.mpr
      ⟨hm a (by simp),
        ih (fun x hx =>
          hm x (List.mem_cons_of_mem a hx))⟩

/-- No member exceeds the sum of the list. -/
theorem mem_le_foldr_add {l : List Nat} {x : Nat}
    (hm : x ∈ l) :
    x ≤ l.foldr (· + ·) 0 := by
  induction l with
  | nil => cases hm
  | cons a rest ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp hm with
    | inl h => subst h; omega
    | inr h => have := ih h; omega

/-- Folding minima ignores order. -/
theorem foldr_min_perm {l₁ l₂ : List Nat}
    (h : List.Perm l₁ l₂) (b : Nat) :
    l₁.foldr min b = l₂.foldr min b := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldr_cons, ih]
  | swap a b l =>
    simp only [List.foldr_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Folding sums ignores order. -/
theorem foldr_add_perm {l₁ l₂ : List Nat}
    (h : List.Perm l₁ l₂) (b : Nat) :
    l₁.foldr (· + ·) b = l₂.foldr (· + ·) b := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldr_cons, ih]
  | swap a b l =>
    simp only [List.foldr_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The order-free floor never exceeds any
    presented record's own score: the weakest
    record caps the quote, whichever tag or
    position it carries. -/
theorem orderFreeFloor_le_score
    {l : List TaggedTrial} {p : TaggedTrial}
    (hm : p ∈ l) :
    orderFreeFloor l ≤ trialScore p.2 :=
  foldr_min_le_of_mem
    (List.mem_map.mpr ⟨p, hm, rfl⟩)

/-- For a non-empty run the order-free floor is
    the greatest bound under every presented
    score: nothing is lost beyond the weakest
    record itself. -/
theorem le_orderFreeFloor
    {l : List TaggedTrial} {k : Nat}
    (hne : l ≠ [])
    (hm : ∀ p ∈ l, k ≤ trialScore p.2) :
    k ≤ orderFreeFloor l := by
  apply le_foldr_min
  · cases l with
    | nil => exact absurd rfl hne
    | cons p rest =>
      exact Nat.le_trans (hm p (by simp))
        (mem_le_foldr_add
          (List.mem_map.mpr
            ⟨p, by simp, rfl⟩))
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hm p hp

/-- Reordering the report cannot move the
    order-free quote. -/
theorem orderFreeFloor_perm
    {l₁ l₂ : List TaggedTrial} (h : List.Perm l₁ l₂) :
    orderFreeFloor l₁ = orderFreeFloor l₂ := by
  unfold orderFreeFloor
  have hm := h.map (fun p => trialScore p.2)
  rw [foldr_min_perm hm, foldr_add_perm hm]

/-- A fold of minima is its seed or a member. -/
theorem foldr_min_eq_seed_or_mem
    (l : List Nat) (b : Nat) :
    l.foldr min b = b
      ∨ ∃ x ∈ l, l.foldr min b = x := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rcases ih with h | ⟨x, hx, h⟩
    · rw [h]
      by_cases hab : a ≤ b
      · exact Or.inr ⟨a, by simp,
          Nat.min_eq_left hab⟩
      · exact Or.inl (Nat.min_eq_right
          (Nat.le_of_not_le hab))
    · rw [h]
      by_cases hax : a ≤ x
      · exact Or.inr ⟨a, by simp,
          Nat.min_eq_left hax⟩
      · exact Or.inr ⟨x,
          List.mem_cons_of_mem a hx,
          Nat.min_eq_right (Nat.le_of_not_le hax)⟩

/-- The order-free floor is attained by some
    presented record in a non-empty run: the fold
    is a member score, or the sum seed, which a
    member score then equals. -/
theorem orderFreeFloor_attained
    {l : List TaggedTrial} (hne : l ≠ []) :
    ∃ p ∈ l, orderFreeFloor l = trialScore p.2 := by
  obtain ⟨p₀, hp₀⟩ : ∃ p, p ∈ l := by
    cases l with
    | nil => exact absurd rfl hne
    | cons p rest => exact ⟨p, by simp⟩
  rcases foldr_min_eq_seed_or_mem
      (l.map fun p => trialScore p.2)
      ((l.map fun p => trialScore p.2).foldr
        (· + ·) 0) with h | ⟨x, hx, h⟩
  · refine ⟨p₀, hp₀, ?_⟩
    apply Nat.le_antisymm
    · exact orderFreeFloor_le_score hp₀
    · have hle : trialScore p₀.2
          ≤ (l.map fun p => trialScore p.2).foldr
              (· + ·) 0 :=
        mem_le_foldr_add
          (List.mem_map.mpr ⟨p₀, hp₀, rfl⟩)
      unfold orderFreeFloor
      omega
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ⟨p, hp, h⟩

/-- Appending more records never raises the
    order-free quote: extra evidence can only
    lower it or leave it. -/
theorem orderFreeFloor_append_le
    {l extra : List TaggedTrial} (hne : l ≠ []) :
    orderFreeFloor (l ++ extra)
      ≤ orderFreeFloor l := by
  obtain ⟨p, hp, hpp⟩ := orderFreeFloor_attained hne
  rw [hpp]
  exact orderFreeFloor_le_score
    (List.mem_append_left extra hp)

/-- No column sum of a trial list is below any
    member's column. -/
theorem mem_le_sum_map {m : List Trial}
    {tr : Trial} (f : Trial → Nat) (hm : tr ∈ m) :
    f tr ≤ (m.map f).sum := by
  induction m with
  | nil => cases hm
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    cases List.mem_cons.mp hm with
    | inl h => subst h; omega
    | inr h => have := ih h; omega

/-- Master bound: the order-free floor sits under
    the earned floor of any non-empty selection of
    the presented records, because it sits under
    every selected record's score, hence under
    each system count and both aggregate counts. -/
theorem orderFreeFloor_le_earnedFloor_of_subset
    {l : List TaggedTrial} {m : List Trial}
    (hm : m ≠ [])
    (hsub : ∀ tr ∈ m, ∃ p ∈ l, p.2 = tr) :
    orderFreeFloor l ≤ earnedFloor m := by
  obtain ⟨tr₀, htr₀⟩ : ∃ tr, tr ∈ m := by
    cases m with
    | nil => exact absurd rfl hm
    | cons tr rest => exact ⟨tr, by simp⟩
  obtain ⟨p₀, hp₀, hp₀eq⟩ := hsub tr₀ htr₀
  have hscore :
      orderFreeFloor l ≤ trialScore tr₀ := by
    have := orderFreeFloor_le_score hp₀
    rw [hp₀eq] at this
    exact this
  unfold earnedFloor
  apply le_trialFoldMin
  · apply Nat.le_min.mpr
    constructor
    · have h1 : (aggregateList
            (systemRuns m)).accepted
          = (m.map fun tr =>
              tr.system.accepted).sum := by
        rw [(aggregateList_columns _).1]
        simp only [systemRuns, List.map_map]
        congr 2
      rw [h1]
      exact Nat.le_trans
        (Nat.le_trans hscore
          (Nat.min_le_left _ _))
        (mem_le_sum_map (fun tr => tr.system.accepted) htr₀)
    · have h1 : (aggregateList
            (baselineRuns m)).accepted
          = (m.map fun tr =>
              tr.baseline.accepted).sum := by
        rw [(aggregateList_columns _).1]
        simp only [baselineRuns, List.map_map]
        congr 2
      rw [h1]
      exact Nat.le_trans
        (Nat.le_trans hscore
          (Nat.min_le_right _ _))
        (mem_le_sum_map
          (fun tr => tr.baseline.accepted) htr₀)
  · intro tr htr
    obtain ⟨p, hp, hpeq⟩ := hsub tr htr
    have hle := orderFreeFloor_le_score hp
    rw [hpeq] at hle
    exact Nat.le_trans hle (Nat.min_le_left _ _)

/-- Kept records were presented: deduplication by
    tag invents nothing. -/
theorem mem_dedupByIdGo {seen : List Nat}
    {l : List TaggedTrial} {p : TaggedTrial}
    (hm : p ∈ dedupByIdGo seen l) : p ∈ l := by
  induction l generalizing seen with
  | nil => simp [dedupByIdGo] at hm
  | cons a rest ih =>
    by_cases ha : a.1 ∈ seen
    · simp only [dedupByIdGo, ite_eq_left ha] at hm
      exact List.mem_cons_of_mem a (ih hm)
    · simp only [dedupByIdGo, ite_eq_right ha,
        List.mem_cons] at hm
      cases hm with
      | inl h => exact List.mem_cons.mpr (Or.inl h)
      | inr h =>
        exact List.mem_cons.mpr (Or.inr (ih h))

/-- A non-empty run keeps at least its first
    record. -/
theorem dedupById_ne_nil
    {l : List TaggedTrial} (hne : l ≠ []) :
    dedupById l ≠ [] := by
  cases l with
  | nil => exact absurd rfl hne
  | cons p rest => simp [dedupById, dedupByIdGo]

/-- The order-free floor never exceeds the tagged
    floor, with no distinct-tag assumption:
    first-occurrence-wins can only quote at or
    above the weakest presented record. -/
theorem orderFreeFloor_le_tagged
    (l : List TaggedTrial) :
    orderFreeFloor l ≤ taggedEarnedFloor l := by
  cases l with
  | nil => simp [orderFreeFloor, taggedEarnedFloor,
      dedupById, dedupByIdGo, earnedFloor,
      aggregateList, systemRuns, baselineRuns,
      zeroBenchScore]
  | cons p rest =>
    unfold taggedEarnedFloor
    apply orderFreeFloor_le_earnedFloor_of_subset
    · intro hnil
      have hne2 := dedupById_ne_nil
        (l := p :: rest) (by simp)
      exact hne2 (List.map_eq_nil_iff.mp hnil)
    · intro tr htr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
      exact ⟨q, mem_dedupByIdGo hq, rfl⟩

/-- The order-free floor never exceeds the
    record-deduplicated floor either: it is the
    most conservative of the three quotes. -/
theorem orderFreeFloor_le_dedup
    (l : List TaggedTrial) :
    orderFreeFloor l
      ≤ dedupEarnedFloor (l.map Prod.snd) := by
  cases l with
  | nil => simp [orderFreeFloor, dedupEarnedFloor,
      dedupTrials, earnedFloor, aggregateList,
      systemRuns, baselineRuns, zeroBenchScore]
  | cons p rest =>
    unfold dedupEarnedFloor
    apply orderFreeFloor_le_earnedFloor_of_subset
    · intro hnil
      have hmem : p.2 ∈ dedupTrials
          ((p :: rest).map Prod.snd) :=
        mem_dedupTrials.mpr
          (List.mem_map.mpr ⟨p, by simp, rfl⟩)
      rw [hnil] at hmem
      cases hmem
    · intro tr htr
      have hmem := mem_dedupTrials.mp htr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      exact ⟨q, hq, rfl⟩

/-- Quotability: if a covered claim holds at any
    floor over the presented records, it holds at
    exactly the order-free floor — weaken the
    earned-floor claim, which the order-free floor
    sits under. -/
theorem coveredHeadlineClaim_orderFree_of_any
    {k : Nat} {tuning heldout : List Nat}
    {parts : List (Nat × Nat × List Trial)}
    {l : List TaggedTrial}
    (h : coveredHeadlineClaim k tuning heldout
      parts (l.map Prod.snd)) :
    coveredHeadlineClaim (orderFreeFloor l)
      tuning heldout parts (l.map Prod.snd) := by
  apply coveredHeadlineClaim_floor_mono _ 
    (coveredHeadlineClaim_earned_of_any h)
  cases l with
  | nil =>
    simp [orderFreeFloor]
  | cons p rest =>
    apply orderFreeFloor_le_earnedFloor_of_subset
    · simp
    · intro tr htr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
      exact ⟨q, hq, rfl⟩

/-- Honest limit, concretely: the tagged quote is
    order-sensitive under tag reuse (7 strong-first,
    2 weak-first), the order-free quote is not (2
    both ways), and the forged pair of Phase 241
    quotes order-free 7 where the tagged floor
    quotes 8. -/
theorem order_free_floor_concrete :
    taggedEarnedFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (1, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
      = 7
    ∧ taggedEarnedFloor
        [(1, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩),
         (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 2
    ∧ orderFreeFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (1, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩)]
      = 2
    ∧ orderFreeFloor
        [(1, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
            ⟨2, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3]⟩),
         (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 2
    ∧ orderFreeFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms foldr_min_le_of_mem
#print axioms le_foldr_min
#print axioms mem_le_foldr_add
#print axioms foldr_min_perm
#print axioms foldr_add_perm
#print axioms orderFreeFloor_le_score
#print axioms le_orderFreeFloor
#print axioms orderFreeFloor_perm
#print axioms foldr_min_eq_seed_or_mem
#print axioms orderFreeFloor_attained
#print axioms orderFreeFloor_append_le
#print axioms mem_le_sum_map
#print axioms orderFreeFloor_le_earnedFloor_of_subset
#print axioms mem_dedupByIdGo
#print axioms dedupById_ne_nil
#print axioms orderFreeFloor_le_tagged
#print axioms orderFreeFloor_le_dedup
#print axioms coveredHeadlineClaim_orderFree_of_any
#print axioms order_free_floor_concrete
