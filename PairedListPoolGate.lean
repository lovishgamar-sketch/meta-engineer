import PairedPoolGate

/-! Phase 220: Paired list pool gate — pooling a
whole finite list of batches, not just two.

Phase 219 pooled exactly two batches. Benchmark
reporting does not stop at two: seeds, days and task
shards produce a list of batches, and the quotable
number is over the pool of every batch actually run.
Quoting the best batch, or pooling a chosen pair
while a third batch sits unquoted, was still
unguarded by a list-level statement.

Phase 220 lifts pooling to a finite list.
`poolTrials batches` is the flattening of the batch
list, and `pairwiseAcceptedDisjoint batches` is the
occurrence-aware cross-batch condition: the head
batch shares no accepted task with the pool of the
rest, and the rest is pairwise disjoint likewise —
so listing the same winning batch twice is caught,
even though the two occurrences are equal as values.
If every listed batch meets the same at-least
comparative fraction and the list is pairwise
disjoint, the whole pool meets that fraction
(`pairedFraction_pool_list`); strict fractions,
exact-boundary batches and paired results pool over
a list the same way. Two already-pooled groups of
batches regroup into one pool
(`pairedFraction_pool_append`), so shard boundaries
cannot change the claim. Hygiene also splits back
out of a pooled list claim
(`pairedFraction_pool_list_hygiene`): every listed
batch is duplicate-free and clean and the list is
pairwise disjoint, so no dirty or reusing batch can
hide inside a long pool.

Honest limits, proved concretely. The empty list of
batches pools to no claim at any fraction
(`pool_list_empty_fails`): zero batches run is not a
result. A winning batch listed with a clean stall
pools to at-least one-half while the stall alone
meets no positive fraction at denominator one
(`pool_list_hides_weak_batch_concrete`), so the
pooled number must never be quoted as if every
batch met it. And the same winning batch listed
twice meets no fraction at all
(`pool_list_reused_batch_concrete`): a list cannot
count one win twice. That the batch list is
complete — every batch actually run is listed, none
omitted — same sealed tasks per pairing, one honest
spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost, margin, or
superiority claim is made. -/

/-- Pool a finite list of batches into one trial
    list, in listed order. -/
def poolTrials (batches : List (List Trial)) :
    List Trial :=
  batches.flatten

/-- Occurrence-aware cross-batch disjointness: the
    head batch shares no accepted task with the
    pool of the remaining batches, and the remaining
    batches are pairwise disjoint. Two equal batches
    listed twice still have to pass this, so reuse
    cannot hide behind value equality. -/
def pairwiseAcceptedDisjoint :
    List (List Trial) → Prop
  | [] => True
  | a :: rest =>
      (∀ x ∈ a.flatMap Trial.acceptedTasks,
        x ∉ (poolTrials rest).flatMap
          Trial.acceptedTasks)
      ∧ pairwiseAcceptedDisjoint rest

/-- The empty batch list pools to the empty trial
    list. -/
theorem poolTrials_nil : poolTrials [] = [] :=
  rfl

/-- Pooling peels one batch at a time: the pool of
    a head batch and a list is the head appended to
    the pool of the list. -/
theorem poolTrials_cons (a : List Trial)
    (rest : List (List Trial)) :
    poolTrials (a :: rest)
      = a ++ poolTrials rest :=
  List.flatten_cons

/-- A single listed batch pools to itself. -/
theorem poolTrials_singleton (a : List Trial) :
    poolTrials [a] = a := by
  simp [poolTrials]

/-- Pooling two groups of batches is appending the
    two pools: shard boundaries are bookkeeping,
    not a different claim. -/
theorem poolTrials_append
    (xs ys : List (List Trial)) :
    poolTrials (xs ++ ys)
      = poolTrials xs ++ poolTrials ys :=
  List.flatten_append

/-- A trial is in the pool exactly when some listed
    batch contains it. Nothing enters the pool from
    outside the listed batches. -/
theorem mem_poolTrials {tr : Trial}
    {batches : List (List Trial)} :
    tr ∈ poolTrials batches
      ↔ ∃ a ∈ batches, tr ∈ a := by
  rw [poolTrials, List.mem_flatten]

/-- Pairwise disjointness of a cons list is exactly
    head-versus-rest disjointness plus pairwise
    disjointness of the rest. -/
theorem pairwiseAcceptedDisjoint_cons_iff
    (a : List Trial) (rest : List (List Trial)) :
    pairwiseAcceptedDisjoint (a :: rest)
      ↔ (∀ x ∈ a.flatMap Trial.acceptedTasks,
          x ∉ (poolTrials rest).flatMap
            Trial.acceptedTasks)
        ∧ pairwiseAcceptedDisjoint rest :=
  Iff.rfl

/-- Generic list pooling: any batch claim that
    pools over two batches under cross-batch
    disjointness pools over a whole finite list of
    batches under pairwise disjointness. The empty
    list is excluded here; claims that need a
    non-empty pool get it from their own clauses. -/
theorem list_pool_of_pair_pool
    {P : List Trial → Prop}
    (hpool : ∀ a b : List Trial, P a → P b →
      (∀ x ∈ a.flatMap Trial.acceptedTasks,
        x ∉ b.flatMap Trial.acceptedTasks) →
      P (a ++ b))
    {batches : List (List Trial)}
    (hne : batches ≠ [])
    (hall : ∀ a ∈ batches, P a)
    (hdisj : pairwiseAcceptedDisjoint batches) :
    P (poolTrials batches) := by
  induction batches with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
      by_cases hrest : rest = []
      · subst hrest
        simpa [poolTrials] using hall a (by simp)
      · have ha : P a := hall a (by simp)
        have htail : P (poolTrials rest) :=
          ih hrest
            (fun c hc =>
              hall c (List.mem_cons_of_mem a hc))
            hdisj.2
        rw [poolTrials_cons]
        exact hpool a (poolTrials rest) ha htail
          hdisj.1

/-- Every listed batch meeting the same at-least
    comparative fraction, pairwise disjoint, pools
    to that fraction over the whole list. Quoting
    the pool is quoting every listed batch. -/
theorem pairedFraction_pool_list {p q k : Nat}
    {tuning heldout : List Nat}
    {batches : List (List Trial)}
    (hne : batches ≠ [])
    (hall : ∀ a ∈ batches,
      pairedFractionVerdict p q k tuning heldout a)
    (hdisj : pairwiseAcceptedDisjoint batches) :
    pairedFractionVerdict p q k tuning heldout
      (poolTrials batches) :=
  list_pool_of_pair_pool
    (fun _a _b ha hb hc =>
      pairedFraction_pool ha hb hc)
    hne hall hdisj

/-- Strict comparative fractions pool over a list
    the same way. -/
theorem pairedStrictFraction_pool_list
    {p q k : Nat} {tuning heldout : List Nat}
    {batches : List (List Trial)}
    (hne : batches ≠ [])
    (hall : ∀ a ∈ batches,
      pairedStrictFractionVerdict p q k tuning
        heldout a)
    (hdisj : pairwiseAcceptedDisjoint batches) :
    pairedStrictFractionVerdict p q k tuning
      heldout (poolTrials batches) :=
  list_pool_of_pair_pool
    (fun _a _b ha hb hc =>
      pairedStrictFraction_pool ha hb hc)
    hne hall hdisj

/-- Exact-boundary batches pool over a list to the
    boundary: list pooling cannot move a result off
    the boundary into strict language. -/
theorem pairedFractionBoundary_pool_list
    {p q k : Nat} {tuning heldout : List Nat}
    {batches : List (List Trial)}
    (hne : batches ≠ [])
    (hall : ∀ a ∈ batches,
      pairedFractionBoundary p q k tuning heldout a)
    (hdisj : pairwiseAcceptedDisjoint batches) :
    pairedFractionBoundary p q k tuning heldout
      (poolTrials batches) :=
  list_pool_of_pair_pool
    (fun _a _b ha hb hc =>
      pairedFractionBoundary_pool ha hb hc)
    hne hall hdisj

/-- Paired results pool over a list to a paired
    result, again only with no accepted task reused
    across any two listed batches. -/
theorem paired_pool_list {k : Nat}
    {tuning heldout : List Nat}
    {batches : List (List Trial)}
    (hne : batches ≠ [])
    (hall : ∀ a ∈ batches,
      pairedVerdict k tuning heldout a)
    (hdisj : pairwiseAcceptedDisjoint batches) :
    pairedVerdict k tuning heldout
      (poolTrials batches) :=
  list_pool_of_pair_pool
    (fun _a _b ha hb hc => paired_pool ha hb hc)
    hne hall hdisj

/-- Two already-pooled groups of batches regroup
    into one pool at the same fraction, provided no
    accepted task is shared between the groups.
    How batches were sharded cannot change the
    pooled claim. -/
theorem pairedFraction_pool_append {p q k : Nat}
    {tuning heldout : List Nat}
    {xs ys : List (List Trial)}
    (hx : pairedFractionVerdict p q k tuning
      heldout (poolTrials xs))
    (hy : pairedFractionVerdict p q k tuning
      heldout (poolTrials ys))
    (hcross :
      ∀ x ∈ (poolTrials xs).flatMap
          Trial.acceptedTasks,
        x ∉ (poolTrials ys).flatMap
          Trial.acceptedTasks) :
    pairedFractionVerdict p q k tuning heldout
      (poolTrials (xs ++ ys)) := by
  rw [poolTrials_append]
  exact pairedFraction_pool hx hy hcross

/-- Hygiene splits back out of a pooled list:
    duplicate-free, clean pools force every listed
    batch duplicate-free and clean, and the batch
    list pairwise disjoint. A long pool cannot
    launder a dirty or reusing batch. -/
theorem pool_list_hygiene_parts
    {batches : List (List Trial)}
    (hnd : ((poolTrials batches).flatMap
      Trial.acceptedTasks).Nodup)
    (hclean : ∀ tr ∈ poolTrials batches,
      runClean tr.system) :
    (∀ a ∈ batches,
      (a.flatMap Trial.acceptedTasks).Nodup
      ∧ ∀ tr ∈ a, runClean tr.system)
    ∧ pairwiseAcceptedDisjoint batches := by
  induction batches with
  | nil =>
      exact ⟨fun a ha => by simp at ha, trivial⟩
  | cons a rest ih =>
      rw [poolTrials_cons, List.flatMap_append,
        List.nodup_append] at hnd
      have hclean_a : ∀ tr ∈ a, runClean tr.system :=
        fun tr hm => hclean tr (by
          rw [poolTrials_cons]
          exact List.mem_append_left _ hm)
      have hclean_rest :
          ∀ tr ∈ poolTrials rest,
            runClean tr.system :=
        fun tr hm => hclean tr (by
          rw [poolTrials_cons]
          exact List.mem_append_right _ hm)
      obtain ⟨hrest, hdisj_rest⟩ :=
        ih hnd.2.1 hclean_rest
      refine ⟨?_, ?_, hdisj_rest⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨hnd.1, hclean_a⟩
        · exact hrest c hc'
      · intro x hx hxr
        exact hnd.2.2 x hx x hxr rfl

/-- A pooled list claim carries its hygiene with
    it: every listed batch is duplicate-free and
    clean, and no accepted task is shared across
    any two listed batches. -/
theorem pairedFraction_pool_list_hygiene
    {p q k : Nat} {tuning heldout : List Nat}
    {batches : List (List Trial)}
    (h : pairedFractionVerdict p q k tuning heldout
      (poolTrials batches)) :
    (∀ a ∈ batches,
      (a.flatMap Trial.acceptedTasks).Nodup
      ∧ ∀ tr ∈ a, runClean tr.system)
    ∧ pairwiseAcceptedDisjoint batches :=
  pool_list_hygiene_parts h.2.2.1 h.2.2.2.1

/-- Honest limit, concretely: zero batches run is
    not a result. The empty batch list meets no
    comparative fraction at all. -/
theorem pool_list_empty_fails (p q k : Nat)
    (tuning heldout : List Nat) :
    ¬ pairedFractionVerdict p q k tuning heldout
        (poolTrials []) := by
  intro h
  exact h.1 rfl

/-- Honest limit, concretely: a winning batch listed
    with a clean stall pools to at-least one-half,
    while the stall batch alone meets no fraction
    with a positive numerator at denominator one.
    The pooled list number hides the weak batch; it
    must never be quoted as if every listed batch
    met it. -/
theorem pool_list_hides_weak_batch_concrete :
    pairedFractionVerdict 1 2 8 [100]
        [1, 2, 3, 4, 5, 6, 7, 8]
        (poolTrials
          [[⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩],
           [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
              ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩]])
      ∧ ¬ pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
            ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩] := by
  have h := pool_hides_weak_part_concrete
  refine ⟨?_, h.2⟩
  simpa [poolTrials] using h.1

/-- Honest limit, concretely: listing the same
    winning batch twice meets no comparative
    fraction at all, because the pooled accepted
    tasks repeat. A batch list cannot count one win
    twice, however the list is presented. -/
theorem pool_list_reused_batch_concrete
    (p q : Nat) :
    ¬ pairedFractionVerdict p q 8 [100]
        [1, 2, 3, 4, 5, 6, 7, 8]
        (poolTrials
          [[⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩],
           [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩]]) := by
  have h := pool_reused_task_concrete p q
  simpa [poolTrials] using h

#print axioms poolTrials_nil
#print axioms poolTrials_cons
#print axioms poolTrials_singleton
#print axioms poolTrials_append
#print axioms mem_poolTrials
#print axioms pairwiseAcceptedDisjoint_cons_iff
#print axioms list_pool_of_pair_pool
#print axioms pairedFraction_pool_list
#print axioms pairedStrictFraction_pool_list
#print axioms pairedFractionBoundary_pool_list
#print axioms paired_pool_list
#print axioms pairedFraction_pool_append
#print axioms pool_list_hygiene_parts
#print axioms pairedFraction_pool_list_hygiene
#print axioms pool_list_empty_fails
#print axioms pool_list_hides_weak_batch_concrete
#print axioms pool_list_reused_batch_concrete
