import PairedStrictFractionGate

/-! Phase 219: Paired pool gate — pooling batches
without cherry-picking.

Phases 217-218 gave at-least and strict comparative
fractions for ONE batch. Real benchmark reporting
runs several batches (seeds, days, task shards) and
then quotes one number. Two quotations were
unguarded. First, the best batch could be quoted
while the pooled result over every batch run says
less. Second, two batches each meeting a fraction
could be pooled in prose with no statement of what
the pool keeps — in particular whether accepted
tasks reused ACROSS batches (invisible inside each
batch alone) silently double-count.

Phase 219 proves pooling is exact bookkeeping, not
a loophole. If two batches each meet the same
at-least fraction and no accepted task appears in
both, the pooled batch meets that fraction
(`pairedFraction_pool`); batches meeting different
fractions pool to any fraction at or below both
(`pairedFraction_pool_of_le`), never above the
weaker one by this route. Strict fractions pool the
same way (`pairedStrictFraction_pool`), exact
boundary batches pool to the boundary
(`pairedFractionBoundary_pool`), and two paired
results pool to a paired result (`paired_pool`).
Hygiene also splits back out: a pooled claim forces
each part duplicate-free and clean
(`pairedFraction_pool_hygiene_parts`), so a dirty
run or a reused task in either part kills the pool
at every fraction.

Honest limits, proved concretely. Pooling hides a
weak part: one winning trial pooled with one clean
stall meets at-least one-half while the stall batch
alone meets no positive fraction at denominator
one (`pool_hides_weak_part_concrete`) — the pooled
number must never be quoted as if every batch met
it. And cross-batch reuse is fatal even when each
batch alone is a paired result: the same winning
trial pooled with itself meets no fraction at all
(`pool_reused_task_concrete`), because the pooled
accepted-task list is not duplicate-free. A
complete list of batches actually run, same sealed
tasks per pairing, one honest spend unit, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
trial of this shape has been run against one, and
no lower-cost, margin, or superiority claim is
made. -/

/-- Shared hygiene for a pooled batch: non-empty,
    disjoint tuning/held-out, duplicate-free
    accepted tasks across both parts, every system
    run clean. Cross-batch task disjointness is
    the one hypothesis neither part can supply
    alone. -/
theorem pool_hygiene
    {tuning heldout : List Nat}
    {a b : List Trial}
    (ha_ne : a ≠ [])
    (hdisj : disjointTasks tuning heldout)
    (ha_nd : (a.flatMap Trial.acceptedTasks).Nodup)
    (hb_nd : (b.flatMap Trial.acceptedTasks).Nodup)
    (ha_clean : ∀ tr ∈ a, runClean tr.system)
    (hb_clean : ∀ tr ∈ b, runClean tr.system)
    (hcross : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ b.flatMap Trial.acceptedTasks) :
    a ++ b ≠ []
    ∧ disjointTasks tuning heldout
    ∧ ((a ++ b).flatMap Trial.acceptedTasks).Nodup
    ∧ ∀ tr ∈ a ++ b, runClean tr.system := by
  refine ⟨?_, hdisj, ?_, ?_⟩
  · intro h
    apply ha_ne
    cases a with
    | nil => rfl
    | cons x xs => simp at h
  · rw [List.flatMap_append]
    exact nodup_append_of_disjoint ha_nd hb_nd hcross
  · intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h => exact ha_clean tr h
    | inr h => exact hb_clean tr h

/-- Two batches meeting the same at-least
    comparative fraction pool to that fraction,
    provided no accepted task is reused across
    the batches. The pooled winning sublist is
    the append of the two winning sublists, so
    wins are still counted with multiplicity. -/
theorem pairedFraction_pool {p q k : Nat}
    {tuning heldout : List Nat}
    {a b : List Trial}
    (ha : pairedFractionVerdict p q k tuning
      heldout a)
    (hb : pairedFractionVerdict p q k tuning
      heldout b)
    (hcross : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ b.flatMap Trial.acceptedTasks) :
    pairedFractionVerdict p q k tuning heldout
      (a ++ b) := by
  obtain ⟨wa, hsuba, hlena, hwina⟩ := ha.2.2.2.2
  obtain ⟨wb, hsubb, hlenb, hwinb⟩ := hb.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    ha.1 ha.2.1 ha.2.2.1 hb.2.2.1 ha.2.2.2.1
    hb.2.2.2.1 hcross
  refine ⟨hne, hdisj, hnd, hclean, wa ++ wb,
    hsuba.append hsubb, ?_, ?_⟩
  · calc p * (a ++ b).length
        = p * a.length + p * b.length := by
          simp [List.length_append, Nat.mul_add]
      _ ≤ q * wa.length + q * wb.length :=
          Nat.add_le_add hlena hlenb
      _ = q * (wa ++ wb).length := by
          simp [List.length_append, Nat.mul_add]
  · intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h => exact hwina tr h
    | inr h => exact hwinb tr h

/-- Batches meeting different fractions pool to
    any fraction at or below both — the weaker
    batch caps the pooled claim by this route.
    Pooling never upgrades past the weaker part. -/
theorem pairedFraction_pool_of_le
    {p q p₁ q₁ p₂ q₂ k : Nat}
    {tuning heldout : List Nat}
    {a b : List Trial}
    (hq : 0 < q) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h₁ : p * q₁ ≤ p₁ * q)
    (h₂ : p * q₂ ≤ p₂ * q)
    (ha : pairedFractionVerdict p₁ q₁ k tuning
      heldout a)
    (hb : pairedFractionVerdict p₂ q₂ k tuning
      heldout b)
    (hcross : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ b.flatMap Trial.acceptedTasks) :
    pairedFractionVerdict p q k tuning heldout
      (a ++ b) :=
  pairedFraction_pool
    (pairedFractionVerdict_mono hq hq₁ h₁ ha)
    (pairedFractionVerdict_mono hq hq₂ h₂ hb)
    hcross

/-- Strict comparative fractions pool the same
    way: over `p / q` winning in each part is
    over `p / q` winning in the pool. -/
theorem pairedStrictFraction_pool {p q k : Nat}
    {tuning heldout : List Nat}
    {a b : List Trial}
    (ha : pairedStrictFractionVerdict p q k tuning
      heldout a)
    (hb : pairedStrictFractionVerdict p q k tuning
      heldout b)
    (hcross : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ b.flatMap Trial.acceptedTasks) :
    pairedStrictFractionVerdict p q k tuning
      heldout (a ++ b) := by
  obtain ⟨wa, hsuba, hlena, hwina⟩ := ha.2.2.2.2
  obtain ⟨wb, hsubb, hlenb, hwinb⟩ := hb.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    ha.1 ha.2.1 ha.2.2.1 hb.2.2.1 ha.2.2.2.1
    hb.2.2.2.1 hcross
  refine ⟨hne, hdisj, hnd, hclean, wa ++ wb,
    hsuba.append hsubb, ?_, ?_⟩
  · calc p * (a ++ b).length
        = p * a.length + p * b.length := by
          simp [List.length_append, Nat.mul_add]
      _ < q * wa.length + q * wb.length :=
          Nat.add_lt_add hlena hlenb
      _ = q * (wa ++ wb).length := by
          simp [List.length_append, Nat.mul_add]
  · intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h => exact hwina tr h
    | inr h => exact hwinb tr h

/-- Exact-boundary batches pool to the boundary:
    equality in each part is equality in the pool,
    so pooling cannot move a result off the
    boundary into strict language. -/
theorem pairedFractionBoundary_pool {p q k : Nat}
    {tuning heldout : List Nat}
    {a b : List Trial}
    (ha : pairedFractionBoundary p q k tuning
      heldout a)
    (hb : pairedFractionBoundary p q k tuning
      heldout b)
    (hcross : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ b.flatMap Trial.acceptedTasks) :
    pairedFractionBoundary p q k tuning heldout
      (a ++ b) := by
  obtain ⟨wa, hsuba, hlena, hwina⟩ := ha.2.2.2.2
  obtain ⟨wb, hsubb, hlenb, hwinb⟩ := hb.2.2.2.2
  obtain ⟨hne, hdisj, hnd, hclean⟩ := pool_hygiene
    ha.1 ha.2.1 ha.2.2.1 hb.2.2.1 ha.2.2.2.1
    hb.2.2.2.1 hcross
  refine ⟨hne, hdisj, hnd, hclean, wa ++ wb,
    hsuba.append hsubb, ?_, ?_⟩
  · calc p * (a ++ b).length
        = p * a.length + p * b.length := by
          simp [List.length_append, Nat.mul_add]
      _ = q * wa.length + q * wb.length := by
          rw [hlena, hlenb]
      _ = q * (wa ++ wb).length := by
          simp [List.length_append, Nat.mul_add]
  · intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h => exact hwina tr h
    | inr h => exact hwinb tr h

/-- Two paired results pool to a paired result,
    again only with no accepted task reused
    across the batches. -/
theorem paired_pool {k : Nat}
    {tuning heldout : List Nat}
    {a b : List Trial}
    (ha : pairedVerdict k tuning heldout a)
    (hb : pairedVerdict k tuning heldout b)
    (hcross : ∀ x ∈ a.flatMap Trial.acceptedTasks,
      x ∉ b.flatMap Trial.acceptedTasks) :
    pairedVerdict k tuning heldout (a ++ b) :=
  (pairedFraction11_iff_paired k tuning heldout
    (a ++ b)).mp
    (pairedFraction_pool
      (paired_imp_pairedFraction (Nat.le_refl 1) ha)
      (paired_imp_pairedFraction (Nat.le_refl 1) hb)
      hcross)

/-- Hygiene splits back out of a pooled claim:
    each part is duplicate-free and clean, and no
    accepted task is shared across the parts. A
    pooled claim cannot launder a dirty or reusing
    part. -/
theorem pairedFraction_pool_hygiene_parts
    {p q k : Nat} {tuning heldout : List Nat}
    {a b : List Trial}
    (h : pairedFractionVerdict p q k tuning
      heldout (a ++ b)) :
    (a.flatMap Trial.acceptedTasks).Nodup
    ∧ (b.flatMap Trial.acceptedTasks).Nodup
    ∧ (∀ x ∈ a.flatMap Trial.acceptedTasks,
        x ∉ b.flatMap Trial.acceptedTasks)
    ∧ (∀ tr ∈ a, runClean tr.system)
    ∧ ∀ tr ∈ b, runClean tr.system := by
  have hnd := h.2.2.1
  rw [List.flatMap_append, List.nodup_append] at hnd
  refine ⟨hnd.1, hnd.2.1, ?_, ?_, ?_⟩
  · intro x hx hxb
    exact hnd.2.2 x hx x hxb rfl
  · intro tr hm
    exact h.2.2.2.1 tr
      (List.mem_append_left b hm)
  · intro tr hm
    exact h.2.2.2.1 tr
      (List.mem_append_right a hm)

/-- Honest limit, concretely: one winning trial
    pooled with one clean stall meets at-least
    one-half, while the stall batch alone meets
    no fraction with a positive numerator at
    denominator one. The pooled number hides the
    weak part; it must never be quoted as if
    every batch met it. -/
theorem pool_hides_weak_part_concrete :
    pairedFractionVerdict 1 2 8 [100]
        [1, 2, 3, 4, 5, 6, 7, 8]
        ([⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]
          ++ [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
              ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩])
      ∧ ¬ pairedFractionVerdict 1 1 8 [100]
          [1, 2, 3, 4, 5, 6, 7, 8]
          [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
            ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩] := by
  constructor
  · refine ⟨by simp,
      by intro t ht; simp at ht; rw [ht]; decide,
      by decide, ?_,
      [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
        ⟨7, 8, 0, 8, 100, 10, 18⟩,
        [1, 2, 3, 4, 5, 6, 7, 8]⟩],
      by decide, by decide, ?_⟩
    · intro tr hm
      simp at hm
      rcases hm with rfl | rfl <;>
        exact ⟨rfl, by decide⟩
    · intro tr hm
      simp at hm
      rw [hm]
      refine ⟨⟨⟨by decide, rfl, by decide,
        by decide, by decide⟩,
        by intro t ht; simp at ht; rw [ht]; decide,
        by decide, by decide, rfl⟩,
        ⟨⟨rfl, rfl, by decide, by decide,
          by decide, by decide, by decide⟩,
          Or.inl (by decide)⟩⟩
  · intro h
    obtain ⟨tr, hm, -, hbeat⟩ :=
      pairedFraction_exists_winning (by decide) h
    simp at hm
    rw [hm] at hbeat
    have hstrict := hbeat.2
    simp at hstrict

/-- Honest limit, concretely: cross-batch reuse
    is fatal. The same winning trial pooled with
    itself — each part alone a paired result —
    meets no comparative fraction at all, because
    the pooled accepted tasks repeat. Pooling is
    not a way to count one win twice. -/
theorem pool_reused_task_concrete (p q : Nat) :
    ¬ pairedFractionVerdict p q 8 [100]
        [1, 2, 3, 4, 5, 6, 7, 8]
        ([⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]
          ++ [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
              ⟨7, 8, 0, 8, 100, 10, 18⟩,
              [1, 2, 3, 4, 5, 6, 7, 8]⟩]) := by
  intro h
  exact absurd h.2.2.1 (by decide)

#print axioms pool_hygiene
#print axioms pairedFraction_pool
#print axioms pairedFraction_pool_of_le
#print axioms pairedStrictFraction_pool
#print axioms pairedFractionBoundary_pool
#print axioms paired_pool
#print axioms pairedFraction_pool_hygiene_parts
#print axioms pool_hides_weak_part_concrete
#print axioms pool_reused_task_concrete
