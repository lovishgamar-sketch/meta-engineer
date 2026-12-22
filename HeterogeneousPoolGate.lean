import PairedListPoolGate

/-! Phase 221: Heterogeneous pool gate — batches
that met different fractions, and mixed strict /
at-least batches, pool honestly.

Phase 220 pooled a list of batches only when every
batch met the SAME fraction. Real reporting is
heterogeneous: one seed clears three-quarters,
another only two-thirds, a third is quoted strictly
("over one-half") while the rest are at-least. Two
quotations were unguarded. First, the strongest
batch's fraction could be quoted for the pool.
Second, a strict batch pooled with at-least batches
could be downgraded in prose — or, worse, an
all-at-least pool upgraded to strict language.

Phase 221 proves the exact bookkeeping. A strict
batch pooled with an at-least batch at the same
fraction is strict over the pool
(`pairedStrict_pool_atLeast`, and symmetrically
`pairedAtLeast_pool_strict`): one strict part is
enough, and no part needs to be strict alone at a
higher fraction. A list of batches each meeting
SOME fraction at or above a target pools to that
target (`pairedFraction_pool_list_of_ge`), and
likewise for strict fractions
(`pairedStrictFraction_pool_list_of_ge`) — the
target is capped by the weakest batch, never the
strongest. Mixed lists pool strict when the head
batch is strict at or above the target and every
remaining batch is at-least at or above it
(`pairedStrict_pool_list_mixed`); listing the
strict batch first is presentation, since the
cross-batch disjointness hypothesis is over the
whole list either way.

Honest limit, proved concretely: a winning batch
pooled with a clean stall meets at-least one-half
but does NOT meet at-least 100%
(`hetero_pool_not_upgrade_concrete`), so the
strongest part's fraction can never be quoted for
the pool. That the batch list is complete — every
batch actually run listed, none omitted — same
sealed tasks per pairing, one honest spend unit,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB.
The v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. -/

/-- One strict part carries the pool: a batch
    strictly over `p / q` pooled with a batch
    at-least `p / q`, no accepted task shared, is
    strictly over `p / q` over the whole pool. -/
theorem pairedStrict_pool_atLeast {p q k : Nat}
    {tuning heldout : List Nat}
    {a b : List Trial}
    (ha : pairedStrictFractionVerdict p q k tuning
      heldout a)
    (hb : pairedFractionVerdict p q k tuning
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
          Nat.add_lt_add_of_lt_of_le hlena hlenb
      _ = q * (wa ++ wb).length := by
          simp [List.length_append, Nat.mul_add]
  · intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h => exact hwina tr h
    | inr h => exact hwinb tr h

/-- Symmetrically, an at-least batch pooled with a
    strict batch at the same fraction is strict
    over the pool: which part was strict does not
    matter, only that one part was. -/
theorem pairedAtLeast_pool_strict {p q k : Nat}
    {tuning heldout : List Nat}
    {a b : List Trial}
    (ha : pairedFractionVerdict p q k tuning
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
          Nat.add_lt_add_of_le_of_lt hlena hlenb
      _ = q * (wa ++ wb).length := by
          simp [List.length_append, Nat.mul_add]
  · intro tr hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h => exact hwina tr h
    | inr h => exact hwinb tr h

/-- Heterogeneous at-least pooling: every listed
    batch meeting SOME fraction at or above the
    target `p / q`, pairwise disjoint, pools to
    the target. The weakest batch caps the pooled
    claim; the strongest batch's fraction is not
    quotable for the pool. -/
theorem pairedFraction_pool_list_of_ge
    {p q k : Nat} {tuning heldout : List Nat}
    {batches : List (List Trial)}
    (hq : 0 < q)
    (hne : batches ≠ [])
    (hall : ∀ a ∈ batches, ∃ pa qa : Nat,
      0 < qa ∧ p * qa ≤ pa * q
      ∧ pairedFractionVerdict pa qa k tuning
          heldout a)
    (hdisj : pairwiseAcceptedDisjoint batches) :
    pairedFractionVerdict p q k tuning heldout
      (poolTrials batches) :=
  pairedFraction_pool_list hne
    (fun a ha => by
      obtain ⟨pa, qa, hqa, hge, hclaim⟩ := hall a ha
      exact pairedFractionVerdict_mono hq hqa hge
        hclaim)
    hdisj

/-- Heterogeneous strict pooling: every listed
    batch strictly over some fraction at or above
    the target pools to strictly over the target. -/
theorem pairedStrictFraction_pool_list_of_ge
    {p q k : Nat} {tuning heldout : List Nat}
    {batches : List (List Trial)}
    (hq : 0 < q)
    (hne : batches ≠ [])
    (hall : ∀ a ∈ batches, ∃ pa qa : Nat,
      0 < qa ∧ p * qa ≤ pa * q
      ∧ pairedStrictFractionVerdict pa qa k tuning
          heldout a)
    (hdisj : pairwiseAcceptedDisjoint batches) :
    pairedStrictFractionVerdict p q k tuning
      heldout (poolTrials batches) :=
  pairedStrictFraction_pool_list hne
    (fun a ha => by
      obtain ⟨pa, qa, hqa, hge, hclaim⟩ := hall a ha
      exact pairedStrictFractionVerdict_mono hq hqa
        hge hclaim)
    hdisj

/-- Mixed pooling over a list: a head batch strict
    at or above the target, every remaining batch
    at-least at or above it, the whole list pairwise
    disjoint, pools to strict over the target. One
    strict batch carries a list of at-least batches;
    no at-least batch is upgraded on its own. -/
theorem pairedStrict_pool_list_mixed
    {p q k : Nat} {tuning heldout : List Nat}
    {a : List Trial} {rest : List (List Trial)}
    (hq : 0 < q)
    (ha : ∃ pa qa : Nat,
      0 < qa ∧ p * qa ≤ pa * q
      ∧ pairedStrictFractionVerdict pa qa k tuning
          heldout a)
    (hrest : ∀ b ∈ rest, ∃ pb qb : Nat,
      0 < qb ∧ p * qb ≤ pb * q
      ∧ pairedFractionVerdict pb qb k tuning
          heldout b)
    (hdisj : pairwiseAcceptedDisjoint (a :: rest)) :
    pairedStrictFractionVerdict p q k tuning
      heldout (poolTrials (a :: rest)) := by
  obtain ⟨pa, qa, hqa, hge, hclaim⟩ := ha
  have ha' : pairedStrictFractionVerdict p q k
      tuning heldout a :=
    pairedStrictFractionVerdict_mono hq hqa hge
      hclaim
  by_cases hrest_nil : rest = []
  · subst hrest_nil
    simpa [poolTrials] using ha'
  · have hpool_rest : pairedFractionVerdict p q k
        tuning heldout (poolTrials rest) :=
      pairedFraction_pool_list_of_ge hq hrest_nil
        hrest hdisj.2
    rw [poolTrials_cons]
    exact pairedStrict_pool_atLeast ha' hpool_rest
      hdisj.1

/-- Honest limit, concretely: a winning batch
    pooled with a clean stall meets at-least
    one-half, but not at-least 100%. Heterogeneous
    pooling is capped by the weak part; the strong
    part's fraction can never be quoted for the
    pool. -/
theorem hetero_pool_not_upgrade_concrete :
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
          (poolTrials
            [[⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
                ⟨7, 8, 0, 8, 100, 10, 18⟩,
                [1, 2, 3, 4, 5, 6, 7, 8]⟩],
             [⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
                ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩]]) := by
  refine ⟨pool_list_hides_weak_batch_concrete.1,
    ?_⟩
  intro h
  have hpaired := (pairedFraction11_iff_paired 8
    [100] [1, 2, 3, 4, 5, 6, 7, 8] _).mp h
  have hstall := hpaired.2.2.1
    ⟨⟨0, 8, 0, 0, 100, 10, 10⟩,
      ⟨0, 8, 0, 0, 100, 10, 10⟩, []⟩
    (by simp [poolTrials])
  exact strictlyBeats_irrefl _ hstall.2

#print axioms pairedStrict_pool_atLeast
#print axioms pairedAtLeast_pool_strict
#print axioms pairedFraction_pool_list_of_ge
#print axioms pairedStrictFraction_pool_list_of_ge
#print axioms pairedStrict_pool_list_mixed
#print axioms hetero_pool_not_upgrade_concrete
