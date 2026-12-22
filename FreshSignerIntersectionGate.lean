import FreshSignerOverlapGate

/-! Phase 275: Fresh-signer intersection gate — Phase 274
proved overlapping committees share an id and gave exact
disjointness/containment/equality, but not *how many* seats
are shared. Phase 275 gives the exact count: the shared ids
are precisely one fresh block
(`mem_freshBlockFrom_inter_iff`) whose length is
`freshOverlapCount o₁ n₁ o₂ n₂`, the overlap is zero iff
the Phase 274 disjointness condition holds, it never exceeds
either committee, it is symmetric, a contained committee
shares all of its seats, and for touching/overlapping
committees `span + overlap = n₁ + n₂` — so summing committee
sizes double-counts exactly the overlap, no more, no less.

Honest limits, proved concretely
(`fresh_signer_intersection_concrete`): on the empty
certificate at minimum 3 the size-3 committees at offsets
0 and 2 share exactly the one-seat block `[16]`, and
`5 + 1 = 3 + 3`. This is exact seat arithmetic only: ids are
computed deterministically from the certificate itself, so
anyone can compute every committee — disjoint ids are
separation of seats, not separation of people, and this
gate does not prove the ids belong to independent, authentic
signers, that a signer really attested to its anchor, or
that the universe is complete. Signer authenticity and
independence, signature binding, anchor independence,
authenticity and completeness, timestamp authenticity,
identity authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against one, and
no lower-cost, margin, or superiority claim is made. -/

/-- Exact number of shared seats between committees at
    offsets `o₁`, `o₂` of sizes `n₁`, `n₂`: length of the
    overlap of the two offset intervals (truncated
    subtraction makes separated intervals give 0). -/
def freshOverlapCount (o₁ n₁ o₂ n₂ : Nat) : Nat :=
  min (o₁ + n₁) (o₂ + n₂) - max o₁ o₂

/-- The shared ids are exactly one fresh block: an id sits
    in both committees iff it sits in the intersection
    block, whose length is therefore the exact shared-seat
    count. -/
theorem mem_freshBlockFrom_inter_iff
    {base o₁ n₁ o₂ n₂ x : Nat} :
    (x ∈ freshBlockFrom (base + o₁) n₁
      ∧ x ∈ freshBlockFrom (base + o₂) n₂)
    ↔ x ∈ freshBlockFrom (base + max o₁ o₂)
        (freshOverlapCount o₁ n₁ o₂ n₂) := by
  simp only [mem_freshBlockFrom, freshOverlapCount]
  omega

/-- The intersection block has exactly `freshOverlapCount`
    seats and no seat twice. -/
theorem freshBlockFrom_inter_length_nodup
    (base o₁ n₁ o₂ n₂ : Nat) :
    (freshBlockFrom (base + max o₁ o₂)
        (freshOverlapCount o₁ n₁ o₂ n₂)).length
      = freshOverlapCount o₁ n₁ o₂ n₂
    ∧ (freshBlockFrom (base + max o₁ o₂)
        (freshOverlapCount o₁ n₁ o₂ n₂)).Nodup :=
  ⟨freshBlockFrom_length _ _, freshBlockFrom_nodup _ _⟩

/-- Zero overlap is exactly Phase 274 disjointness: a
    committee is empty or the intervals are separated. -/
theorem freshOverlapCount_eq_zero_iff
    {o₁ n₁ o₂ n₂ : Nat} :
    freshOverlapCount o₁ n₁ o₂ n₂ = 0
    ↔ n₁ = 0 ∨ n₂ = 0 ∨ o₁ + n₁ ≤ o₂ ∨ o₂ + n₂ ≤ o₁ := by
  simp only [freshOverlapCount]
  omega

/-- The overlap never exceeds either committee: shared
    seats cannot outnumber the seats there are. -/
theorem freshOverlapCount_le (o₁ n₁ o₂ n₂ : Nat) :
    freshOverlapCount o₁ n₁ o₂ n₂ ≤ n₁
    ∧ freshOverlapCount o₁ n₁ o₂ n₂ ≤ n₂ := by
  simp only [freshOverlapCount]
  omega

/-- Overlap is symmetric: swapping the committees changes
    neither the shared seats nor their count. -/
theorem freshOverlapCount_symm (o₁ n₁ o₂ n₂ : Nat) :
    freshOverlapCount o₁ n₁ o₂ n₂
      = freshOverlapCount o₂ n₂ o₁ n₁ := by
  simp only [freshOverlapCount, Nat.min_comm, Nat.max_comm]

/-- A contained committee shares all of its seats: if the
    first interval fits inside the second, the overlap is
    the whole first committee. -/
theorem freshOverlapCount_of_subset
    {o₁ n₁ o₂ n₂ : Nat}
    (hlo : o₂ ≤ o₁) (hhi : o₁ + n₁ ≤ o₂ + n₂) :
    freshOverlapCount o₁ n₁ o₂ n₂ = n₁ := by
  simp only [freshOverlapCount]
  omega

/-- No double-counting, exactly: for touching or
    overlapping committees, span plus overlap equals the
    sum of sizes, so the number of distinct seats is
    `n₁ + n₂ - freshOverlapCount o₁ n₁ o₂ n₂`. -/
theorem fresh_span_add_overlap
    {o₁ n₁ o₂ n₂ : Nat}
    (h₁ : o₁ ≤ o₂ + n₂) (h₂ : o₂ ≤ o₁ + n₁) :
    (max (o₁ + n₁) (o₂ + n₂) - min o₁ o₂)
        + freshOverlapCount o₁ n₁ o₂ n₂
      = n₁ + n₂ := by
  simp only [freshOverlapCount]
  omega

/-- Honest limits, concretely: on the empty certificate at
    minimum 3 the size-3 committees at offsets 0 and 2
    share exactly one seat, id 16, and span 5 plus overlap
    1 equals 3 + 3 — exact seat arithmetic anyone can
    recompute from the certificate, not separation of
    people. -/
theorem fresh_signer_intersection_concrete :
    freshOverlapCount 0 3 2 3 = 1
    ∧ freshBlockFrom (14 + max 0 2)
        (freshOverlapCount 0 3 2 3) = [16]
    ∧ 16 ∈ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] []
        [] [] [] 0 3
    ∧ 16 ∈ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] []
        [] [] [] 2 3
    ∧ (max (0 + 3) (2 + 3) - min 0 2)
        + freshOverlapCount 0 3 2 3 = 3 + 3 := by
  exact ⟨rfl, rfl, by decide, by decide, rfl⟩

#print axioms mem_freshBlockFrom_inter_iff
#print axioms freshBlockFrom_inter_length_nodup
#print axioms freshOverlapCount_eq_zero_iff
#print axioms freshOverlapCount_le
#print axioms freshOverlapCount_symm
#print axioms freshOverlapCount_of_subset
#print axioms fresh_span_add_overlap
#print axioms fresh_signer_intersection_concrete
