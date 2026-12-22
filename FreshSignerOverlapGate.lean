import FreshSignerCommitteeGate

/-! Phase 274: Fresh-signer overlap gate — Phase 273
proved committees with non-overlapping offset intervals
share no id, but only in that direction. Phase 274
closes the converse, so the seating rule is exact, not
one-way: two committees whose intervals overlap
necessarily share an id
(`freshBlockFrom_overlap_shares`), disjointness holds
iff a committee is empty or the intervals are separated
(`freshBlockFrom_disjoint_iff`), containment holds iff
the inner committee is empty or its interval fits inside
the outer one (`freshBlockFrom_subset_iff`), and two
committees are equal iff both are empty or offset and
size both agree (`freshBlockFrom_eq_iff`). No choice of
offsets can seat two overlapping roles on disjoint ids,
and no distinct seating can masquerade as the same
committee.

Honest limits, proved concretely
(`fresh_signer_overlap_concrete`): on the empty
certificate at minimum 3 the committees at offsets 0
and 2 of size 3 are `[14, 15, 16]` and `[16, 17, 18]`,
sharing id 16. Exactness is about seat arithmetic only:
the ids are computed deterministically from the
certificate itself, so anyone can compute every
committee — disjoint ids are separation of seats, not
separation of people, and this gate does not prove the
ids belong to independent, authentic signers, that a
signer really attested to its anchor, or that the
universe is complete. Signer authenticity and
independence, signature binding, anchor independence,
authenticity and completeness, timestamp authenticity,
identity authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run
against one, and no lower-cost, margin, or superiority
claim is made. -/

/-- Overlapping intervals necessarily share an id: the
    converse of Phase 273's disjointness direction. -/
theorem freshBlockFrom_overlap_shares
    {base o₁ n₁ o₂ n₂ : Nat}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h₁ : o₁ < o₂ + n₂) (h₂ : o₂ < o₁ + n₁) :
    ∃ x, x ∈ freshBlockFrom (base + o₁) n₁
      ∧ x ∈ freshBlockFrom (base + o₂) n₂ := by
  by_cases hle : o₁ ≤ o₂
  · exact ⟨base + o₂, by
      rw [mem_freshBlockFrom]; omega, by
      rw [mem_freshBlockFrom]; omega⟩
  · exact ⟨base + o₁, by
      rw [mem_freshBlockFrom]; omega, by
      rw [mem_freshBlockFrom]; omega⟩

/-- Disjointness is exact: two committees share no id
    iff one is empty or their offset intervals are
    separated. There is no overlapping-but-disjoint
    seating. -/
theorem freshBlockFrom_disjoint_iff
    {base o₁ n₁ o₂ n₂ : Nat} :
    (∀ x ∈ freshBlockFrom (base + o₁) n₁,
      x ∉ freshBlockFrom (base + o₂) n₂)
    ↔ n₁ = 0 ∨ n₂ = 0 ∨ o₁ + n₁ ≤ o₂ ∨ o₂ + n₂ ≤ o₁ := by
  constructor
  · intro h
    by_cases hn₁ : n₁ = 0
    · exact Or.inl hn₁
    by_cases hn₂ : n₂ = 0
    · exact Or.inr (Or.inl hn₂)
    by_cases hle : o₁ + n₁ ≤ o₂
    · exact Or.inr (Or.inr (Or.inl hle))
    by_cases hle₂ : o₂ + n₂ ≤ o₁
    · exact Or.inr (Or.inr (Or.inr hle₂))
    obtain ⟨x, hx₁, hx₂⟩ :=
      freshBlockFrom_overlap_shares (base := base)
        (o₁ := o₁) (n₁ := n₁) (o₂ := o₂) (n₂ := n₂)
        (by omega) (by omega) (by omega) (by omega)
    exact absurd hx₂ (h x hx₁)
  · rintro (rfl | rfl | hle | hle) x hx
    · simp [freshBlockFrom] at hx
    · simp [freshBlockFrom]
    · rw [mem_freshBlockFrom] at hx ⊢; omega
    · rw [mem_freshBlockFrom] at hx ⊢; omega

/-- Containment is exact: one committee sits inside
    another iff it is empty or its offset interval fits
    inside the other's. -/
theorem freshBlockFrom_subset_iff
    {base o₁ n₁ o₂ n₂ : Nat} :
    (∀ x ∈ freshBlockFrom (base + o₁) n₁,
      x ∈ freshBlockFrom (base + o₂) n₂)
    ↔ n₁ = 0 ∨ (o₂ ≤ o₁ ∧ o₁ + n₁ ≤ o₂ + n₂) := by
  constructor
  · intro h
    by_cases hn₁ : n₁ = 0
    · exact Or.inl hn₁
    right
    have hfirst : base + o₁
        ∈ freshBlockFrom (base + o₂) n₂ :=
      h _ (by rw [mem_freshBlockFrom]; omega)
    have hlast : base + o₁ + n₁ - 1
        ∈ freshBlockFrom (base + o₂) n₂ :=
      h _ (by rw [mem_freshBlockFrom]; omega)
    rw [mem_freshBlockFrom] at hfirst hlast
    omega
  · rintro (rfl | ⟨hlo, hhi⟩) x hx
    · simp [freshBlockFrom] at hx
    · rw [mem_freshBlockFrom] at hx ⊢; omega

/-- Equality is exact: two committees are the same list
    iff both are empty, or offset and size both agree.
    A different seating cannot pass as the same
    committee. -/
theorem freshBlockFrom_eq_iff
    {base o₁ n₁ o₂ n₂ : Nat} :
    freshBlockFrom (base + o₁) n₁
        = freshBlockFrom (base + o₂) n₂
    ↔ (n₁ = 0 ∧ n₂ = 0) ∨ (o₁ = o₂ ∧ n₁ = n₂) := by
  constructor
  · intro h
    have hlen : n₁ = n₂ := by
      have := congrArg List.length h
      rwa [freshBlockFrom_length,
        freshBlockFrom_length] at this
    by_cases hn₁ : n₁ = 0
    · exact Or.inl ⟨hn₁, by omega⟩
    right
    have hsub₁ := (freshBlockFrom_subset_iff
      (base := base) (o₁ := o₁) (n₁ := n₁)
      (o₂ := o₂) (n₂ := n₂)).mp (fun x hx => h ▸ hx)
    have hsub₂ := (freshBlockFrom_subset_iff
      (base := base) (o₁ := o₂) (n₁ := n₂)
      (o₂ := o₁) (n₂ := n₁)).mp (fun x hx => h ▸ hx)
    rcases hsub₁ with h0 | ⟨hlo, -⟩
    · exact absurd h0 hn₁
    rcases hsub₂ with h0 | ⟨hlo₂, -⟩
    · omega
    exact ⟨by omega, hlen⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

/-- Honest limits, concretely: on the empty certificate
    at minimum 3 the size-3 committees at offsets 0 and
    2 overlap and share id 16 — overlapping roles cannot
    be seated disjointly, and anyone can compute both
    committees from the certificate, so this is exact
    seat arithmetic, not separation of people. -/
theorem fresh_signer_overlap_concrete :
    freshSignerCommitteeAt 3 0 1 2 3 4 [] [] [] [] [] []
        0 3 = [14, 15, 16]
    ∧ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] [] [] []
        [] 2 3 = [16, 17, 18]
    ∧ 16 ∈ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] []
        [] [] [] 0 3
    ∧ 16 ∈ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] []
        [] [] [] 2 3
    ∧ ¬ (∀ x ∈ freshSignerCommitteeAt 3 0 1 2 3 4 [] []
          [] [] [] [] 0 3,
        x ∉ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] []
          [] [] [] 2 3) := by
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  intro h
  exact h 16 (by decide) (by decide)

#print axioms freshBlockFrom_overlap_shares
#print axioms freshBlockFrom_disjoint_iff
#print axioms freshBlockFrom_subset_iff
#print axioms freshBlockFrom_eq_iff
#print axioms fresh_signer_overlap_concrete
