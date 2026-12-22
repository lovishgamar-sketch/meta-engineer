import FreshSignerPartitionGate

/-! Phase 273: Fresh-signer committee gate — Phase 272
split one fresh block into two committees. Phase 273
generalises the seating rule: a committee seated at any
offset above the fresh base (`freshSignerCommitteeAt`)
has exactly the requested size, is pairwise distinct,
and is namespace-disjoint; two committees whose offset
intervals do not overlap share no id
(`freshSignerCommitteeAt_disjoint`), and three
consecutive committees exactly tile one fresh block
(`freshSignerBlock_split_three`). Any number of roles
can therefore be seated from one certificate by choosing
non-overlapping offsets, with no id serving two roles.

Honest limits, proved concretely
(`fresh_signer_committee_concrete`): on the empty
certificate at minimum 3 the committees at offsets
0/2/5 of sizes 2/3/1 are `[14, 15]`, `[16, 17, 18]`,
`[19]`, tiling the 6-block. The ids are computed
deterministically from the certificate itself, so anyone
can compute every committee — disjoint ids are
separation of seats, not separation of people, and this
gate does not prove the ids belong to independent,
authentic signers, that a signer really attested to its
anchor, or that the universe is complete. Signer
authenticity and independence, signature binding, anchor
independence, authenticity and completeness, timestamp
authenticity, identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run against one, and no lower-cost, margin, or
superiority claim is made. -/

variable (minSize anchorTime anchorTime₂ anchorTime₃
  lodgeTime resultTime : Nat)
  (anchored anchored₂ anchored₃ declared roster l :
    List TaggedTrial)

/-- A committee of `n` fresh ids seated at `offset`
    above the canonical fresh base. Offset 0 is the
    Phase 271 block; offset `m` is the Phase 272 second
    committee after a first committee of size `m`. -/
def freshSignerCommitteeAt (offset n : Nat) : List Nat :=
  freshBlockFrom
    (freshSignerBase minSize anchorTime anchorTime₂
      anchorTime₃ lodgeTime resultTime anchored
      anchored₂ anchored₃ declared roster l + offset) n

/-- Membership in a seated committee, as an interval. -/
theorem mem_freshSignerCommitteeAt {offset n x : Nat} :
    x ∈ freshSignerCommitteeAt minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        offset n
      ↔ freshSignerBase minSize anchorTime anchorTime₂
            anchorTime₃ lodgeTime resultTime anchored
            anchored₂ anchored₃ declared roster l
          + offset ≤ x
        ∧ x < freshSignerBase minSize anchorTime
            anchorTime₂ anchorTime₃ lodgeTime resultTime
            anchored anchored₂ anchored₃ declared
            roster l + offset + n :=
  mem_freshBlockFrom

/-- A seated committee has exactly the requested size
    and is pairwise distinct, at any offset. -/
theorem freshSignerCommitteeAt_length_nodup
    (offset n : Nat) :
    (freshSignerCommitteeAt minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        offset n).length = n
    ∧ (freshSignerCommitteeAt minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        offset n).Nodup :=
  ⟨freshBlockFrom_length _ _, freshBlockFrom_nodup _ _⟩

/-- Every seated committee is namespace-disjoint, at any
    offset: shifting only moves ids further above every
    certificate number. -/
theorem freshSignerCommitteeAt_disjoint_namespace
    (offset n : Nat) :
    ∀ x ∈ freshSignerCommitteeAt minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        offset n,
      x ∉ certNumbers minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l := by
  intro x hx hmem
  have hge := freshBlockFrom_ge hx
  have hle := mem_le_sum hmem
  unfold freshSignerBase at hge
  omega

/-- Two committees whose offset intervals do not overlap
    share no id: no id serves two roles. -/
theorem freshSignerCommitteeAt_disjoint
    {o₁ n₁ o₂ n₂ : Nat} (h : o₁ + n₁ ≤ o₂) :
    ∀ x ∈ freshSignerCommitteeAt minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        o₁ n₁,
      x ∉ freshSignerCommitteeAt minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        o₂ n₂ := by
  intro x hx hx2
  have h1 := (mem_freshSignerCommitteeAt minSize
    anchorTime anchorTime₂ anchorTime₃ lodgeTime
    resultTime anchored anchored₂ anchored₃ declared
    roster l).mp hx
  have h2 := (mem_freshSignerCommitteeAt minSize
    anchorTime anchorTime₂ anchorTime₃ lodgeTime
    resultTime anchored anchored₂ anchored₃ declared
    roster l).mp hx2
  omega

/-- Offset 0 recovers the Phase 271 block, and offset
    `m` recovers the Phase 272 second committee. -/
theorem freshSignerCommitteeAt_zero_and_second
    (m n : Nat) :
    freshSignerCommitteeAt minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        0 n
      = freshSignerBlock n minSize anchorTime
          anchorTime₂ anchorTime₃ lodgeTime resultTime
          anchored anchored₂ anchored₃ declared roster l
    ∧ freshSignerCommitteeAt minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        m n
      = freshSignerSecondBlock minSize anchorTime
          anchorTime₂ anchorTime₃ lodgeTime resultTime
          anchored anchored₂ anchored₃ declared roster l
          m n :=
  ⟨by simp [freshSignerCommitteeAt, freshSignerBlock],
   rfl⟩

/-- Three consecutive committees exactly tile one fresh
    block: sizes `m`, `n`, `p` at offsets `0`, `m`,
    `m + n` concatenate to the `(m + n + p)`-block. -/
theorem freshSignerBlock_split_three (m n p : Nat) :
    freshSignerBlock (m + n + p) minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      = freshSignerCommitteeAt minSize anchorTime
          anchorTime₂ anchorTime₃ lodgeTime resultTime
          anchored anchored₂ anchored₃ declared roster l
          0 m
        ++ freshSignerCommitteeAt minSize anchorTime
          anchorTime₂ anchorTime₃ lodgeTime resultTime
          anchored anchored₂ anchored₃ declared roster l
          m n
        ++ freshSignerCommitteeAt minSize anchorTime
          anchorTime₂ anchorTime₃ lodgeTime resultTime
          anchored anchored₂ anchored₃ declared roster l
          (m + n) p := by
  have h := freshSignerBlock_split minSize anchorTime
    anchorTime₂ anchorTime₃ lodgeTime resultTime
    anchored anchored₂ anchored₃ declared roster l
    (m + n) p
  have h2 := freshSignerBlock_split minSize anchorTime
    anchorTime₂ anchorTime₃ lodgeTime resultTime
    anchored anchored₂ anchored₃ declared roster l m n
  rw [h, h2]
  simp [freshSignerCommitteeAt, freshSignerBlock,
    freshSignerSecondBlock, List.append_assoc]

/-- Honest limits, concretely: on the empty certificate
    at minimum 3 the committees at offsets 0/2/5 of
    sizes 2/3/1 are `[14, 15]`, `[16, 17, 18]`, `[19]`,
    pairwise disjoint and namespace-disjoint — but
    anyone can compute all three from the certificate,
    so this is separation of seats, not of people. -/
theorem fresh_signer_committee_concrete :
    freshSignerCommitteeAt 3 0 1 2 3 4 [] [] [] [] [] []
        0 2 = [14, 15]
    ∧ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] [] [] []
        [] 2 3 = [16, 17, 18]
    ∧ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] [] [] []
        [] 5 1 = [19]
    ∧ freshSignerBlock 6 3 0 1 2 3 4 [] [] [] [] [] []
      = [14, 15, 16, 17, 18, 19]
    ∧ (∀ x ∈ freshSignerCommitteeAt 3 0 1 2 3 4 [] []
          [] [] [] [] 0 2,
        x ∉ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] []
          [] [] [] 2 3)
    ∧ ∀ x ∈ freshSignerCommitteeAt 3 0 1 2 3 4 [] [] []
          [] [] [] 5 1,
        x ∉ certNumbers 3 0 1 2 3 4 [] [] [] [] [] [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact freshSignerCommitteeAt_disjoint 3 0 1 2 3 4
      [] [] [] [] [] [] (by omega)
  · exact freshSignerCommitteeAt_disjoint_namespace
      3 0 1 2 3 4 [] [] [] [] [] [] 5 1

#print axioms mem_freshSignerCommitteeAt
#print axioms freshSignerCommitteeAt_length_nodup
#print axioms freshSignerCommitteeAt_disjoint_namespace
#print axioms freshSignerCommitteeAt_disjoint
#print axioms freshSignerCommitteeAt_zero_and_second
#print axioms freshSignerBlock_split_three
#print axioms fresh_signer_committee_concrete
