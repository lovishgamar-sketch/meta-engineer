import SignerNamespaceAnchorFloorGate

/-! Phase 270: Fresh-signer namespace anchor floor
gate — Phase 269 requires three claimed signer ids
disjoint from the certificate namespace, but left open
whether such ids always exist: a certificate whose
namespace covered every natural would make the gate
vacuous. Phase 270 closes that: the namespace is a
finite list, so `freshSignerBase` (one more than the
sum of every namespace number) and its two successors
are always outside it (`fresh_signers_separated`), and
the gate instantiated at those canonical fresh ids
quotes exactly Phase 268's stack at the same ids
(`freshSignerNamespaceAnchorFloor_eq_score`). So the
namespace check is never impossible to satisfy, and
no operator choice of signer ids is needed to state
the quote.

Honest limits, proved concretely
(`fresh_signer_namespace_anchor_floor_concrete`): the
full three-identity universe at minimum 3 quotes 2
under the canonical fresh signers, and three strong
identities still quote 7. The fresh ids are computed
deterministically from the certificate itself, so
anyone can compute them — they carry no authenticity
at all, and this gate does not prove the ids belong
to independent, authentic signers, that a signer
really attested to its anchor, or that the universe
is complete. Signer authenticity and independence,
signature binding, anchor independence, authenticity
and completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth, sealed
tasks, honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority claim
is made. -/

/-- Every member of a list of naturals is at most the
    sum of the list. -/
theorem mem_le_sum {n : Nat} {l : List Nat}
    (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.sum_cons]
    cases List.mem_cons.mp h with
    | inl h => omega
    | inr h => have := ih h; omega

/-- The canonical fresh signer base: one more than the
    sum of every number in the certificate namespace,
    hence larger than every namespace number. -/
def freshSignerBase
    (minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat)
    (anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial) : Nat :=
  (certNumbers minSize anchorTime anchorTime₂
    anchorTime₃ lodgeTime resultTime anchored anchored₂
    anchored₃ declared roster l).sum + 1

/-- Fresh ids always exist: the base and its two
    successors are pairwise distinct and none lies in
    the certificate namespace, whatever it contains.
    The Phase 269 namespace check is never vacuous. -/
theorem fresh_signers_separated
    (minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat)
    (anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial) :
    (freshSignerBase minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l
      ≠ freshSignerBase minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l + 1
      ∧ freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l + 2
        ≠ freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l
      ∧ freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l + 2
        ≠ freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l + 1)
    ∧ freshSignerBase minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l
      ∉ certNumbers minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l
    ∧ freshSignerBase minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l + 1
      ∉ certNumbers minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l
    ∧ freshSignerBase minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l + 2
      ∉ certNumbers minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l := by
  refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_, ?_⟩ <;>
    intro h
  · have := mem_le_sum h
    unfold freshSignerBase at *
    omega
  · have := mem_le_sum h
    unfold freshSignerBase at *
    omega
  · have := mem_le_sum h
    unfold freshSignerBase at *
    omega

/-- The fresh-signer quote: Phase 269 instantiated at
    the canonical fresh ids, so no signer ids are
    supplied by the operator at all. -/
def freshSignerNamespaceAnchorFloor
    (minSize : Nat)
    (anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) : Nat :=
  signerNamespaceAnchorFloor
    (freshSignerBase minSize anchorTime anchorTime₂
      anchorTime₃ lodgeTime resultTime anchored
      anchored₂ anchored₃ declared roster l)
    (freshSignerBase minSize anchorTime anchorTime₂
      anchorTime₃ lodgeTime resultTime anchored
      anchored₂ anchored₃ declared roster l + 1)
    (freshSignerBase minSize anchorTime anchorTime₂
      anchorTime₃ lodgeTime resultTime anchored
      anchored₂ anchored₃ declared roster l + 2)
    minSize anchorTime anchored anchorTime₂ anchored₂
    anchorTime₃ anchored₃ declared lodgeTime resultTime
    roster l

/-- The fresh-signer gate quotes exactly Phase 269 at
    the canonical ids — by definition — and therefore
    exactly Phase 268's stack at those ids, since the
    fresh ids are always namespace-separated. -/
theorem freshSignerNamespaceAnchorFloor_eq_score
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    freshSignerNamespaceAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime roster l
      = signerScoreSeparationAnchorFloor
          (freshSignerBase minSize anchorTime anchorTime₂
            anchorTime₃ lodgeTime resultTime anchored
            anchored₂ anchored₃ declared roster l)
          (freshSignerBase minSize anchorTime anchorTime₂
            anchorTime₃ lodgeTime resultTime anchored
            anchored₂ anchored₃ declared roster l + 1)
          (freshSignerBase minSize anchorTime anchorTime₂
            anchorTime₃ lodgeTime resultTime anchored
            anchored₂ anchored₃ declared roster l + 2)
          minSize anchorTime anchored anchorTime₂
          anchored₂ anchorTime₃ anchored₃ declared
          lodgeTime resultTime roster l := by
  unfold freshSignerNamespaceAnchorFloor
  have hsep := fresh_signers_separated minSize
    anchorTime anchorTime₂ anchorTime₃ lodgeTime
    resultTime anchored anchored₂ anchored₃ declared
    roster l
  exact signerNamespaceAnchorFloor_of_separated
    hsep.2.1 hsep.2.2.1 hsep.2.2.2

/-- And therefore never above the order-free floor. -/
theorem freshSignerNamespaceAnchorFloor_le_orderFree
    (minSize anchorTime : Nat)
    (anchored : List TaggedTrial)
    (anchorTime₂ : Nat)
    (anchored₂ : List TaggedTrial)
    (anchorTime₃ : Nat)
    (anchored₃ declared : List TaggedTrial)
    (lodgeTime resultTime : Nat)
    (roster l : List TaggedTrial) :
    freshSignerNamespaceAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime roster l
      ≤ orderFreeFloor l :=
  signerNamespaceAnchorFloor_le_orderFree _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _

/-- A positive quote certifies the canonical fresh ids
    are pairwise distinct and namespace-disjoint —
    inherited from Phase 269, and in fact true
    unconditionally by `fresh_signers_separated`. -/
theorem fresh_signers_of_pos
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (_hpos : 0 < freshSignerNamespaceAnchorFloor minSize
      anchorTime anchored anchorTime₂ anchored₂
      anchorTime₃ anchored₃ declared lodgeTime
      resultTime roster l) :
    (freshSignerBase minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l
      ≠ freshSignerBase minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l + 1
      ∧ freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l + 2
        ≠ freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l
      ∧ freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l + 2
        ≠ freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l + 1)
    ∧ freshSignerBase minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l
      ∉ certNumbers minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l
    ∧ freshSignerBase minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l + 1
      ∉ certNumbers minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l
    ∧ freshSignerBase minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l + 2
      ∉ certNumbers minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l :=
  fresh_signers_separated _ _ _ _ _ _ _ _ _ _ _ _

/-- Liveness is inherited: whenever Phase 268 at the
    fresh ids quotes exactly the order-free floor, so
    does this gate — the namespace check itself never
    blocks it. -/
theorem freshSignerNamespaceAnchorFloor_of_covered
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    (hcov : signerScoreSeparationAnchorFloor
        (freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l)
        (freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l + 1)
        (freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l + 2)
        minSize anchorTime anchored anchorTime₂ anchored₂
        anchorTime₃ anchored₃ declared lodgeTime
        resultTime roster l
      = orderFreeFloor l) :
    freshSignerNamespaceAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime roster l
      = orderFreeFloor l := by
  rw [freshSignerNamespaceAnchorFloor_eq_score]
  exact hcov

/-- A roster record missing from the report still
    collapses the quote. -/
theorem
    freshSignerNamespaceAnchorFloor_eq_zero_of_missing_report
    {minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat}
    {anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial}
    {p : TaggedTrial} (hp : p ∈ roster)
    (hmiss : p ∉ l) :
    freshSignerNamespaceAnchorFloor minSize anchorTime
        anchored anchorTime₂ anchored₂ anchorTime₃
        anchored₃ declared lodgeTime resultTime roster l
      = 0 :=
  signerNamespaceAnchorFloor_eq_zero_of_missing_report
    hp hmiss

private abbrev fsnStrongTrial : TaggedTrial :=
  (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev fsnStrongTrial₂ : TaggedTrial :=
  (3, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev fsnStrongTrial₃ : TaggedTrial :=
  (4, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
    ⟨7, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3, 4, 5, 6, 7, 8]⟩)

private abbrev fsnWeakTrial : TaggedTrial :=
  (2, ⟨⟨3, 8, 0, 8, 100, 10, 18⟩,
    ⟨2, 8, 0, 8, 100, 10, 18⟩, [1, 2, 3]⟩)

set_option maxRecDepth 16384 in
/-- Honest limits, concretely: the full three-identity
    universe at minimum 3 quotes 2 under the canonical
    fresh signers — no operator-supplied ids needed —
    and three strong identities still quote 7, so the
    deterministic fresh ids add no authenticity and
    signer independence remains outside this gate. -/
theorem fresh_signer_namespace_anchor_floor_concrete :
    freshSignerNamespaceAnchorFloor 3 0
        [fsnStrongTrial, fsnWeakTrial, fsnStrongTrial₂] 1
        [fsnWeakTrial, fsnStrongTrial, fsnStrongTrial₂] 2
        [fsnWeakTrial, fsnStrongTrial₂, fsnStrongTrial]
        [fsnStrongTrial, fsnWeakTrial, fsnStrongTrial₂]
        3 4
        [fsnStrongTrial, fsnWeakTrial, fsnStrongTrial₂]
        [fsnStrongTrial, fsnWeakTrial, fsnStrongTrial₂]
        = 2
    ∧ freshSignerNamespaceAnchorFloor 3 0
        [fsnStrongTrial, fsnStrongTrial₂, fsnStrongTrial₃]
        1
        [fsnStrongTrial₂, fsnStrongTrial, fsnStrongTrial₃]
        2
        [fsnStrongTrial₂, fsnStrongTrial₃, fsnStrongTrial]
        [fsnStrongTrial, fsnStrongTrial₂, fsnStrongTrial₃]
        3 4
        [fsnStrongTrial, fsnStrongTrial₂, fsnStrongTrial₃]
        [fsnStrongTrial, fsnStrongTrial₂, fsnStrongTrial₃]
        = 7 := by
  refine ⟨?_, ?_⟩ <;> decide

#print axioms mem_le_sum
#print axioms fresh_signers_separated
#print axioms freshSignerNamespaceAnchorFloor_eq_score
#print axioms
  freshSignerNamespaceAnchorFloor_le_orderFree
#print axioms fresh_signers_of_pos
#print axioms freshSignerNamespaceAnchorFloor_of_covered
#print axioms
  freshSignerNamespaceAnchorFloor_eq_zero_of_missing_report
#print axioms fresh_signer_namespace_anchor_floor_concrete
