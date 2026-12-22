import FreshSignerNamespaceAnchorFloorGate

/-! Phase 271: Fresh-signer block gate — Phase 270
showed three namespace-disjoint signer ids always
exist, as the canonical fresh base and its two
successors. Phase 271 generalises the count: for
every `n`, the block of `n` consecutive ids starting
at the fresh base (`freshSignerBlock`) has length
`n`, is pairwise distinct (`List.Nodup`), and is
disjoint from the whole certificate namespace
(`freshSignerBlock_disjoint`). So a committee of any
size can be assigned namespace-fresh ids with no
operator choice, and the Phase 270 triple is exactly
the `n = 3` block (`freshSignerBlock_three`).

Honest limits, proved concretely
(`fresh_signer_block_concrete`): on the empty
certificate at minimum 3 (anchors 0, 1, 2, lodged 3,
results 4) the fresh base is 14 and the 3-block is
`[14, 15, 16]`, while the 0-block is empty. The ids
are computed deterministically from the certificate
itself, so anyone can compute them — a larger block
adds no authenticity at all, and this gate does not
prove the ids belong to independent, authentic
signers, that a signer really attested to its anchor,
or that the universe is complete. Signer authenticity
and independence, signature binding, anchor
independence, authenticity and completeness, timestamp
authenticity, identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
such trial has run against one, and no lower-cost,
margin, or superiority claim is made. -/

/-- `n` consecutive ids starting at `base`. -/
def freshBlockFrom (base : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => base :: freshBlockFrom (base + 1) n

/-- Membership in a fresh block: exactly the ids in
    the half-open interval `[base, base + n)`. -/
theorem mem_freshBlockFrom {base n x : Nat} :
    x ∈ freshBlockFrom base n
      ↔ base ≤ x ∧ x < base + n := by
  induction n generalizing base with
  | zero => simp [freshBlockFrom]
  | succ n ih =>
    simp only [freshBlockFrom, List.mem_cons, ih]
    omega

/-- A fresh block of size `n` has length `n`. -/
theorem freshBlockFrom_length (base n : Nat) :
    (freshBlockFrom base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [freshBlockFrom, List.length_cons, ih]

/-- A fresh block is pairwise distinct: no id is
    assigned to two committee seats. -/
theorem freshBlockFrom_nodup (base n : Nat) :
    (freshBlockFrom base n).Nodup := by
  induction n generalizing base with
  | zero => simp [freshBlockFrom]
  | succ n ih =>
    rw [freshBlockFrom, List.nodup_cons]
    refine ⟨?_, ih (base + 1)⟩
    rw [mem_freshBlockFrom]
    omega

/-- Every id in a fresh block is at least the base. -/
theorem freshBlockFrom_ge {base n x : Nat}
    (h : x ∈ freshBlockFrom base n) : base ≤ x :=
  (mem_freshBlockFrom.mp h).1

/-- The canonical fresh-signer block of size `n` for a
    certificate: `n` consecutive ids from the Phase 270
    fresh base. -/
def freshSignerBlock (n : Nat)
    (minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat)
    (anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial) : List Nat :=
  freshBlockFrom
    (freshSignerBase minSize anchorTime anchorTime₂
      anchorTime₃ lodgeTime resultTime anchored
      anchored₂ anchored₃ declared roster l) n

/-- The block has exactly the requested size. -/
theorem freshSignerBlock_length (n : Nat)
    (minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat)
    (anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial) :
    (freshSignerBlock n minSize anchorTime anchorTime₂
      anchorTime₃ lodgeTime resultTime anchored
      anchored₂ anchored₃ declared roster l).length
      = n :=
  freshBlockFrom_length _ _

/-- The block is pairwise distinct, for every size. -/
theorem freshSignerBlock_nodup (n : Nat)
    (minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat)
    (anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial) :
    (freshSignerBlock n minSize anchorTime anchorTime₂
      anchorTime₃ lodgeTime resultTime anchored
      anchored₂ anchored₃ declared roster l).Nodup :=
  freshBlockFrom_nodup _ _

/-- The capstone: no id in the fresh block, of any
    size, lies in the certificate namespace. Phase 270
    is the `n = 3` case; committees of every size are
    never blocked by the namespace check. -/
theorem freshSignerBlock_disjoint (n : Nat)
    (minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat)
    (anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial) :
    ∀ x ∈ freshSignerBlock n minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l,
      x ∉ certNumbers minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l := by
  intro x hx hmem
  have hge : freshSignerBase minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      ≤ x := freshBlockFrom_ge hx
  have hle := mem_le_sum hmem
  unfold freshSignerBase at hge
  omega

/-- The Phase 270 triple is exactly the 3-block, so
    the earlier gate's ids are the first three seats
    of every larger committee. -/
theorem freshSignerBlock_three
    (minSize anchorTime anchorTime₂ anchorTime₃
      lodgeTime resultTime : Nat)
    (anchored anchored₂ anchored₃ declared roster l :
      List TaggedTrial) :
    freshSignerBlock 3 minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l
      = [freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l,
        freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l + 1,
        freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l + 2] := by
  unfold freshSignerBlock freshBlockFrom
  congr 1

/-- Honest limits, concretely: the empty certificate
    at minimum 3 has fresh base 14, its 3-block is
    `[14, 15, 16]`, its 0-block is empty, and even a
    100-block stays namespace-disjoint — size adds
    seats, not authenticity, since anyone can compute
    these ids from the certificate. -/
theorem fresh_signer_block_concrete :
    freshSignerBase 3 0 1 2 3 4 [] [] [] [] [] [] = 14
    ∧ freshSignerBlock 3 3 0 1 2 3 4 [] [] [] [] [] []
        = [14, 15, 16]
    ∧ freshSignerBlock 0 3 0 1 2 3 4 [] [] [] [] [] []
        = []
    ∧ (freshSignerBlock 100 3 0 1 2 3 4 [] [] [] [] []
        []).length = 100
    ∧ ∀ x ∈ freshSignerBlock 100 3 0 1 2 3 4 [] [] []
        [] [] [],
      x ∉ certNumbers 3 0 1 2 3 4 [] [] [] [] [] [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact freshSignerBlock_disjoint 100 3 0 1 2 3 4
    [] [] [] [] [] []

#print axioms mem_freshBlockFrom
#print axioms freshBlockFrom_length
#print axioms freshBlockFrom_nodup
#print axioms freshBlockFrom_ge
#print axioms freshSignerBlock_length
#print axioms freshSignerBlock_nodup
#print axioms freshSignerBlock_disjoint
#print axioms freshSignerBlock_three
#print axioms fresh_signer_block_concrete
