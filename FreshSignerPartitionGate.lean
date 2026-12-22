import FreshSignerBlockGate

/-! Phase 272: Fresh-signer partition gate — Phase 271
gave one namespace-fresh committee of any size.
Phase 272 splits it: a block of `m + n` fresh ids is
exactly a first committee of `m` ids followed by a
second committee of `n` ids starting where the first
ends (`freshSignerBlock_split`), the two committees
share no id (`freshSignerSecondBlock_disjoint_first`),
and the second committee is itself namespace-disjoint,
pairwise distinct, and of the requested size. So two
roles (e.g. signers and auditors) can be seated from
one certificate with no id serving both, and smaller
committees nest inside larger ones
(`freshSignerBlock_subset_of_le`).

Honest limits, proved concretely
(`fresh_signer_partition_concrete`): on the empty
certificate at minimum 3 the 5-block splits as
`[14, 15] ++ [16, 17, 18]`. The ids are computed
deterministically from the certificate itself, so
anyone can compute both committees — disjoint ids are
separation of seats, not separation of people, and
this gate does not prove the ids belong to
independent, authentic signers, that a signer really
attested to its anchor, or that the universe is
complete. Signer authenticity and independence,
signature binding, anchor independence, authenticity
and completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth, sealed
tasks, honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority claim
is made. -/

/-- A fresh block splits at any point: the first `m`
    ids, then the next `n` ids starting at `base + m`. -/
theorem freshBlockFrom_append (base m n : Nat) :
    freshBlockFrom base (m + n)
      = freshBlockFrom base m
        ++ freshBlockFrom (base + m) n := by
  induction m generalizing base with
  | zero => simp [freshBlockFrom]
  | succ m ih =>
    have h1 : m + 1 + n = (m + n) + 1 := by omega
    have h2 : base + (m + 1) = (base + 1) + m := by omega
    rw [h1, h2]
    simp only [freshBlockFrom, List.cons_append]
    rw [ih (base + 1)]

/-- Consecutive fresh blocks share no id: every id of
    the first lies below the start of the second. -/
theorem freshBlockFrom_consecutive_disjoint
    (base m n : Nat) :
    ∀ x ∈ freshBlockFrom base m,
      x ∉ freshBlockFrom (base + m) n := by
  intro x hx hx2
  have h1 := mem_freshBlockFrom.mp hx
  have h2 := mem_freshBlockFrom.mp hx2
  omega

variable (minSize anchorTime anchorTime₂ anchorTime₃
  lodgeTime resultTime : Nat)
  (anchored anchored₂ anchored₃ declared roster l :
    List TaggedTrial)

/-- Membership in a fresh-signer block, as an interval
    above the canonical fresh base. -/
theorem mem_freshSignerBlock {n x : Nat} :
    x ∈ freshSignerBlock n minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l
      ↔ freshSignerBase minSize anchorTime anchorTime₂
          anchorTime₃ lodgeTime resultTime anchored
          anchored₂ anchored₃ declared roster l ≤ x
        ∧ x < freshSignerBase minSize anchorTime
            anchorTime₂ anchorTime₃ lodgeTime resultTime
            anchored anchored₂ anchored₃ declared
            roster l + n :=
  mem_freshBlockFrom

/-- Smaller fresh committees nest inside larger ones:
    growing a committee never evicts a seated id. -/
theorem freshSignerBlock_subset_of_le {m n : Nat}
    (h : m ≤ n) :
    ∀ x ∈ freshSignerBlock m minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l,
      x ∈ freshSignerBlock n minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l := by
  intro x hx
  rw [mem_freshSignerBlock] at hx ⊢
  omega

/-- The second committee: `n` fresh ids starting
    immediately after a first committee of `m`. -/
def freshSignerSecondBlock (m n : Nat) : List Nat :=
  freshBlockFrom
    (freshSignerBase minSize anchorTime anchorTime₂
      anchorTime₃ lodgeTime resultTime anchored
      anchored₂ anchored₃ declared roster l + m) n

/-- The capstone split: one block of `m + n` fresh ids
    is the first committee followed by the second. -/
theorem freshSignerBlock_split (m n : Nat) :
    freshSignerBlock (m + n) minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
      = freshSignerBlock m minSize anchorTime
          anchorTime₂ anchorTime₃ lodgeTime resultTime
          anchored anchored₂ anchored₃ declared roster l
        ++ freshSignerSecondBlock minSize anchorTime
            anchorTime₂ anchorTime₃ lodgeTime resultTime
            anchored anchored₂ anchored₃ declared
            roster l m n :=
  freshBlockFrom_append _ _ _

/-- No id serves in both committees. -/
theorem freshSignerSecondBlock_disjoint_first
    (m n : Nat) :
    ∀ x ∈ freshSignerBlock m minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l,
      x ∉ freshSignerSecondBlock minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        m n :=
  freshBlockFrom_consecutive_disjoint _ _ _

/-- The second committee has exactly the requested
    size and is pairwise distinct. -/
theorem freshSignerSecondBlock_length_nodup
    (m n : Nat) :
    (freshSignerSecondBlock minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        m n).length = n
    ∧ (freshSignerSecondBlock minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        m n).Nodup :=
  ⟨freshBlockFrom_length _ _, freshBlockFrom_nodup _ _⟩

/-- The second committee is namespace-disjoint too:
    shifting past the first committee only moves ids
    further above every certificate number. -/
theorem freshSignerSecondBlock_disjoint_namespace
    (m n : Nat) :
    ∀ x ∈ freshSignerSecondBlock minSize anchorTime
        anchorTime₂ anchorTime₃ lodgeTime resultTime
        anchored anchored₂ anchored₃ declared roster l
        m n,
      x ∉ certNumbers minSize anchorTime anchorTime₂
        anchorTime₃ lodgeTime resultTime anchored
        anchored₂ anchored₃ declared roster l := by
  intro x hx hmem
  have hge := freshBlockFrom_ge hx
  have hle := mem_le_sum hmem
  unfold freshSignerBase at hge
  omega

/-- Honest limits, concretely: on the empty
    certificate at minimum 3 the 5-block splits as
    `[14, 15] ++ [16, 17, 18]`, the committees share
    no id, and the second stays namespace-disjoint —
    but anyone can compute both lists from the
    certificate, so this is separation of seats, not
    of people. -/
theorem fresh_signer_partition_concrete :
    freshSignerBlock 5 3 0 1 2 3 4 [] [] [] [] [] []
      = [14, 15, 16, 17, 18]
    ∧ freshSignerSecondBlock 3 0 1 2 3 4 [] [] [] []
        [] [] 2 3 = [16, 17, 18]
    ∧ (∀ x ∈ freshSignerBlock 2 3 0 1 2 3 4 [] [] []
          [] [] [],
        x ∉ freshSignerSecondBlock 3 0 1 2 3 4 [] [] []
          [] [] [] 2 3)
    ∧ ∀ x ∈ freshSignerSecondBlock 3 0 1 2 3 4 [] []
          [] [] [] [] 2 3,
        x ∉ certNumbers 3 0 1 2 3 4 [] [] [] [] [] [] := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact freshSignerSecondBlock_disjoint_first
      3 0 1 2 3 4 [] [] [] [] [] [] 2 3
  · exact freshSignerSecondBlock_disjoint_namespace
      3 0 1 2 3 4 [] [] [] [] [] [] 2 3

#print axioms freshBlockFrom_append
#print axioms freshBlockFrom_consecutive_disjoint
#print axioms mem_freshSignerBlock
#print axioms freshSignerBlock_subset_of_le
#print axioms freshSignerBlock_split
#print axioms freshSignerSecondBlock_disjoint_first
#print axioms freshSignerSecondBlock_length_nodup
#print axioms freshSignerSecondBlock_disjoint_namespace
#print axioms fresh_signer_partition_concrete
