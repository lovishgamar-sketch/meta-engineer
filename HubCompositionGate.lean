import FiniteHubGate

/-! Phase 156: Hub-composition gate — hubs of
subfamilies and of separate families compose
into one joint hub exactly inside one fibre.

Phase 155 gave every nonempty family pairwise
agreeing on (roster, base, hash) a single hub
carrying the union record. This phase proves
hubs compose. A hub whose record contains
another presentation's whole nonempty record
overlaps it (`overlap_of_record_subset`), so
the hub of a family overlaps the hub of any
nonempty subfamily (`subfamily_hub_overlap`):
refining or coarsening the family never breaks
the pin. Two families in one fibre admit a
joint hub for their concatenation whose record
is exactly the two union records appended, and
that joint hub overlaps each family's own hub
(`two_family_joint_hub`) — separately computed
hubs can always be merged after the fact, with
no record lost or invented. The boundary is
exact: if any member of one family disagrees
on the triple with any member of the other,
no presentation overlaps every member of both
(`cross_fibre_no_joint_hub`), and the two
families' own hubs admit no common hub either
(`cross_fibre_hubs_no_common_hub`). Composition
is possible precisely inside one fibre of
Phase 154, never across fibres. Concretely
(`joint_hub_concrete`), the disjoint party-1
and party-2 presentations of Phase 148, taken
as singleton families, admit a joint hub whose
record is exactly the two lodgements.

Honest scope: every hub here is a constructed
presentation, not evidence that any real party
ever presented a union or joint record; that
every lodgement really was lodged at that tick
with a party the experimenter does not control,
that no further commitment was lodged
off-record, that relay intermediaries are
really independent parties rather than one
party presenting repeatedly, a real
uncontrolled clock, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-155 TCB
remain benchmark TCB. `wideHash` is still a
toy polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or
superiority claim is made.
-/

/-- A presentation whose record contains another
    presentation's whole nonempty record
    overlaps it: containment is a pin. -/
theorem overlap_of_record_subset
    {p q : QuorumPresentation}
    (hne : p.record ≠ [])
    (hsub : ∀ c ∈ p.record, c ∈ q.record) :
    presentationsOverlap p q := by
  obtain ⟨c, hc⟩ :=
    List.exists_mem_of_ne_nil _ hne
  exact ⟨c, hc, hsub c hc⟩

/-- Every lodgement in a subfamily's union
    record lies in the whole family's union
    record. -/
theorem mem_flatMap_of_subset
    {sub family : List QuorumPresentation}
    (hsub : ∀ q ∈ sub, q ∈ family)
    {c : Nat × Nat × Nat × Nat}
    (hc : c ∈ sub.flatMap (fun q => q.record)) :
    c ∈ family.flatMap (fun q => q.record) := by
  obtain ⟨q, hq, hcq⟩ := List.mem_flatMap.mp hc
  exact List.mem_flatMap.mpr ⟨q, hsub q hq, hcq⟩

/-- The hub of a family overlaps the hub of any
    nonempty subfamily: coarsening the family
    keeps the pin, since the subfamily union
    record sits inside the family union record
    and is nonempty. -/
theorem subfamily_hub_overlap
    {sub family : List QuorumPresentation}
    {hsubHub hfamHub : QuorumPresentation}
    (hne : sub ≠ [])
    (hsub : ∀ q ∈ sub, q ∈ family)
    (hsubRec : hsubHub.record
      = sub.flatMap (fun q => q.record))
    (hfamRec : hfamHub.record
      = family.flatMap (fun q => q.record)) :
    presentationsOverlap hsubHub hfamHub := by
  apply overlap_of_record_subset _ (fun c hc => ?_)
  · rw [hsubRec]
    intro hnil
    obtain ⟨q, hq⟩ :=
      List.exists_mem_of_ne_nil _ hne
    obtain ⟨c, hc⟩ :=
      List.exists_mem_of_ne_nil _
        q.verdict.2.1
    have hmem : c ∈ sub.flatMap
        (fun q => q.record) :=
      List.mem_flatMap.mpr ⟨q, hq, hc⟩
    rw [hnil] at hmem
    simp at hmem
  · rw [hsubRec] at hc
    rw [hfamRec]
    exact mem_flatMap_of_subset hsub hc

/-- Pairwise agreement on each of two families
    plus agreement across them is pairwise
    agreement on the concatenation. -/
theorem pairwise_eq_append
    {A B : List QuorumPresentation}
    (hA : ∀ p ∈ A, ∀ q ∈ A,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)
    (hB : ∀ p ∈ B, ∀ q ∈ B,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)
    (hcross : ∀ p ∈ A, ∀ q ∈ B,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash) :
    ∀ p ∈ A ++ B, ∀ q ∈ A ++ B,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash := by
  intro p hp q hq
  rw [List.mem_append] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hA p hp q hq
  · exact hcross p hp q hq
  · have h := hcross q hq p hp
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · exact hB p hp q hq

/-- Headline composition: two nonempty families
    in one fibre admit a joint hub overlapping
    every member of both, whose record is
    exactly the two union records appended, and
    which overlaps each family's own hub.
    Separately computed hubs merge after the
    fact with no record lost or invented. -/
theorem two_family_joint_hub
    {A B : List QuorumPresentation}
    (hneA : A ≠ []) (hneB : B ≠ [])
    (hA : ∀ p ∈ A, ∀ q ∈ A,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)
    (hB : ∀ p ∈ B, ∀ q ∈ B,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash)
    (hcross : ∀ p ∈ A, ∀ q ∈ B,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash) :
    ∃ hubA hubB joint : QuorumPresentation,
      (∀ q ∈ A, presentationsOverlap q hubA)
      ∧ (∀ q ∈ B, presentationsOverlap q hubB)
      ∧ (∀ q ∈ A ++ B,
          presentationsOverlap q joint)
      ∧ joint.record
        = A.flatMap (fun q => q.record)
          ++ B.flatMap (fun q => q.record)
      ∧ presentationsOverlap hubA joint
      ∧ presentationsOverlap hubB joint := by
  obtain ⟨hubA, hoverA, hrecA, -⟩ :=
    finite_family_hub hneA hA
  obtain ⟨hubB, hoverB, hrecB, -⟩ :=
    finite_family_hub hneB hB
  obtain ⟨joint, hoverJ, hrecJ, -⟩ :=
    finite_family_hub
      (fun h => hneA (by
        have h' : A = [] ∧ B = [] := by
          simpa using congrArg List.length h
        exact h'.1))
      (pairwise_eq_append hA hB hcross)
  refine ⟨hubA, hubB, joint, hoverA, hoverB,
    hoverJ, ?_, ?_, ?_⟩
  · rw [hrecJ, List.flatMap_append]
  · exact subfamily_hub_overlap hneA
      (fun q hq => List.mem_append_left B hq)
      hrecA (by rw [hrecJ])
  · exact subfamily_hub_overlap hneB
      (fun q hq => List.mem_append_right A hq)
      hrecB (by rw [hrecJ])

/-- Adversarial boundary: if one member of each
    family disagree on the triple, no
    presentation overlaps every member of both
    families — there is no joint hub across
    fibres, however the records are arranged. -/
theorem cross_fibre_no_joint_hub
    {A B : List QuorumPresentation}
    {a b : QuorumPresentation}
    (ha : a ∈ A) (hb : b ∈ B)
    (hne : ¬ (a.roster = b.roster
      ∧ a.committedBase = b.committedBase
      ∧ a.committedHash = b.committedHash)) :
    ¬ ∃ joint : QuorumPresentation,
      ∀ q ∈ A ++ B,
        presentationsOverlap q joint :=
  fun ⟨_joint, hover⟩ =>
    hne (common_hub_pairwise_eq hover a
      (List.mem_append_left B ha) b
      (List.mem_append_right A hb))

/-- Adversarial boundary, hub level: across
    fibres the two families' own hubs admit no
    common hub either — merging cannot be
    rescued one level up. -/
theorem cross_fibre_hubs_no_common_hub
    {A B : List QuorumPresentation}
    {hubA hubB : QuorumPresentation}
    {a b : QuorumPresentation}
    (ha : a ∈ A) (hb : b ∈ B)
    (hoverA : ∀ q ∈ A,
      presentationsOverlap q hubA)
    (hoverB : ∀ q ∈ B,
      presentationsOverlap q hubB)
    (hne : ¬ (a.roster = b.roster
      ∧ a.committedBase = b.committedBase
      ∧ a.committedHash = b.committedHash)) :
    ¬ ∃ joint : QuorumPresentation,
      presentationsOverlap hubA joint
      ∧ presentationsOverlap hubB joint := by
  rintro ⟨joint, hjA, hjB⟩
  apply hne
  have e1 := overlap_eq (hoverA a ha)
  have e2 := overlap_eq hjA
  have e3 := overlap_eq hjB
  have e4 := overlap_eq (hoverB b hb)
  exact
    ⟨e1.1.trans (e2.1.trans
        (e3.1.symm.trans e4.1.symm)),
     e1.2.1.trans (e2.2.1.trans
        (e3.2.1.symm.trans e4.2.1.symm)),
     e1.2.2.trans (e2.2.2.trans
        (e3.2.2.symm.trans e4.2.2.symm))⟩

/-- Concretely: the disjoint party-1 and party-2
    presentations of Phase 148, taken as
    singleton families, admit a joint hub
    overlapping both singleton hubs, whose
    record is exactly the two lodgements. -/
theorem joint_hub_concrete :
    ∃ p q hubP hubQ joint : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ q.record = [(2, 0, 100, 70203)]
      ∧ ¬ presentationsOverlap p q
      ∧ presentationsOverlap hubP joint
      ∧ presentationsOverlap hubQ joint
      ∧ joint.record
        = [(1, 0, 100, 70203),
           (2, 0, 100, 70203)] := by
  obtain ⟨p, q, hp, hq, hno, hlink, -⟩ :=
    linked_concrete
  have htriple := linked_eq hlink
  have hself : ∀ r : QuorumPresentation,
      ∀ x ∈ [r], ∀ y ∈ [r],
        x.roster = y.roster
        ∧ x.committedBase = y.committedBase
        ∧ x.committedHash = y.committedHash := by
    intro r x hx y hy
    simp at hx hy
    subst hx; subst hy
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hubP, hubQ, joint, -, -, -, hrec,
      hovP, hovQ⟩ :=
    two_family_joint_hub (A := [p]) (B := [q])
      (by simp) (by simp) (hself p) (hself q)
      (fun x hx y hy => by
        simp at hx hy
        subst hx; subst hy
        exact htriple)
  refine ⟨p, q, hubP, hubQ, joint, hp, hq, hno,
    hovP, hovQ, ?_⟩
  rw [hrec]
  simp [hp, hq]
