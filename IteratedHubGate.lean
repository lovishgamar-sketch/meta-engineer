import HubCompositionGate

/-! Phase 157: Iterated-hub gate — a family of
families in one fibre has one joint hub, empty
pieces included, and none exists across fibres.

Phase 156 composed two families. This phase
iterates composition to any list of families:
given a list of families whose flattened member
list is nonempty and pairwise agrees on
(roster, base, hash), one joint hub overlaps
every member of every family, and its record is
exactly the concatenation of the families' union
records (`iterated_family_hub`) — grouping
members into subfamilies first and merging hubs
afterwards loses and invents nothing. Unlike
Phase 156, individual families may be empty:
only the flattened total must be nonempty
(`iterated_hub_empty_piece`), so a partition
with an empty piece still composes. The
characterisation is exact
(`iterated_family_hub_iff`): a joint hub
overlapping every member exists iff all members
across all families pairwise agree. Across
fibres there is no rescue at any grouping level:
if a member of one family disagrees on the
triple with a member of another, no presentation
overlaps every member of every family
(`cross_family_no_iterated_hub`). Concretely
(`iterated_hub_concrete`), the disjoint party-1
and party-2 presentations of Phase 148, grouped
as `[[p], [], [q]]`, admit a joint hub whose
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
frontier baseline, and all Phase 130-156 TCB
remain benchmark TCB. `wideHash` is still a
toy polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or
superiority claim is made.
-/

/-- Membership in the flattened family list is
    membership in some family. -/
theorem mem_flatten_families
    {families : List (List QuorumPresentation)}
    {q : QuorumPresentation} :
    q ∈ families.flatten
      ↔ ∃ fam ∈ families, q ∈ fam := by
  induction families with
  | nil => simp
  | cons fam rest ih =>
      simp only [List.flatten_cons, List.mem_append,
        List.mem_cons]
      constructor
      · rintro (h | h)
        · exact ⟨fam, Or.inl rfl, h⟩
        · obtain ⟨g, hg, hq⟩ := ih.mp h
          exact ⟨g, Or.inr hg, hq⟩
      · rintro ⟨g, rfl | hg, hq⟩
        · exact Or.inl hq
        · exact Or.inr (ih.mpr ⟨g, hg, hq⟩)

/-- The flattened union record is the
    concatenation of the families' union
    records: grouping first loses nothing. -/
theorem flatMap_flatten_families
    (families : List (List QuorumPresentation)) :
    families.flatten.flatMap (fun q => q.record)
      = families.flatMap
          (fun fam =>
            fam.flatMap (fun q => q.record)) := by
  induction families with
  | nil => simp
  | cons fam rest ih =>
      simp [List.flatten_cons, List.flatMap_append,
        ih]

/-- Headline iteration: any list of families
    whose flattened members are nonempty and
    pairwise agree on roster, base and hash
    admits one joint hub overlapping every
    member of every family, whose record is
    exactly the concatenation of the families'
    union records. Individual families may be
    empty; only the total must be nonempty. -/
theorem iterated_family_hub
    {families : List (List QuorumPresentation)}
    (hne : families.flatten ≠ [])
    (hsame : ∀ p ∈ families.flatten,
      ∀ q ∈ families.flatten,
        p.roster = q.roster
        ∧ p.committedBase = q.committedBase
        ∧ p.committedHash = q.committedHash) :
    ∃ joint : QuorumPresentation,
      (∀ fam ∈ families, ∀ q ∈ fam,
        presentationsOverlap q joint)
      ∧ joint.record
        = families.flatMap
            (fun fam =>
              fam.flatMap (fun q => q.record)) := by
  obtain ⟨joint, hover, hrec, -⟩ :=
    finite_family_hub hne hsame
  refine ⟨joint, fun fam hfam q hq =>
    hover q (mem_flatten_families.mpr
      ⟨fam, hfam, hq⟩), ?_⟩
  rw [hrec, flatMap_flatten_families]

/-- Converse: a joint hub overlapping every
    member of every family pins all members
    across all families to one triple. -/
theorem iterated_hub_pairwise_eq
    {families : List (List QuorumPresentation)}
    {joint : QuorumPresentation}
    (hover : ∀ fam ∈ families, ∀ q ∈ fam,
      presentationsOverlap q joint) :
    ∀ p ∈ families.flatten,
      ∀ q ∈ families.flatten,
        p.roster = q.roster
        ∧ p.committedBase = q.committedBase
        ∧ p.committedHash = q.committedHash := by
  apply common_hub_pairwise_eq
  intro q hq
  obtain ⟨fam, hfam, hq'⟩ :=
    mem_flatten_families.mp hq
  exact hover fam hfam q hq'

/-- The characterisation is exact at every
    grouping level: a joint hub overlapping
    every member of every family exists iff
    all members across all families pairwise
    agree on roster, base and hash. -/
theorem iterated_family_hub_iff
    {families : List (List QuorumPresentation)}
    (hne : families.flatten ≠ []) :
    (∃ joint : QuorumPresentation,
      ∀ fam ∈ families, ∀ q ∈ fam,
        presentationsOverlap q joint)
    ↔ ∀ p ∈ families.flatten,
        ∀ q ∈ families.flatten,
          p.roster = q.roster
          ∧ p.committedBase = q.committedBase
          ∧ p.committedHash = q.committedHash :=
  ⟨fun ⟨_joint, hover⟩ =>
     iterated_hub_pairwise_eq hover,
   fun hsame => by
     obtain ⟨joint, hover, -⟩ :=
       iterated_family_hub hne hsame
     exact ⟨joint, hover⟩⟩

/-- Empty pieces do not break composition: a
    partition containing an empty family still
    admits the joint hub, with the same record
    as without the empty piece. -/
theorem iterated_hub_empty_piece
    {families : List (List QuorumPresentation)}
    (hne : families.flatten ≠ [])
    (hsame : ∀ p ∈ families.flatten,
      ∀ q ∈ families.flatten,
        p.roster = q.roster
        ∧ p.committedBase = q.committedBase
        ∧ p.committedHash = q.committedHash) :
    ∃ joint : QuorumPresentation,
      (∀ fam ∈ [] :: families, ∀ q ∈ fam,
        presentationsOverlap q joint)
      ∧ joint.record
        = families.flatMap
            (fun fam =>
              fam.flatMap (fun q => q.record)) := by
  obtain ⟨joint, hover, hrec⟩ :=
    iterated_family_hub hne hsame
  refine ⟨joint, fun fam hfam q hq => ?_, hrec⟩
  simp only [List.mem_cons] at hfam
  rcases hfam with rfl | hfam
  · simp at hq
  · exact hover fam hfam q hq

/-- Adversarial boundary: if a member of one
    family disagrees on the triple with a
    member of another, no presentation
    overlaps every member of every family —
    regrouping cannot rescue cross-fibre
    composition. -/
theorem cross_family_no_iterated_hub
    {families : List (List QuorumPresentation)}
    {A B : List QuorumPresentation}
    {a b : QuorumPresentation}
    (hA : A ∈ families) (hB : B ∈ families)
    (ha : a ∈ A) (hb : b ∈ B)
    (hne : ¬ (a.roster = b.roster
      ∧ a.committedBase = b.committedBase
      ∧ a.committedHash = b.committedHash)) :
    ¬ ∃ joint : QuorumPresentation,
      ∀ fam ∈ families, ∀ q ∈ fam,
        presentationsOverlap q joint :=
  fun ⟨_joint, hover⟩ =>
    hne (iterated_hub_pairwise_eq hover a
      (mem_flatten_families.mpr ⟨A, hA, ha⟩) b
      (mem_flatten_families.mpr ⟨B, hB, hb⟩))

/-- Concretely: the disjoint party-1 and
    party-2 presentations of Phase 148, grouped
    as `[[p], [], [q]]` with an empty piece,
    admit a joint hub overlapping both, whose
    record is exactly the two lodgements. -/
theorem iterated_hub_concrete :
    ∃ p q joint : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ q.record = [(2, 0, 100, 70203)]
      ∧ ¬ presentationsOverlap p q
      ∧ presentationsOverlap p joint
      ∧ presentationsOverlap q joint
      ∧ joint.record
        = [(1, 0, 100, 70203),
           (2, 0, 100, 70203)] := by
  obtain ⟨p, q, hp, hq, hno, hlink, -⟩ :=
    linked_concrete
  have htriple := linked_eq hlink
  have hsame : ∀ a ∈ ([[p], [], [q]] :
        List (List QuorumPresentation)).flatten,
      ∀ b ∈ ([[p], [], [q]] :
        List (List QuorumPresentation)).flatten,
        a.roster = b.roster
        ∧ a.committedBase = b.committedBase
        ∧ a.committedHash = b.committedHash := by
    intro a ha b hb
    simp at ha hb
    rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact htriple
    · exact
        ⟨htriple.1.symm, htriple.2.1.symm,
         htriple.2.2.symm⟩
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨joint, hover, hrec⟩ :=
    iterated_family_hub (by simp) hsame
  refine ⟨p, q, joint, hp, hq, hno,
    hover [p] (by simp) p (by simp),
    hover [q] (by simp) q (by simp), ?_⟩
  rw [hrec]
  simp [hp, hq]
