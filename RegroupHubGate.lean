import IteratedHubGate

/-! Phase 158: Regrouping-hub gate — how members
are grouped or ordered cannot change what the
joint hub carries, only the order it carries it
in.

Phase 157 composed any list of families into one
joint hub whose record is the concatenation of
the families' union records. This phase pins
down that the grouping is presentational, not
substantive: permuting the flattened member list
permutes the union record and nothing else
(`perm_flatMap_record`), so any two groupings of
the same members — same flattened list up to
permutation — admit joint hubs whose records are
permutations of each other, with equal length and
equal count of every lodgement
(`regroup_hub_perm`). The hub record's length is
exactly the sum of the member record lengths
(`hub_record_length`): no lodgement is dropped,
duplicated or invented by composition, and every
member's whole record fits inside the hub
(`member_length_le_hub`). Regrouping also cannot
manufacture agreement: if two members disagree
on the triple, no regrouping of the same members
admits a hub (`regroup_no_rescue`). Concretely
(`regroup_hub_concrete`), the disjoint party-1
and party-2 presentations grouped as `[[p],[q]]`
and as `[[q],[p]]` admit hubs carrying exactly
the two lodgements in opposite orders.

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
frontier baseline, and all Phase 130-157 TCB
remain benchmark TCB. `wideHash` is still a
toy polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or
superiority claim is made.
-/

/-- Permuting members permutes the union record
    and nothing else: composition neither drops,
    duplicates nor invents a lodgement when the
    member order changes. -/
theorem perm_flatMap_record
    {l l' : List QuorumPresentation}
    (h : List.Perm l l') :
    List.Perm (l.flatMap (fun q => q.record))
      (l'.flatMap (fun q => q.record)) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
      simp only [List.flatMap_cons]
      exact List.Perm.append (List.Perm.refl _)
        ih
  | swap x y l =>
      simp only [List.flatMap_cons]
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append
        List.perm_append_comm
        (List.Perm.refl _)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The union record's length is exactly the sum
    of the member record lengths. -/
theorem flatMap_record_length
    (l : List QuorumPresentation) :
    (l.flatMap (fun q => q.record)).length
      = (l.map (fun q => q.record.length)).sum :=
  List.length_flatMap

/-- Headline regrouping invariance: two groupings
    of the same members (flattened lists equal up
    to permutation), each internally agreeing on
    the triple, admit joint hubs overlapping
    every member of their grouping whose records
    are permutations of each other — hence equal
    length and equal count of every lodgement.
    Grouping changes order, never content. -/
theorem regroup_hub_perm
    {families families' :
      List (List QuorumPresentation)}
    (hne : families.flatten ≠ [])
    (hne' : families'.flatten ≠ [])
    (hsame : ∀ p ∈ families.flatten,
      ∀ q ∈ families.flatten,
        p.roster = q.roster
        ∧ p.committedBase = q.committedBase
        ∧ p.committedHash = q.committedHash)
    (hsame' : ∀ p ∈ families'.flatten,
      ∀ q ∈ families'.flatten,
        p.roster = q.roster
        ∧ p.committedBase = q.committedBase
        ∧ p.committedHash = q.committedHash)
    (hperm : List.Perm families.flatten
      families'.flatten) :
    ∃ joint joint' : QuorumPresentation,
      (∀ fam ∈ families, ∀ q ∈ fam,
        presentationsOverlap q joint)
      ∧ (∀ fam ∈ families', ∀ q ∈ fam,
        presentationsOverlap q joint')
      ∧ List.Perm joint.record joint'.record
      ∧ joint.record.length
        = joint'.record.length
      ∧ ∀ c, List.count c joint.record
          = List.count c joint'.record := by
  obtain ⟨joint, hover, hrec⟩ :=
    iterated_family_hub hne hsame
  obtain ⟨joint', hover', hrec'⟩ :=
    iterated_family_hub hne' hsame'
  have hpermr : List.Perm joint.record
      joint'.record := by
    rw [hrec, hrec', ← flatMap_flatten_families,
      ← flatMap_flatten_families]
    exact perm_flatMap_record hperm
  exact ⟨joint, joint', hover, hover', hpermr,
    hpermr.length_eq,
    fun c => hpermr.count_eq c⟩

/-- Exact accounting: the joint hub's record
    length is the sum of all member record
    lengths across all families — composition
    drops, duplicates and invents nothing. -/
theorem hub_record_length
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
      ∧ joint.record.length
        = (families.flatten.map
            (fun q => q.record.length)).sum := by
  obtain ⟨joint, hover, hrec⟩ :=
    iterated_family_hub hne hsame
  refine ⟨joint, hover, ?_⟩
  rw [hrec, ← flatMap_flatten_families]
  exact flatMap_record_length _

/-- A member's whole record fits inside the hub:
    no member contributes more lodgements than
    the hub carries in total. -/
theorem member_length_le_hub
    {families : List (List QuorumPresentation)}
    {joint : QuorumPresentation}
    (hrec : joint.record
      = families.flatMap
          (fun fam =>
            fam.flatMap (fun q => q.record)))
    {q : QuorumPresentation}
    (hq : q ∈ families.flatten) :
    q.record.length ≤ joint.record.length := by
  rw [hrec, ← flatMap_flatten_families,
    flatMap_record_length]
  have hle : ∀ (l : List QuorumPresentation),
      q ∈ l →
      q.record.length
        ≤ (l.map (fun r => r.record.length)).sum := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons x xs ih =>
        intro h
        simp only [List.map_cons, List.sum_cons]
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · omega
        · have := ih h
          omega
  exact hle _ hq

/-- Regrouping cannot manufacture agreement: if
    two members of a grouping disagree on the
    triple, every regrouping of the same members
    (flattened list a permutation) also admits
    no joint hub. -/
theorem regroup_no_rescue
    {families families' :
      List (List QuorumPresentation)}
    {a b : QuorumPresentation}
    (ha : a ∈ families.flatten)
    (hb : b ∈ families.flatten)
    (hne : ¬ (a.roster = b.roster
      ∧ a.committedBase = b.committedBase
      ∧ a.committedHash = b.committedHash))
    (hperm : List.Perm families.flatten
      families'.flatten) :
    ¬ ∃ joint : QuorumPresentation,
      ∀ fam ∈ families', ∀ q ∈ fam,
        presentationsOverlap q joint := by
  intro ⟨joint, hover⟩
  apply hne
  have hpair := iterated_hub_pairwise_eq hover
  exact hpair a (hperm.subset ha) b
    (hperm.subset hb)

/-- Concretely: the disjoint party-1 and party-2
    presentations grouped as `[[p],[q]]` and as
    `[[q],[p]]` admit hubs carrying exactly the
    two lodgements, in opposite orders, each of
    length two. -/
theorem regroup_hub_concrete :
    ∃ p q joint joint' : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ q.record = [(2, 0, 100, 70203)]
      ∧ ¬ presentationsOverlap p q
      ∧ presentationsOverlap p joint
      ∧ presentationsOverlap q joint
      ∧ presentationsOverlap p joint'
      ∧ presentationsOverlap q joint'
      ∧ joint.record
        = [(1, 0, 100, 70203),
           (2, 0, 100, 70203)]
      ∧ joint'.record
        = [(2, 0, 100, 70203),
           (1, 0, 100, 70203)]
      ∧ List.Perm joint.record joint'.record
      ∧ joint.record.length = 2
      ∧ joint'.record.length = 2 := by
  obtain ⟨p, q, hp, hq, hno, hlink, -⟩ :=
    linked_concrete
  have htriple := linked_eq hlink
  have hsame : ∀ (l : List QuorumPresentation),
      (∀ x ∈ l, x = p ∨ x = q) →
      ∀ a ∈ l, ∀ b ∈ l,
        a.roster = b.roster
        ∧ a.committedBase = b.committedBase
        ∧ a.committedHash = b.committedHash := by
    intro l hl a ha b hb
    rcases hl a ha with rfl | rfl <;>
      rcases hl b hb with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact htriple
    · exact ⟨htriple.1.symm, htriple.2.1.symm,
        htriple.2.2.symm⟩
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨joint, hover, hrec⟩ :=
    iterated_family_hub
      (families := [[p], [q]]) (by simp)
      (hsame _ (by simp))
  obtain ⟨joint', hover', hrec'⟩ :=
    iterated_family_hub
      (families := [[q], [p]]) (by simp)
      (hsame _ (by simp))
  have hj : joint.record
      = [(1, 0, 100, 70203),
         (2, 0, 100, 70203)] := by
    rw [hrec]; simp [hp, hq]
  have hj' : joint'.record
      = [(2, 0, 100, 70203),
         (1, 0, 100, 70203)] := by
    rw [hrec']; simp [hp, hq]
  refine ⟨p, q, joint, joint', hp, hq, hno,
    hover [p] (by simp) p (by simp),
    hover [q] (by simp) q (by simp),
    hover' [p] (by simp) p (by simp),
    hover' [q] (by simp) q (by simp),
    hj, hj', ?_, by rw [hj]; rfl,
    by rw [hj']; rfl⟩
  rw [hj, hj']
  exact List.Perm.swap _ _ _
