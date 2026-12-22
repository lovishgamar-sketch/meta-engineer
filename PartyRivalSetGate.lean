import PartyMultiCoreGate

/-! Phase 169: Party rival-set gate — the
multi-core depends only on the set of rivals,
not their order or multiplicity.

Phase 168 folded exclusion over a list of rival
families, so an auditor could worry the result
is an artefact of arrival order, or that the
same rival lodged twice (a replay, a gossip
duplicate) shrinks the core or breaks a quorum
that was already established. This phase proves
neither can happen: the core is a function of
the rival *set*.

Membership splits over append
(`mem_cleanCoreAllIds_append_iff`): in the core
against `r1 ++ r2` iff in both cores, so batching
rivals in any grouping, and swapping batches
(`cleanCoreAll_length_append_comm`), changes
nothing. Mutual subset of rival lists gives
identical membership and length
(`cleanCoreAll_mem_congr_of_subset`,
`cleanCoreAll_length_congr_of_subset`), which
covers permutation (`mem_cleanCoreAllIds_perm`,
`cleanCoreAll_length_perm`) as a special case.
A rival already listed is free to list again:
membership and length are unchanged
(`mem_cleanCoreAllIds_cons_of_mem`,
`cleanCoreAll_length_cons_of_mem`), in
particular for an immediate duplicate
(`mem_cleanCoreAllIds_cons_dup`,
`cleanCoreAll_length_cons_dup`), and a quorum
already held survives the duplicate arrival
(`cleanCoreAll_quorum_dup_rival`) — even though
the Phase 168 price bound `equivocatorTotal`
does grow by the duplicate's equivocator count
(`equivocatorTotal_cons_dup`), so that bound is
not tight under replay and must not be read as
the true exclusion price. The honest
(compromised-filtered) core is likewise
permutation-invariant in length
(`honestCleanCoreAll_length_perm`).
Concretely (`party_rival_set_concrete`) the
party-1 presentation listed twice keeps the same
multi-core length against itself twice as once,
and it is at least 1.

Honest scope: set-invariance is about the
*listed* rivals only — an unlisted or off-record
family still does not exclude anyone here, ids
can be shared or multiplied, and no real stake
is slashed. Real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-168 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made.
-/

/-- Membership splits over append: in the core
    against both batches iff in each batch's
    core. Grouping of rivals does not matter. -/
theorem mem_cleanCoreAllIds_append_iff
    {f : List QuorumPresentation}
    {r1 r2 : List (List QuorumPresentation)}
    {x : Nat} :
    x ∈ cleanCoreAllIds f (r1 ++ r2)
      ↔ x ∈ cleanCoreAllIds f r1
        ∧ x ∈ cleanCoreAllIds f r2 := by
  rw [mem_cleanCoreAllIds, mem_cleanCoreAllIds,
    mem_cleanCoreAllIds]
  constructor
  · rintro ⟨hxf, hall⟩
    exact ⟨⟨hxf, fun g hg =>
              hall g (List.mem_append_left r2 hg)⟩,
      ⟨hxf, fun g hg =>
        hall g (List.mem_append_right r1 hg)⟩⟩
  · rintro ⟨⟨hxf, h1⟩, ⟨-, h2⟩⟩
    refine ⟨hxf, fun g hg => ?_⟩
    cases List.mem_append.mp hg with
    | inl hg1 => exact h1 g hg1
    | inr hg2 => exact h2 g hg2

/-- Swapping two batches of rivals leaves the
    core length unchanged. -/
theorem cleanCoreAll_length_append_comm
    (f : List QuorumPresentation)
    (r1 r2 : List (List QuorumPresentation)) :
    (cleanCoreAllIds f (r1 ++ r2)).length
      = (cleanCoreAllIds f (r2 ++ r1)).length := by
  apply Nat.le_antisymm
  · apply nodup_subset_length_le
      (nodup_cleanCoreAllIds f _)
    intro x hx
    rw [mem_cleanCoreAllIds_append_iff] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  · apply nodup_subset_length_le
      (nodup_cleanCoreAllIds f _)
    intro x hx
    rw [mem_cleanCoreAllIds_append_iff] at hx ⊢
    exact ⟨hx.2, hx.1⟩

/-- The core depends only on the rival set:
    mutually included rival lists give identical
    membership. -/
theorem cleanCoreAll_mem_congr_of_subset
    {f : List QuorumPresentation}
    {rivals rivals' : List (List QuorumPresentation)}
    {x : Nat}
    (hsub : ∀ g ∈ rivals, g ∈ rivals')
    (hsub' : ∀ g ∈ rivals', g ∈ rivals) :
    x ∈ cleanCoreAllIds f rivals
      ↔ x ∈ cleanCoreAllIds f rivals' := by
  rw [mem_cleanCoreAllIds, mem_cleanCoreAllIds]
  exact ⟨fun ⟨hxf, hall⟩ =>
      ⟨hxf, fun g hg => hall g (hsub' g hg)⟩,
    fun ⟨hxf, hall⟩ =>
      ⟨hxf, fun g hg => hall g (hsub g hg)⟩⟩

/-- Mutually included rival lists give the same
    core length. -/
theorem cleanCoreAll_length_congr_of_subset
    {f : List QuorumPresentation}
    {rivals rivals' : List (List QuorumPresentation)}
    (hsub : ∀ g ∈ rivals, g ∈ rivals')
    (hsub' : ∀ g ∈ rivals', g ∈ rivals) :
    (cleanCoreAllIds f rivals).length
      = (cleanCoreAllIds f rivals').length := by
  apply Nat.le_antisymm
  · apply nodup_subset_length_le
      (nodup_cleanCoreAllIds f _)
    intro x hx
    exact (cleanCoreAll_mem_congr_of_subset
      hsub hsub').mp hx
  · apply nodup_subset_length_le
      (nodup_cleanCoreAllIds f _)
    intro x hx
    exact (cleanCoreAll_mem_congr_of_subset
      hsub hsub').mpr hx

/-- Arrival order does not matter: permuting the
    rival list leaves membership unchanged. -/
theorem mem_cleanCoreAllIds_perm
    {f : List QuorumPresentation}
    {rivals rivals' : List (List QuorumPresentation)}
    {x : Nat} (hperm : List.Perm rivals rivals') :
    x ∈ cleanCoreAllIds f rivals
      ↔ x ∈ cleanCoreAllIds f rivals' :=
  cleanCoreAll_mem_congr_of_subset
    (fun _g hg => hperm.subset hg)
    (fun _g hg => hperm.symm.subset hg)

/-- Permuting the rival list leaves the core
    length unchanged. -/
theorem cleanCoreAll_length_perm
    {f : List QuorumPresentation}
    {rivals rivals' : List (List QuorumPresentation)}
    (hperm : List.Perm rivals rivals') :
    (cleanCoreAllIds f rivals).length
      = (cleanCoreAllIds f rivals').length :=
  cleanCoreAll_length_congr_of_subset
    (fun _g hg => hperm.subset hg)
    (fun _g hg => hperm.symm.subset hg)

/-- Listing an already-listed rival again changes
    no membership: replay is free. -/
theorem mem_cleanCoreAllIds_cons_of_mem
    {f g : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    {x : Nat} (hg : g ∈ rivals) :
    x ∈ cleanCoreAllIds f (g :: rivals)
      ↔ x ∈ cleanCoreAllIds f rivals :=
  cleanCoreAll_mem_congr_of_subset
    (fun g' hg' => by
      cases hg' with
      | head => exact hg
      | tail _ hmem => exact hmem)
    (fun g' hg' => List.mem_cons_of_mem g hg')

/-- Listing an already-listed rival again leaves
    the core length unchanged. -/
theorem cleanCoreAll_length_cons_of_mem
    {f g : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hg : g ∈ rivals) :
    (cleanCoreAllIds f (g :: rivals)).length
      = (cleanCoreAllIds f rivals).length :=
  cleanCoreAll_length_congr_of_subset
    (fun g' hg' => by
      cases hg' with
      | head => exact hg
      | tail _ hmem => exact hmem)
    (fun g' hg' => List.mem_cons_of_mem g hg')

/-- An immediate duplicate rival changes no
    membership. -/
theorem mem_cleanCoreAllIds_cons_dup
    {f g : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    {x : Nat} :
    x ∈ cleanCoreAllIds f (g :: g :: rivals)
      ↔ x ∈ cleanCoreAllIds f (g :: rivals) :=
  mem_cleanCoreAllIds_cons_of_mem List.mem_cons_self

/-- An immediate duplicate rival leaves the core
    length unchanged. -/
theorem cleanCoreAll_length_cons_dup
    (f g : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    (cleanCoreAllIds f (g :: g :: rivals)).length
      = (cleanCoreAllIds f (g :: rivals)).length :=
  cleanCoreAll_length_cons_of_mem List.mem_cons_self

/-- But the Phase 168 price bound does grow under
    duplication, by exactly the duplicate's
    equivocator count: the bound is not tight
    under replay. -/
theorem equivocatorTotal_cons_dup
    (f g : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    equivocatorTotal f (g :: g :: rivals)
      = (equivocatorIds f g).length
        + equivocatorTotal f (g :: rivals) :=
  rfl

/-- A quorum already held against a rival list
    survives that rival arriving again: duplicate
    lodgement cannot break it, whatever the
    inflated price bound suggests. -/
theorem cleanCoreAll_quorum_dup_rival
    {k : Nat} {f g : List QuorumPresentation}
    {rivals : List (List QuorumPresentation)}
    (hk : k ≤ (cleanCoreAllIds f (g :: rivals)).length) :
    k ≤ (cleanCoreAllIds f (g :: g :: rivals)).length := by
  rw [cleanCoreAll_length_cons_dup]
  exact hk

/-- The honest multi-core length is likewise
    invariant under permuting the rivals. -/
theorem honestCleanCoreAll_length_perm
    {bad : List Nat} {f : List QuorumPresentation}
    {rivals rivals' : List (List QuorumPresentation)}
    (hperm : List.Perm rivals rivals') :
    (honestCleanCoreAllIds bad f rivals).length
      = (honestCleanCoreAllIds bad f rivals').length := by
  apply Nat.le_antisymm
  · apply nodup_subset_length_le
    · exact nodup_filter_of_nodup _
        (nodup_cleanCoreAllIds f _)
    · intro x hx
      obtain ⟨hxcore, hxbad⟩ :=
        List.mem_filter.mp hx
      exact List.mem_filter.mpr
        ⟨(mem_cleanCoreAllIds_perm hperm).mp hxcore,
          hxbad⟩
  · apply nodup_subset_length_le
    · exact nodup_filter_of_nodup _
        (nodup_cleanCoreAllIds f _)
    · intro x hx
      obtain ⟨hxcore, hxbad⟩ :=
        List.mem_filter.mp hx
      exact List.mem_filter.mpr
        ⟨(mem_cleanCoreAllIds_perm hperm).mpr hxcore,
          hxbad⟩

/-- Concretely: the party-1 presentation listed
    twice keeps the same multi-core length against
    itself twice as against itself once, and that
    length is at least 1. -/
theorem party_rival_set_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ (cleanCoreAllIds [p, p] [[p, p], [p, p]]).length
        = (cleanCoreAllIds [p, p] [[p, p]]).length
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, -, hcore⟩ :=
    party_multi_core_concrete
  refine ⟨p, hp, hverdict,
    cleanCoreAll_length_cons_dup [p, p] [p, p] [], ?_⟩
  have hlen := cleanCoreAll_length_cons_dup
    [p, p] [p, p] [[p, p]]
  omega
