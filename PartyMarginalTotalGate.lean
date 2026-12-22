import PartyMarginalPriceGate

/-! Phase 173: Party marginal-total gate —
telescoping marginal prices over a whole
rival sequence.

Phase 172 priced adding one rival exactly:
appending `h` grows the union price by the
marginal of `h` against the already-listed
rivals, never double-charging an id already
excluded. This phase composes that step over
an entire sequence. `marginalTotal f seen
rivals` charges each rival in order only its
marginal against everything seen before it.

Headline (`union_append_eq_add_marginalTotal`):
the union price of `seen ++ rivals` is
exactly the union price of `seen` plus the
marginal total — the sequence telescopes, so
no id is charged twice across the whole run
and none is missed. Hence from scratch the
union price is the marginal total
(`union_eq_marginalTotal_nil`), distinct
parties split into the multi-core plus the
marginal total
(`distinct_eq_cleanCoreAll_add_marginalTotal`),
and the total never exceeds the sum of the
single-rival counts
(`marginalTotal_le_sum_single`), with the
gap exactly the double-counting the marginal
accounting removes. The total is zero iff
the sequence adds nothing to the union price
(`marginalTotal_eq_zero_iff_union_eq`); in
particular replaying rivals already seen is
free in bulk (`marginalTotal_eq_zero_of_subset`,
`marginalTotal_replay_eq_zero`). Totals
compose over concatenated sequences
(`marginalTotal_append`), the from-scratch
total is order-invariant
(`marginalTotal_nil_perm`) even though each
individual marginal depends on order, and
quorum survival after the whole sequence
needs only the seen price plus the marginal
total margin
(`cleanCoreAll_quorum_of_marginalTotal_margin`).
Concretely (`party_marginal_total_concrete`)
replaying the party-1 presentation's rival
list costs total 0 and keeps a multi-core of
at least 1.

Honest scope: the total counts only ids shown
equivocating against listed rivals — off-record
or unlisted-family equivocation is not priced
here, ids can be shared or multiplied, and no
real stake is slashed. Real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries,
complete lodged lists, collision-resistant
hashes, a real frontier baseline, and all
Phase 130-172 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold.
The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or
superiority claim is made.
-/

/-- The marginal total of a rival sequence:
    each rival is charged only its marginal
    against everything seen before it. -/
def marginalTotal
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    Nat :=
  match rivals with
  | [] => 0
  | h :: rest =>
      (marginalEquivocatorIds f seen h).length
        + marginalTotal f (seen ++ [h]) rest

theorem marginalTotal_nil
    (f : List QuorumPresentation)
    (seen : List (List QuorumPresentation)) :
    marginalTotal f seen [] = 0 := rfl

theorem marginalTotal_cons
    (f : List QuorumPresentation)
    (seen : List (List QuorumPresentation))
    (h : List QuorumPresentation)
    (rest : List (List QuorumPresentation)) :
    marginalTotal f seen (h :: rest)
      = (marginalEquivocatorIds f seen h).length
        + marginalTotal f (seen ++ [h]) rest := rfl

/-- Headline telescope: the union price after
    the whole sequence is exactly the seen
    price plus the marginal total. No id is
    charged twice, none is missed. -/
theorem union_append_eq_add_marginalTotal
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    (unionEquivocatorIds f (seen ++ rivals)).length
      = (unionEquivocatorIds f seen).length
        + marginalTotal f seen rivals := by
  induction rivals generalizing seen with
  | nil => simp [marginalTotal_nil]
  | cons h rest ih =>
      have hstep := union_append_singleton_length f seen h
      have hrest := ih (seen := seen ++ [h])
      have hlist : seen ++ h :: rest
          = (seen ++ [h]) ++ rest := by simp
      rw [hlist, hrest, hstep, marginalTotal_cons]
      omega

/-- From scratch, the union price is exactly
    the marginal total of the sequence. -/
theorem union_eq_marginalTotal_nil
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    (unionEquivocatorIds f rivals).length
      = marginalTotal f [] rivals := by
  have h := union_append_eq_add_marginalTotal f [] rivals
  simp [unionEquivocatorIds_nil] at h
  exact h

/-- Distinct parties split exactly into the
    multi-core plus the marginal total. -/
theorem distinct_eq_cleanCoreAll_add_marginalTotal
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    distinctParties f
      = (cleanCoreAllIds f rivals).length
        + marginalTotal f [] rivals := by
  rw [distinct_eq_cleanCoreAll_add_union,
    union_eq_marginalTotal_nil]

/-- The marginal total never exceeds the sum
    of the single-rival counts: the gap is
    exactly the double-counting removed. -/
theorem marginalTotal_le_sum_single
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    marginalTotal f seen rivals
      ≤ (rivals.map
          (fun h => (equivocatorIds f h).length)).sum := by
  induction rivals generalizing seen with
  | nil => simp [marginalTotal_nil]
  | cons h rest ih =>
      rw [marginalTotal_cons]
      simp only [List.map_cons, List.sum_cons]
      have hle := marginal_le_equivocator f seen h
      have hrest := ih (seen := seen ++ [h])
      omega

/-- The total is zero iff the sequence adds
    nothing to the union price. -/
theorem marginalTotal_eq_zero_iff_union_eq
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    marginalTotal f seen rivals = 0
      ↔ (unionEquivocatorIds f (seen ++ rivals)).length
          = (unionEquivocatorIds f seen).length := by
  have h := union_append_eq_add_marginalTotal f seen rivals
  omega

/-- Replaying rivals already seen is free in
    bulk: if every rival in the sequence is
    already seen, the total is zero. -/
theorem marginalTotal_eq_zero_of_subset
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (hsub : ∀ g ∈ rivals, g ∈ seen) :
    marginalTotal f seen rivals = 0 := by
  induction rivals generalizing seen with
  | nil => exact marginalTotal_nil f seen
  | cons h rest ih =>
      rw [marginalTotal_cons,
        marginal_length_eq_zero_of_mem
          (hsub h (by simp))]
      simp only [Nat.zero_add]
      exact ih (seen := seen ++ [h])
        (fun g hg => List.mem_append_left [h]
          (hsub g (List.mem_cons_of_mem h hg)))

/-- In particular, replaying the whole rival
    list against itself costs nothing. -/
theorem marginalTotal_replay_eq_zero
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    marginalTotal f rivals rivals = 0 :=
  marginalTotal_eq_zero_of_subset f rivals rivals
    (fun _ hg => hg)

/-- Totals compose over concatenated sequences:
    charge the first block, then the second
    block against everything before it. -/
theorem marginalTotal_append
    (f : List QuorumPresentation)
    (seen a b : List (List QuorumPresentation)) :
    marginalTotal f seen (a ++ b)
      = marginalTotal f seen a
        + marginalTotal f (seen ++ a) b := by
  induction a generalizing seen with
  | nil => simp [marginalTotal_nil]
  | cons h rest ih =>
      have hrest := ih (seen := seen ++ [h])
      have hlist : seen ++ h :: rest
          = (seen ++ [h]) ++ rest := by simp
      simp only [List.cons_append, marginalTotal_cons]
      rw [hrest, hlist]
      omega

/-- The from-scratch total is order-invariant,
    even though each individual marginal
    depends on the order rivals arrive in. -/
theorem marginalTotal_nil_perm
    (f : List QuorumPresentation)
    {rivals rivals' : List (List QuorumPresentation)}
    (hperm : List.Perm rivals rivals') :
    marginalTotal f [] rivals
      = marginalTotal f [] rivals' := by
  rw [← union_eq_marginalTotal_nil,
    ← union_eq_marginalTotal_nil]
  apply Nat.le_antisymm
  · apply nodup_subset_length_le
      (nodup_unionEquivocatorIds f rivals)
    intro x hx
    obtain ⟨hxf, g, hg, hev⟩ :=
      mem_unionEquivocatorIds.mp hx
    exact mem_unionEquivocatorIds.mpr
      ⟨hxf, g, hperm.subset hg, hev⟩
  · apply nodup_subset_length_le
      (nodup_unionEquivocatorIds f rivals')
    intro x hx
    obtain ⟨hxf, g, hg, hev⟩ :=
      mem_unionEquivocatorIds.mp hx
    exact mem_unionEquivocatorIds.mpr
      ⟨hxf, g, hperm.symm.subset hg, hev⟩

/-- The from-scratch total never exceeds the
    distinct party count. -/
theorem marginalTotal_nil_le_distinct
    (f : List QuorumPresentation)
    (rivals : List (List QuorumPresentation)) :
    marginalTotal f [] rivals ≤ distinctParties f := by
  have h := distinct_eq_cleanCoreAll_add_marginalTotal
    f rivals
  omega

/-- Quorum survival after the whole sequence
    needs only the seen price plus the
    marginal total margin, not the sum of the
    single-rival counts. -/
theorem cleanCoreAll_quorum_of_marginalTotal_margin
    {k : Nat} {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    (hmargin : k
        + (unionEquivocatorIds f seen).length
        + marginalTotal f seen rivals
      ≤ distinctParties f) :
    k ≤ (cleanCoreAllIds f (seen ++ rivals)).length := by
  have hpart :=
    distinct_eq_cleanCoreAll_add_union f (seen ++ rivals)
  have htele :=
    union_append_eq_add_marginalTotal f seen rivals
  omega

/-- Concretely: replaying the party-1
    presentation's rival list costs total 0
    and keeps a multi-core of at least 1. -/
theorem party_marginal_total_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ marginalTotal [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] = 0
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, -, hcore⟩ :=
    party_marginal_price_concrete
  exact ⟨p, hp, hverdict,
    marginalTotal_replay_eq_zero _ _, hcore⟩

#print axioms marginalTotal_nil
#print axioms marginalTotal_cons
#print axioms union_append_eq_add_marginalTotal
#print axioms union_eq_marginalTotal_nil
#print axioms distinct_eq_cleanCoreAll_add_marginalTotal
#print axioms marginalTotal_le_sum_single
#print axioms marginalTotal_eq_zero_iff_union_eq
#print axioms marginalTotal_eq_zero_of_subset
#print axioms marginalTotal_replay_eq_zero
#print axioms marginalTotal_append
#print axioms marginalTotal_nil_perm
#print axioms marginalTotal_nil_le_distinct
#print axioms cleanCoreAll_quorum_of_marginalTotal_margin
#print axioms party_marginal_total_concrete
