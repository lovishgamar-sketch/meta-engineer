import PartyQuorumGate
import QuorumIntersection

/-! Phase 163: Party-intersection gate — two majority
party quorums cannot be disjoint.

Phase 162 required a verdict to meet a distinct-party
threshold, but said nothing about two verdicts at once:
two families could each pass a threshold on completely
disjoint party ids, so a split view (one claim quoted
here, a conflicting claim quoted there) was not ruled
out by the party accounting. This phase closes that gap
with the classic quorum-intersection counting argument,
lifted from Phase 75 certificates to Phase 161/162
party ids.

`partyIds family` is the deduplicated party-id list
whose length is exactly `distinctParties family`
(`length_partyIds`), with exact membership
(`mem_partyIds`) and no repeats (`nodup_partyIds`).
The sharp bound (`partyIds_common_length`): if every
lodged party id of both families lies in a roster list,
then

  distinctParties f + distinctParties g
    ≤ roster.length
      + (commonSigners (partyIds f) (partyIds g)).length.

Hence at a strict-majority threshold
(`roster.length < 2 * k`) any two families meeting
`partyQuorum k` share a party id that lodged in both
(`partyQuorum_intersect_of_majority`), and so do any
two passing `partyQuorumVerdict`s
(`partyQuorumVerdict_intersect_of_majority`): disjoint
majority verdicts — a split view with no party in
common — are impossible. The textbook threshold
`k = roster.length / 2 + 1` always qualifies
(`partyQuorum_majority_threshold_intersects`).
Byzantine form: if `bad` lists compromised ids and
`bad.length + roster.length < 2 * k` (the classic
`k > (n + f) / 2`), some party id common to both
quorums is not in `bad`
(`partyQuorum_honest_common`). The bound is sharp at
the counting level: at exactly half, `[1, 2]` and
`[3, 4]` in roster `[1, 2, 3, 4]` are disjoint
(`party_intersection_sharp_at_half`), so strict
majority cannot be weakened to half. Concretely
(`party_intersection_concrete`), the party-1
presentation listed twice meets quorum 1 over roster
`[1]`, a strict majority, and the common party the
theorem produces is 1.

Honest scope: a common party *id in the record* is not
a common real party — one real party can use several
ids, several can share one — so this certifies no
independence, Sybil resistance, or honest behaviour of
the common id; it proves only that, once ids are
honest, two majority verdicts cannot avoid sharing
one, which is the party who would have attested to
both sides. Real lodgement, uncontrolled parties/clock,
no off-record commitment, independent intermediaries,
complete lodged lists, collision-resistant hashes, a
real frontier baseline, and all Phase 130-162 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still synthetic,
not a frontier LLM, and no lower-cost or superiority
claim is made.
-/

/-- The deduplicated party ids lodged across a
    family's union record, as a list. -/
def partyIds (family : List QuorumPresentation) :
    List Nat :=
  distinctNats
    ((family.flatMap (fun q => q.record)).map
      (fun c => c.1))

/-- The party-id list's length is exactly the
    Phase 161 distinct party count. -/
theorem length_partyIds
    (family : List QuorumPresentation) :
    (partyIds family).length
      = distinctParties family :=
  rfl

/-- The party-id list has no repeats. -/
theorem nodup_partyIds
    (family : List QuorumPresentation) :
    (partyIds family).Nodup :=
  nodup_distinctNats _

/-- Membership is exact: an id is in `partyIds`
    iff some member lodged under it. -/
theorem mem_partyIds
    {family : List QuorumPresentation} {x : Nat} :
    x ∈ partyIds family
      ↔ ∃ q ∈ family, ∃ c ∈ q.record, c.1 = x :=
  mem_party_family

/-- Sharp quantitative intersection bound for party
    ids: roster size plus common party ids is at
    least the two distinct party counts added
    together. -/
theorem partyIds_common_length
    {roster : List Nat}
    {f g : List QuorumPresentation}
    (hf : ∀ q ∈ f, ∀ c ∈ q.record, c.1 ∈ roster)
    (hg : ∀ q ∈ g, ∀ c ∈ q.record, c.1 ∈ roster) :
    distinctParties f + distinctParties g
      ≤ roster.length
        + (commonSigners (partyIds f)
            (partyIds g)).length := by
  have hpart :
      (commonSigners (partyIds f) (partyIds g)).length
        + ((partyIds f).filter
            (fun w => !((partyIds g).contains w))).length
      = (partyIds f).length :=
    length_filter_partition (partyIds f)
      (fun w => (partyIds g).contains w)
  have hnodup :
      (((partyIds f).filter
          (fun w => !((partyIds g).contains w)))
        ++ partyIds g).Nodup := by
    apply nodup_append_of_disjoint
    · exact nodup_filter_of_nodup _ (nodup_partyIds f)
    · exact nodup_partyIds g
    · intro x hx hxg
      have hxp :
          (!((partyIds g).contains x)) = true :=
        (List.mem_filter.mp hx).2
      simp at hxp
      exact hxp hxg
  have hsub :
      ∀ x ∈ ((partyIds f).filter
              (fun w => !((partyIds g).contains w)))
            ++ partyIds g,
        x ∈ roster := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with h | h
    · obtain ⟨q, hq, c, hc, rfl⟩ :=
        mem_partyIds.mp (List.mem_filter.mp h).1
      exact hf q hq c hc
    · obtain ⟨q, hq, c, hc, rfl⟩ := mem_partyIds.mp h
      exact hg q hq c hc
  have hle := nodup_subset_length_le hnodup hsub
  rw [List.length_append] at hle
  rw [← length_partyIds f, ← length_partyIds g]
  omega

/-- Majority party quorums intersect: at a strict
    majority threshold, any two families meeting the
    quorum share a party id that lodged in both.
    Split-view verdicts on disjoint party ids are
    impossible. -/
theorem partyQuorum_intersect_of_majority
    {roster : List Nat} {k : Nat}
    {f g : List QuorumPresentation}
    (hf : ∀ q ∈ f, ∀ c ∈ q.record, c.1 ∈ roster)
    (hg : ∀ q ∈ g, ∀ c ∈ q.record, c.1 ∈ roster)
    (hkf : partyQuorum k f)
    (hkg : partyQuorum k g)
    (hmaj : roster.length < 2 * k) :
    ∃ x, x ∈ partyIds f ∧ x ∈ partyIds g := by
  have hbound := partyIds_common_length hf hg
  have hpos :
      0 < (commonSigners (partyIds f)
            (partyIds g)).length := by
    unfold partyQuorum at hkf hkg
    omega
  cases hc : commonSigners (partyIds f) (partyIds g) with
  | nil => simp [hc] at hpos
  | cons x rest =>
      have hx : x ∈ commonSigners (partyIds f)
          (partyIds g) := by
        rw [hc]; simp
      exact ⟨x, mem_commonSigners.mp hx⟩

/-- Verdict form: two passing party-quorum verdicts
    at a strict-majority threshold share a lodged
    party id. -/
theorem partyQuorumVerdict_intersect_of_majority
    {roster : List Nat} {k : Nat}
    {f g : List QuorumPresentation}
    (hf : ∀ q ∈ f, ∀ c ∈ q.record, c.1 ∈ roster)
    (hg : ∀ q ∈ g, ∀ c ∈ q.record, c.1 ∈ roster)
    (hkf : partyQuorumVerdict k f)
    (hkg : partyQuorumVerdict k g)
    (hmaj : roster.length < 2 * k) :
    ∃ x, (∃ q ∈ f, ∃ c ∈ q.record, c.1 = x)
      ∧ (∃ q ∈ g, ∃ c ∈ q.record, c.1 = x) := by
  obtain ⟨x, hxf, hxg⟩ :=
    partyQuorum_intersect_of_majority hf hg
      hkf.2.2 hkg.2.2 hmaj
  exact ⟨x, mem_partyIds.mp hxf, mem_partyIds.mp hxg⟩

/-- The textbook majority choice
    `k = roster.length / 2 + 1` always satisfies
    the strict-majority condition. -/
theorem partyQuorum_majority_threshold_intersects
    {roster : List Nat}
    {f g : List QuorumPresentation}
    (hf : ∀ q ∈ f, ∀ c ∈ q.record, c.1 ∈ roster)
    (hg : ∀ q ∈ g, ∀ c ∈ q.record, c.1 ∈ roster)
    (hkf : partyQuorum (roster.length / 2 + 1) f)
    (hkg : partyQuorum (roster.length / 2 + 1) g) :
    ∃ x, x ∈ partyIds f ∧ x ∈ partyIds g :=
  partyQuorum_intersect_of_majority hf hg hkf hkg
    (by omega)

/-- Byzantine form: if compromised ids `bad` satisfy
    `bad.length + roster.length < 2 * k`, some party
    id common to both quorums is not compromised. -/
theorem partyQuorum_honest_common
    {roster bad : List Nat} {k : Nat}
    {f g : List QuorumPresentation}
    (hf : ∀ q ∈ f, ∀ c ∈ q.record, c.1 ∈ roster)
    (hg : ∀ q ∈ g, ∀ c ∈ q.record, c.1 ∈ roster)
    (hkf : partyQuorum k f)
    (hkg : partyQuorum k g)
    (hbad : bad.length + roster.length < 2 * k) :
    ∃ x, x ∈ partyIds f ∧ x ∈ partyIds g
      ∧ x ∉ bad := by
  have hbound := partyIds_common_length hf hg
  have hgt : bad.length
      < (commonSigners (partyIds f)
          (partyIds g)).length := by
    unfold partyQuorum at hkf hkg
    omega
  refine Classical.byContradiction (fun hcon => ?_)
  have hsub : ∀ x ∈ commonSigners (partyIds f)
        (partyIds g), x ∈ bad := by
    intro x hx
    obtain ⟨hxf, hxg⟩ := mem_commonSigners.mp hx
    exact Classical.byContradiction
      (fun hxbad => hcon ⟨x, hxf, hxg, hxbad⟩)
  have hle := nodup_subset_length_le
    (nodup_commonSigners (nodup_partyIds f)) hsub
  omega

/-- Sharpness at exactly half: roster `[1,2,3,4]`,
    threshold 2 is not a strict majority, and the
    counting bound permits disjoint halves — strict
    majority cannot be weakened. -/
theorem party_intersection_sharp_at_half :
    ¬ ([1, 2, 3, 4] : List Nat).length < 2 * 2
    ∧ commonSigners [1, 2] [3, 4] = []
    ∧ ([1, 2] : List Nat).length
        + ([3, 4] : List Nat).length
      ≤ ([1, 2, 3, 4] : List Nat).length
        + (commonSigners [1, 2] [3, 4]).length := by
  decide

/-- Concretely: the party-1 presentation listed
    twice meets quorum 1 over roster `[1]` — a
    strict majority — and the common party is 1. -/
theorem party_intersection_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ (∃ x, x ∈ partyIds [p, p]
          ∧ x ∈ partyIds [p, p] ∧ x = 1) := by
  obtain ⟨p, hp, hverdict, -, -⟩ := party_quorum_concrete
  have hmem : ∀ q ∈ [p, p], ∀ c ∈ q.record,
      c.1 ∈ ([1] : List Nat) := by
    intro q hq c hc
    simp at hq
    rcases hq with rfl | rfl <;> rw [hp] at hc <;>
      simp at hc ⊢ <;> rw [hc]
  obtain ⟨x, hxf, -⟩ :=
    partyQuorum_intersect_of_majority
      (roster := [1]) (k := 1) hmem hmem
      hverdict.2.2 hverdict.2.2 (by decide)
  obtain ⟨q, hq, c, hc, hcx⟩ := mem_partyIds.mp hxf
  simp at hq
  have hx1 : x = 1 := by
    rcases hq with rfl | rfl <;> rw [hp] at hc <;>
      simp at hc <;> rw [hc] at hcx <;> exact hcx.symm
  exact ⟨p, hp, hverdict, x, hxf, hxf, hx1⟩
