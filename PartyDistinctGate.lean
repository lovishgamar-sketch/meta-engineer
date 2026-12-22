import DistinctHubGate

/-! Phase 161: Party-distinct gate — distinct
lodgements are not distinct parties.

Phase 160 supplied the replay-proof distinct
lodgement count, with the honest caveat that
one party can lodge many lodgements and
several parties can share one, so that count
certifies no party distinctness. This phase
supplies the party-level accounting: a
lodgement is `(partyId, tick, base, hash)`,
so `distinctParties family` deduplicates the
party ids occurring across a family's union
record and counts them.

Proved: party membership is preserved exactly
(`mem_distinctNats`, `mem_party_family` — a
party id is counted iff some member lodged
under it), the deduplicated party list is
repeat-free (`nodup_distinctNats`) with every
counted party counted exactly once
(`count_distinctNats`), and the headline
replay invariance: repeating a member already
present, or listing one presentation `n`
times, leaves the distinct party count
unchanged (`duplicate_party_invariant`,
`replicate_party_invariant`) — replaying one
party's presentation can never manufacture a
second party. The party count is bounded by
the distinct lodgement count
(`party_le_distinct_lodgements`): every
counted party needs at least one distinct
lodgement, so parties can never outnumber
lodgements — and hence never outnumber the
hub record either (`party_le_hub`). The count
is live (`party_positive`), and the two
counts genuinely differ
(`party_lodgement_separation`): one party
lodging at two ticks is two distinct
lodgements but one distinct party.
Concretely (`party_hub_concrete`), the
party-1 presentation alone and listed twice
both have distinct party count one, while
their hub records have lengths one and two.

Honest scope: distinct party *ids in the
record* are not distinct real parties — one
real party can present under several ids and
several can share one id, so this still does
not certify independence or Sybil resistance;
every hub is a constructed presentation, not
evidence any real party presented a union or
joint record; that every lodgement really was
lodged at that tick with an uncontrolled
party, no off-record commitment, really
independent intermediaries, a real
uncontrolled clock, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-160 TCB
remain benchmark TCB. `wideHash` is still a
toy polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic,
not a frontier LLM, and no lower-cost or
superiority claim is made.
-/

/-- Insert a party id into a deduplicated
    list: keep it only if absent. -/
def insertDistinctNat (x : Nat)
    (l : List Nat) : List Nat :=
  if x ∈ l then l else x :: l

/-- Deduplicate party ids, keeping each
    exactly once. -/
def distinctNats (l : List Nat) : List Nat :=
  l.foldr insertDistinctNat []

/-- The number of distinct party ids in one
    record. -/
def distinctPartiesOfRecord
    (l : List (Nat × Nat × Nat × Nat)) : Nat :=
  (distinctNats (l.map (fun c => c.1))).length

/-- The number of distinct party ids across a
    family's whole union record: the
    replay-proof party count. -/
def distinctParties
    (family : List QuorumPresentation) : Nat :=
  distinctPartiesOfRecord
    (family.flatMap (fun q => q.record))

/-- One deduplication step, definitionally. -/
theorem distinctNats_cons (a : Nat)
    (as : List Nat) :
    distinctNats (a :: as)
      = insertDistinctNat a (distinctNats as) :=
  rfl

/-- Deduplication preserves party membership
    exactly: no party dropped, none invented. -/
theorem mem_distinctNats {x : Nat}
    {l : List Nat} :
    x ∈ distinctNats l ↔ x ∈ l := by
  induction l with
  | nil => simp [distinctNats]
  | cons a as ih =>
      rw [distinctNats_cons]
      unfold insertDistinctNat
      by_cases ha : a ∈ distinctNats as
      · rw [ite_eq_left ha]
        constructor
        · intro hx
          exact List.mem_cons_of_mem a (ih.mp hx)
        · intro hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ha
          · exact ih.mpr hx
      · rw [ite_eq_right ha]
        constructor
        · intro hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (ih.mp hx)
        · intro hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (ih.mpr hx)

/-- The deduplicated party list really has no
    repeats. -/
theorem nodup_distinctNats (l : List Nat) :
    (distinctNats l).Nodup := by
  induction l with
  | nil => simp [distinctNats]
  | cons a as ih =>
      rw [distinctNats_cons]
      unfold insertDistinctNat
      by_cases ha : a ∈ distinctNats as
      · rw [ite_eq_left ha]; exact ih
      · rw [ite_eq_right ha]
        exact List.nodup_cons.mpr ⟨ha, ih⟩

/-- In a repeat-free party list, a member is
    counted exactly once. -/
theorem count_eq_one_of_nodup_mem_nat
    {l : List Nat} (hnd : l.Nodup)
    {x : Nat} (hx : x ∈ l) :
    List.count x l = 1 := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [List.count_cons_self,
          List.count_eq_zero_of_not_mem hnd.1]
      · have hne : a ≠ x := fun h => hnd.1 (h ▸ hx)
        rw [List.count_cons_of_ne hne]
        exact ih hnd.2 hx

/-- Exact party accounting: every party id in
    the original list is counted once after
    deduplication, every other id zero times —
    replay cannot inflate either number. -/
theorem count_distinctNats (l : List Nat)
    (x : Nat) :
    List.count x (distinctNats l)
      = if x ∈ l then 1 else 0 := by
  by_cases hx : x ∈ l
  · rw [ite_eq_left hx]
    exact count_eq_one_of_nodup_mem_nat
      (nodup_distinctNats l)
      (mem_distinctNats.mpr hx)
  · rw [ite_eq_right hx]
    exact List.count_eq_zero_of_not_mem
      (fun h => hx (mem_distinctNats.mp h))

/-- A party id is counted for a family iff
    some member lodged under that id. -/
theorem mem_party_family
    {family : List QuorumPresentation}
    {x : Nat} :
    x ∈ distinctNats
        ((family.flatMap (fun q => q.record)).map
          (fun c => c.1))
      ↔ ∃ q ∈ family, ∃ c ∈ q.record, c.1 = x := by
  rw [mem_distinctNats]
  constructor
  · intro hx
    rw [List.mem_map] at hx
    obtain ⟨c, hc, hcx⟩ := hx
    rw [List.mem_flatMap] at hc
    obtain ⟨q, hq, hcq⟩ := hc
    exact ⟨q, hq, c, hcq, hcx⟩
  · rintro ⟨q, hq, c, hc, rfl⟩
    exact List.mem_map.mpr
      ⟨c, List.mem_flatMap.mpr ⟨q, hq, hc⟩, rfl⟩

/-- Two deduplicated party lists with the same
    membership have the same length: the
    distinct party count depends only on which
    party ids occur, never on how often. -/
theorem distinctNats_length_eq_of_mem_iff
    {l₁ l₂ : List Nat}
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    (distinctNats l₁).length
      = (distinctNats l₂).length := by
  apply Nat.le_antisymm
  · exact List.Nodup.length_le_of_subset
      (nodup_distinctNats l₁)
      (fun x hx => mem_distinctNats.mpr
        ((h x).mp (mem_distinctNats.mp hx)))
  · exact List.Nodup.length_le_of_subset
      (nodup_distinctNats l₂)
      (fun x hx => mem_distinctNats.mpr
        ((h x).mpr (mem_distinctNats.mp hx)))

/-- Headline replay invariance: repeating a
    member already present leaves the distinct
    party count unchanged — replaying one
    party's presentation manufactures no second
    party. -/
theorem duplicate_party_invariant
    {family : List QuorumPresentation}
    {q : QuorumPresentation} (hq : q ∈ family) :
    distinctParties (q :: family)
      = distinctParties family := by
  unfold distinctParties distinctPartiesOfRecord
  apply distinctNats_length_eq_of_mem_iff
  intro x
  simp only [List.flatMap_cons, List.map_append,
    List.mem_append, List.mem_map,
    List.mem_flatMap]
  constructor
  · rintro (⟨c, hc, hcx⟩ | ⟨c, ⟨r, hr, hcr⟩, hcx⟩)
    · exact ⟨c, ⟨q, hq, hc⟩, hcx⟩
    · exact ⟨c, ⟨r, hr, hcr⟩, hcx⟩
  · rintro ⟨c, ⟨r, hr, hcr⟩, hcx⟩
    exact Or.inr ⟨c, ⟨r, hr, hcr⟩, hcx⟩

/-- Any positive number of copies of one
    presentation has the distinct party count
    of that presentation alone. -/
theorem replicate_party_invariant
    (q : QuorumPresentation) {n : Nat}
    (hn : 0 < n) :
    distinctParties (List.replicate n q)
      = distinctPartiesOfRecord q.record := by
  unfold distinctParties distinctPartiesOfRecord
  apply distinctNats_length_eq_of_mem_iff
  intro x
  simp only [List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨c, ⟨r, hr, hcr⟩, hcx⟩
    rw [List.mem_replicate] at hr
    rcases hr with ⟨-, rfl⟩
    exact ⟨c, hcr, hcx⟩
  · rintro ⟨c, hc, hcx⟩
    exact ⟨c, ⟨q, by
      rw [List.mem_replicate]
      exact ⟨by omega, rfl⟩, hc⟩, hcx⟩

/-- Parties never outnumber lodgements: the
    distinct party count of a family is at most
    its distinct lodgement count, since every
    counted party needs a distinct lodgement
    carrying its id. -/
theorem party_le_distinct_lodgements
    (family : List QuorumPresentation) :
    distinctParties family
      ≤ distinctLodgements family := by
  unfold distinctParties distinctPartiesOfRecord
    distinctLodgements
  have hsub : ∀ x ∈ distinctNats
        ((family.flatMap (fun q => q.record)).map
          (fun c => c.1)),
      x ∈ (distinctRecord
        (family.flatMap (fun q => q.record))).map
          (fun c => c.1) := by
    intro x hx
    rw [mem_party_family] at hx
    obtain ⟨q, hq, c, hc, hcx⟩ := hx
    exact List.mem_map.mpr ⟨c,
      mem_distinct_family.mpr ⟨q, hq, hc⟩, hcx⟩
  have hle := List.Nodup.length_le_of_subset
    (nodup_distinctNats _) hsub
  rwa [List.length_map] at hle

/-- Headline hub accounting: a
    pairwise-agreeing nonempty family admits a
    hub overlapping every member, and the
    family's distinct party count never exceeds
    that hub record's length. -/
theorem party_le_hub
    {family : List QuorumPresentation}
    (hne : family ≠ [])
    (hsame : ∀ p ∈ family, ∀ q ∈ family,
      p.roster = q.roster
      ∧ p.committedBase = q.committedBase
      ∧ p.committedHash = q.committedHash) :
    ∃ hub : QuorumPresentation,
      (∀ q ∈ family,
        presentationsOverlap q hub)
      ∧ hub.record
        = family.flatMap (fun q => q.record)
      ∧ distinctParties family
        ≤ hub.record.length := by
  obtain ⟨hub, hover, hrec, hdist, -⟩ :=
    distinct_hub hne hsame
  exact ⟨hub, hover, hrec,
    Nat.le_trans (party_le_distinct_lodgements
      family) hdist⟩

/-- The party count is live, not vacuous:
    every nonempty family has at least one
    distinct party id, since every member's
    record is nonempty. -/
theorem party_positive
    {family : List QuorumPresentation}
    (hne : family ≠ []) :
    0 < distinctParties family := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil
    family hne
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _
    q.verdict.2.1
  unfold distinctParties distinctPartiesOfRecord
  rw [List.length_pos_iff_exists_mem]
  exact ⟨c.1, mem_party_family.mpr
    ⟨q, hq, c, hc, rfl⟩⟩

/-- The two counts genuinely differ: one party
    lodging at two ticks is two distinct
    lodgements but one distinct party, so the
    Phase 160 count must not be read as a party
    count. -/
theorem party_lodgement_separation :
    distinctPartiesOfRecord
        [(1, 0, 100, 70203), (1, 1, 100, 70203)]
      = 1
    ∧ (distinctRecord
        [(1, 0, 100, 70203),
          (1, 1, 100, 70203)]).length = 2 := by
  decide

/-- Concretely: the party-1 presentation alone
    and listed twice both have distinct party
    count one, while their hub records have
    lengths one and two — replay inflates the
    raw record, never the party count. -/
theorem party_hub_concrete :
    ∃ p hub hub' : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ presentationsOverlap p hub
      ∧ presentationsOverlap p hub'
      ∧ hub.record.length = 1
      ∧ hub'.record.length = 2
      ∧ distinctParties [p] = 1
      ∧ distinctParties [p, p] = 1 := by
  obtain ⟨p, hub, hub', hp, hover, hover',
    hlen, hlen', -, -⟩ := distinct_hub_concrete
  have h1 : distinctParties [p] = 1 := by
    unfold distinctParties distinctPartiesOfRecord
    simp [hp, distinctNats, insertDistinctNat]
  have h2 : distinctParties [p, p] = 1 := by
    rw [show [p, p] = p :: [p] from rfl,
      duplicate_party_invariant (by simp)]
    exact h1
  exact ⟨p, hub, hub', hp, hover, hover',
    hlen, hlen', h1, h2⟩
