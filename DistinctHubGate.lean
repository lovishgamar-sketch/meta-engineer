import DuplicateHubGate

/-! Phase 160: Distinct-hub gate — the
distinctness check Phase 159 showed was
missing. A hub record's length and counts
inflate under replay, so they must never be
read as distinct-party or distinct-lodgement
counts. This phase supplies the corrected
accounting: `distinctRecord` deduplicates a
record (fold-insert, keeping each lodgement
once), and `distinctLodgements family` counts
the distinct lodgements across a whole
family's union record.

Proved: membership is preserved exactly
(`mem_distinctRecord`, `mem_distinct_family`),
the deduplicated record has no repeats
(`nodup_distinctRecord`), every lodgement in
it is counted exactly once and every absent
one zero times (`count_distinctRecord`),
deduplication never lengthens a record
(`distinctRecord_length_le`), and the
distinct count of a family never exceeds its
hub record's length (`distinct_hub`). The
headline replay invariance: repeating a
member already present leaves the distinct
count unchanged (`duplicate_distinct_invariant`)
— exactly where Phase 159 showed the raw hub
record doubles — and `n` copies of one
presentation have the distinct count of one
(`replicate_distinct_invariant`). The count
is also live, not vacuous: a nonempty family
has at least one distinct lodgement
(`distinct_positive`). Concretely
(`distinct_hub_concrete`), the party-1
presentation alone and listed twice both have
distinct count one, while their hub records
have lengths one and two.

Honest scope: distinct lodgements are not
distinct parties — one party can lodge many
lodgements and several parties can share one,
so this count still does not certify party
distinctness or independence; every hub is a
constructed presentation, not evidence any
real party presented a union or joint record;
that every lodgement really was lodged at
that tick with an uncontrolled party, no
off-record commitment, really independent
intermediaries, a real uncontrolled clock,
complete lodged lists, collision-resistant
artefact hashes, a real frontier baseline,
and all Phase 130-159 TCB remain benchmark
TCB. `wideHash` is still a toy polynomial
fold, not a collision-resistant digest. The
v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or
superiority claim is made.
-/

/-- Insert a lodgement into a deduplicated
    record: keep it only if absent. -/
def insertDistinct
    (c : Nat × Nat × Nat × Nat)
    (l : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) :=
  if c ∈ l then l else c :: l

/-- Deduplicate a record, keeping each
    lodgement exactly once. -/
def distinctRecord
    (l : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) :=
  l.foldr insertDistinct []

/-- The number of distinct lodgements across
    a family's whole union record: the
    replay-proof replacement for reading a hub
    record's length as a count. -/
def distinctLodgements
    (family : List QuorumPresentation) : Nat :=
  (distinctRecord
    (family.flatMap (fun q => q.record))).length

/-- One deduplication step, definitionally. -/
theorem distinctRecord_cons
    (a : Nat × Nat × Nat × Nat)
    (as : List (Nat × Nat × Nat × Nat)) :
    distinctRecord (a :: as)
      = insertDistinct a (distinctRecord as) :=
  rfl

/-- Deduplication preserves membership
    exactly: nothing is dropped, nothing is
    invented. -/
theorem mem_distinctRecord
    {c : Nat × Nat × Nat × Nat}
    {l : List (Nat × Nat × Nat × Nat)} :
    c ∈ distinctRecord l ↔ c ∈ l := by
  induction l with
  | nil => simp [distinctRecord]
  | cons a as ih =>
      rw [distinctRecord_cons]
      unfold insertDistinct
      by_cases ha : a ∈ distinctRecord as
      · rw [ite_eq_left ha]
        constructor
        · intro hc
          exact List.mem_cons_of_mem a (ih.mp hc)
        · intro hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ha
          · exact ih.mpr hc
      · rw [ite_eq_right ha]
        constructor
        · intro hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (ih.mp hc)
        · intro hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (ih.mpr hc)

/-- The deduplicated record really has no
    repeats. -/
theorem nodup_distinctRecord
    (l : List (Nat × Nat × Nat × Nat)) :
    (distinctRecord l).Nodup := by
  induction l with
  | nil => simp [distinctRecord]
  | cons a as ih =>
      rw [distinctRecord_cons]
      unfold insertDistinct
      by_cases ha : a ∈ distinctRecord as
      · rw [ite_eq_left ha]; exact ih
      · rw [ite_eq_right ha]
        exact List.nodup_cons.mpr ⟨ha, ih⟩

/-- Deduplication never lengthens a record. -/
theorem distinctRecord_length_le
    (l : List (Nat × Nat × Nat × Nat)) :
    (distinctRecord l).length ≤ l.length := by
  induction l with
  | nil => simp [distinctRecord]
  | cons a as ih =>
      rw [distinctRecord_cons]
      simp only [List.length_cons]
      unfold insertDistinct
      by_cases ha : a ∈ distinctRecord as
      · rw [ite_eq_left ha]; omega
      · rw [ite_eq_right ha]
        simp only [List.length_cons]; omega

/-- In a repeat-free list, a member is counted
    exactly once. -/
theorem count_eq_one_of_nodup_mem
    {l : List (Nat × Nat × Nat × Nat)}
    (hnd : l.Nodup)
    {c : Nat × Nat × Nat × Nat} (hc : c ∈ l) :
    List.count c l = 1 := by
  induction l with
  | nil => simp at hc
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [List.count_cons_self,
          List.count_eq_zero_of_not_mem hnd.1]
      · have hne : a ≠ c := fun h =>
          hnd.1 (h ▸ hc)
        rw [List.count_cons_of_ne hne]
        exact ih hnd.2 hc

/-- Exact corrected accounting: in the
    deduplicated record every lodgement of the
    original is counted once, every other
    lodgement zero times — replay cannot
    inflate either number. -/
theorem count_distinctRecord
    (l : List (Nat × Nat × Nat × Nat))
    (c : Nat × Nat × Nat × Nat) :
    List.count c (distinctRecord l)
      = if c ∈ l then 1 else 0 := by
  by_cases hc : c ∈ l
  · rw [ite_eq_left hc]
    exact count_eq_one_of_nodup_mem
      (nodup_distinctRecord l)
      (mem_distinctRecord.mpr hc)
  · rw [ite_eq_right hc]
    exact List.count_eq_zero_of_not_mem
      (fun h => hc (mem_distinctRecord.mp h))

/-- A lodgement is in a family's deduplicated
    union iff some member lodged it. -/
theorem mem_distinct_family
    {family : List QuorumPresentation}
    {c : Nat × Nat × Nat × Nat} :
    c ∈ distinctRecord
        (family.flatMap (fun q => q.record))
      ↔ ∃ q ∈ family, c ∈ q.record := by
  rw [mem_distinctRecord, List.mem_flatMap]

/-- Two deduplicated records with the same
    membership have the same length: the
    distinct count depends only on which
    lodgements occur, never on how often. -/
theorem distinctRecord_length_eq_of_mem_iff
    {l₁ l₂ : List (Nat × Nat × Nat × Nat)}
    (h : ∀ c, c ∈ l₁ ↔ c ∈ l₂) :
    (distinctRecord l₁).length
      = (distinctRecord l₂).length := by
  apply Nat.le_antisymm
  · exact List.Nodup.length_le_of_subset
      (nodup_distinctRecord l₁)
      (fun c hc => mem_distinctRecord.mpr
        ((h c).mp (mem_distinctRecord.mp hc)))
  · exact List.Nodup.length_le_of_subset
      (nodup_distinctRecord l₂)
      (fun c hc => mem_distinctRecord.mpr
        ((h c).mpr (mem_distinctRecord.mp hc)))

/-- Headline replay invariance: repeating a
    member already present leaves the distinct
    count unchanged — where Phase 159 showed
    the raw hub record carries that member's
    whole record again. -/
theorem duplicate_distinct_invariant
    {family : List QuorumPresentation}
    {q : QuorumPresentation} (hq : q ∈ family) :
    distinctLodgements (q :: family)
      = distinctLodgements family := by
  unfold distinctLodgements
  apply distinctRecord_length_eq_of_mem_iff
  intro c
  simp only [List.flatMap_cons, List.mem_append,
    List.mem_flatMap]
  constructor
  · rintro (hc | ⟨r, hr, hcr⟩)
    · exact ⟨q, hq, hc⟩
    · exact ⟨r, hr, hcr⟩
  · rintro ⟨r, hr, hcr⟩
    exact Or.inr ⟨r, hr, hcr⟩

/-- Any positive number of copies of one
    presentation has the distinct count of
    that presentation alone: replay inflates
    the hub record linearly (Phase 159) and
    the distinct count not at all. -/
theorem replicate_distinct_invariant
    (q : QuorumPresentation) {n : Nat}
    (hn : 0 < n) :
    distinctLodgements (List.replicate n q)
      = (distinctRecord q.record).length := by
  unfold distinctLodgements
  apply distinctRecord_length_eq_of_mem_iff
  intro c
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hcr⟩
    rw [List.mem_replicate] at hr
    rcases hr with ⟨-, rfl⟩
    exact hcr
  · intro hc
    exact ⟨q, by
      rw [List.mem_replicate]
      exact ⟨by omega, rfl⟩, hc⟩

/-- The distinct count is live, not vacuous:
    every nonempty family has at least one
    distinct lodgement, since every member's
    record is nonempty. -/
theorem distinct_positive
    {family : List QuorumPresentation}
    (hne : family ≠ []) :
    0 < distinctLodgements family := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil
    family hne
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _
    q.verdict.2.1
  unfold distinctLodgements
  rw [List.length_pos_iff_exists_mem]
  exact ⟨c, mem_distinct_family.mpr ⟨q, hq, hc⟩⟩

/-- Headline hub accounting: a pairwise-agreeing
    nonempty family admits a hub overlapping
    every member whose record is the union, and
    the family's distinct count never exceeds
    that hub record's length, with every
    lodgement in the hub counted exactly once
    after deduplication. -/
theorem distinct_hub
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
      ∧ distinctLodgements family
        ≤ hub.record.length
      ∧ ∀ c ∈ hub.record,
          List.count c (distinctRecord hub.record)
            = 1 := by
  obtain ⟨hub, hover, hrec, -⟩ :=
    finite_family_hub hne hsame
  refine ⟨hub, hover, hrec, ?_, ?_⟩
  · unfold distinctLodgements
    rw [← hrec]
    exact distinctRecord_length_le hub.record
  · intro c hc
    rw [count_distinctRecord, ite_eq_left hc]

/-- Concretely: the party-1 presentation alone
    and listed twice both have distinct count
    one, while their hub records have lengths
    one and two — the distinct count sees
    through the replay that inflates the raw
    record. -/
theorem distinct_hub_concrete :
    ∃ p hub hub' : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ presentationsOverlap p hub
      ∧ presentationsOverlap p hub'
      ∧ hub.record.length = 1
      ∧ hub'.record.length = 2
      ∧ distinctLodgements [p] = 1
      ∧ distinctLodgements [p, p] = 1 := by
  obtain ⟨p, hub, hub', hp, hover, hover',
    -, -, hlen, hlen', -, -⟩ :=
    duplicate_hub_concrete
  have h1 : distinctLodgements [p] = 1 := by
    unfold distinctLodgements
    simp [hp, distinctRecord, insertDistinct]
  have h2 : distinctLodgements [p, p] = 1 := by
    rw [show [p, p] = p :: [p] from rfl,
      duplicate_distinct_invariant (by simp)]
    exact h1
  exact ⟨p, hub, hub', hp, hover, hover',
    hlen, hlen', h1, h2⟩
