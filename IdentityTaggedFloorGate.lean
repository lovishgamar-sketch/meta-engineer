import DedupClaimGate

/-! Phase 240: Identity-tagged floor gate — fixing
the collapse limit Phase 238 honestly left open.

Phase 238's `dedupEarnedFloor` removes exact
repeats, but trial records carry no identity
beyond scores and accepted tasks, so two genuinely
distinct trials that record identically collapse
into one and the quote is conservative. Phase 240
gives each trial an identity tag (`Nat × Trial`)
and deduplicates by tag, first occurrence wins
(`dedupById`). The kept tags are distinct
(`dedupById_ids_nodup`). Appending only trials
whose tags already appeared buys exactly nothing
(`taggedEarnedFloor_append_seen`), so duplicating
the whole run (`taggedEarnedFloor_duplicate`) and
replicating one tagged trial
(`taggedEarnedFloor_replicate`) are neutral, and a
later record reusing a tag cannot replace the
first (`taggedEarnedFloor_first_wins`) — tag reuse
is inert, not an overwrite channel. When tags are
already distinct nothing is dropped, so the tagged
floor is the raw floor and dominates the
record-deduplicated quote
(`dedupEarnedFloor_le_tagged_of_nodup_ids`).

Honest limit, proved concretely: two distinct tags
carrying the identical Phase 237 winning record
earn tagged floor 8, where record deduplication
quotes 7; the same tag twice earns 7
(`tagged_floor_concrete`). The tag is only as
honest as whoever assigns it: this proves padding
and overwrite resistance given tags, not that tags
were assigned one-per-real-trial. Tag assignment,
coverage truth, sealed tasks, honest spend,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB.
The v1 proposer is still synthetic, not a frontier
LLM, no such trial has run against one, and no
lower-cost, margin, or superiority claim is made. -/

/-- A trial carrying an identity tag. -/
abbrev TaggedTrial := Nat × Trial

/-- Keep the first occurrence of each tag; drop
    later records whose tag was already seen. -/
def dedupByIdGo :
    List Nat → List TaggedTrial → List TaggedTrial
  | _, [] => []
  | seen, p :: rest =>
    if p.1 ∈ seen then dedupByIdGo seen rest
    else p :: dedupByIdGo (p.1 :: seen) rest

/-- Deduplicate a tagged run by identity tag. -/
def dedupById (l : List TaggedTrial) :
    List TaggedTrial :=
  dedupByIdGo [] l

/-- The identity-tagged floor: the earned floor of
    the first record kept per tag. -/
def taggedEarnedFloor (l : List TaggedTrial) :
    Nat :=
  earnedFloor ((dedupById l).map Prod.snd)

/-- If every tag was already seen, nothing is
    kept. -/
theorem dedupByIdGo_eq_nil_of_all_seen
    {seen : List Nat} {l : List TaggedTrial}
    (h : ∀ p ∈ l, p.1 ∈ seen) :
    dedupByIdGo seen l = [] := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [dedupByIdGo,
      ite_eq_left (h p (by simp))]
    exact ih (fun q hq =>
      h q (List.mem_cons_of_mem p hq))

/-- Appending records whose tags are already seen
    or already present changes nothing kept. -/
theorem dedupByIdGo_append_subset
    {seen : List Nat}
    {l extra : List TaggedTrial}
    (h : ∀ p ∈ extra,
      p.1 ∈ seen ∨ ∃ q ∈ l, q.1 = p.1) :
    dedupByIdGo seen (l ++ extra)
      = dedupByIdGo seen l := by
  induction l generalizing seen with
  | nil =>
    simp only [List.nil_append]
    exact dedupByIdGo_eq_nil_of_all_seen
      (fun p hp => (h p hp).elim id
        (fun ⟨q, hq, _⟩ => absurd hq
          (by simp)))
  | cons a rest ih =>
    simp only [List.cons_append, dedupByIdGo]
    by_cases ha : a.1 ∈ seen
    · rw [ite_eq_left ha, ite_eq_left ha]
      apply ih
      intro p hp
      rcases h p hp with hseen | ⟨q, hq, hqp⟩
      · exact Or.inl hseen
      · rcases List.mem_cons.mp hq with rfl | hqr
        · exact Or.inl (hqp ▸ ha)
        · exact Or.inr ⟨q, hqr, hqp⟩
    · rw [ite_eq_right ha, ite_eq_right ha]
      congr 1
      apply ih
      intro p hp
      rcases h p hp with hseen | ⟨q, hq, hqp⟩
      · exact Or.inl (List.mem_cons_of_mem _ hseen)
      · rcases List.mem_cons.mp hq with rfl | hqr
        · exact Or.inl (by simp [hqp])
        · exact Or.inr ⟨q, hqr, hqp⟩

/-- Kept tags are distinct and none was seen
    before the run started. -/
theorem nodup_map_fst_dedupByIdGo
    (seen : List Nat) (l : List TaggedTrial) :
    ((dedupByIdGo seen l).map Prod.fst).Nodup
    ∧ ∀ x ∈ (dedupByIdGo seen l).map Prod.fst,
        x ∉ seen := by
  induction l generalizing seen with
  | nil => exact ⟨by simp [dedupByIdGo],
      by simp [dedupByIdGo]⟩
  | cons a rest ih =>
    by_cases ha : a.1 ∈ seen
    · simp only [dedupByIdGo, ite_eq_left ha]
      exact ih seen
    · simp only [dedupByIdGo, ite_eq_right ha,
        List.map_cons]
      obtain ⟨hnd, hnot⟩ := ih (a.1 :: seen)
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        exact hnot a.1 hm (by simp)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact fun hxs =>
            hnot x hx' (List.mem_cons_of_mem _ hxs)

/-- The tags kept by deduplication are distinct:
    no identity is counted twice. -/
theorem dedupById_ids_nodup
    (l : List TaggedTrial) :
    ((dedupById l).map Prod.fst).Nodup :=
  (nodup_map_fst_dedupByIdGo [] l).1

/-- A run whose tags are already distinct and
    unseen is kept whole: nothing is dropped. -/
theorem dedupByIdGo_eq_self_of_nodup
    {seen : List Nat} {l : List TaggedTrial}
    (hseen : ∀ p ∈ l, p.1 ∉ seen)
    (hnd : (l.map Prod.fst).Nodup) :
    dedupByIdGo seen l = l := by
  induction l generalizing seen with
  | nil => rfl
  | cons a rest ih =>
    have ha : a.1 ∉ seen := hseen a (by simp)
    simp only [dedupByIdGo, ite_eq_right ha]
    congr 1
    apply ih
    · intro p hp
      simp only [List.mem_cons, not_or]
      refine ⟨?_, hseen p (List.mem_cons_of_mem a hp)⟩
      intro hpa
      have hnd' := (List.nodup_cons.mp
        (show (a.1 :: rest.map Prod.fst).Nodup
          from hnd)).1
      exact hnd' (hpa ▸ List.mem_map.mpr
        ⟨p, hp, rfl⟩)
    · exact (List.nodup_cons.mp
        (show (a.1 :: rest.map Prod.fst).Nodup
          from hnd)).2

/-- Appending only records whose tags already
    appeared buys exactly nothing. -/
theorem taggedEarnedFloor_append_seen
    {l extra : List TaggedTrial}
    (h : ∀ p ∈ extra, ∃ q ∈ l, q.1 = p.1) :
    taggedEarnedFloor (l ++ extra)
      = taggedEarnedFloor l := by
  unfold taggedEarnedFloor dedupById
  rw [dedupByIdGo_append_subset
    (fun p hp => Or.inr (h p hp))]

/-- Duplicating the whole tagged run buys exactly
    nothing. -/
theorem taggedEarnedFloor_duplicate
    (l : List TaggedTrial) :
    taggedEarnedFloor (l ++ l)
      = taggedEarnedFloor l :=
  taggedEarnedFloor_append_seen
    (fun p hp => ⟨p, hp, rfl⟩)

/-- Any positive number of copies of one tagged
    trial earns exactly the minimum of its two
    counts: replication is fully neutralised. -/
theorem taggedEarnedFloor_replicate
    {n : Nat} (hn : 0 < n) (p : TaggedTrial) :
    taggedEarnedFloor (List.replicate n p)
      = min p.2.system.accepted
          p.2.baseline.accepted := by
  cases n with
  | zero => exact absurd hn (by simp)
  | succ m =>
    have hgo : dedupByIdGo [p.1]
        (List.replicate m p) = [] :=
      dedupByIdGo_eq_nil_of_all_seen
        (fun q hq => by
          have : q = p :=
            (List.mem_replicate.mp hq).2
          simp [this])
    unfold taggedEarnedFloor dedupById
    simp only [List.replicate_succ, dedupByIdGo,
      List.not_mem_nil, ite_false, hgo,
      List.map_cons, List.map_nil]
    exact earnedFloor_singleton p.2

/-- With distinct tags nothing collapses, so the
    tagged floor dominates the record-deduplicated
    quote of Phase 238. -/
theorem dedupEarnedFloor_le_tagged_of_nodup_ids
    {l : List TaggedTrial}
    (hnd : (l.map Prod.fst).Nodup) :
    dedupEarnedFloor (l.map Prod.snd)
      ≤ taggedEarnedFloor l := by
  have hkeep : dedupById l = l :=
    dedupByIdGo_eq_self_of_nodup
      (fun p _ => by simp) hnd
  unfold taggedEarnedFloor
  rw [hkeep]
  exact dedupEarnedFloor_le_raw _

/-- First occurrence wins: a later record reusing
    a tag cannot replace the record already kept,
    so tag reuse is not an overwrite channel. -/
theorem taggedEarnedFloor_first_wins
    (id : Nat) (tr tr' : Trial) :
    taggedEarnedFloor [(id, tr), (id, tr')]
      = min tr.system.accepted
          tr.baseline.accepted := by
  unfold taggedEarnedFloor dedupById
  simp [dedupByIdGo, earnedFloor_singleton]

/-- Honest limit, concretely: two distinct tags
    carrying the identical winning record earn
    tagged floor 8 where record deduplication
    quotes 7; the same tag twice earns 7. Identity
    fixes the collapse, given honest tags. -/
theorem tagged_floor_concrete :
    taggedEarnedFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (2, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 8
    ∧ taggedEarnedFloor
        [(1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩),
         (1, ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩)]
      = 7
    ∧ dedupEarnedFloor
        [⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩,
         ⟨⟨8, 8, 0, 8, 100, 10, 18⟩,
            ⟨7, 8, 0, 8, 100, 10, 18⟩,
            [1, 2, 3, 4, 5, 6, 7, 8]⟩]
      = 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

#print axioms dedupByIdGo_eq_nil_of_all_seen
#print axioms dedupByIdGo_append_subset
#print axioms nodup_map_fst_dedupByIdGo
#print axioms dedupById_ids_nodup
#print axioms dedupByIdGo_eq_self_of_nodup
#print axioms taggedEarnedFloor_append_seen
#print axioms taggedEarnedFloor_duplicate
#print axioms taggedEarnedFloor_replicate
#print axioms dedupEarnedFloor_le_tagged_of_nodup_ids
#print axioms taggedEarnedFloor_first_wins
#print axioms tagged_floor_concrete
