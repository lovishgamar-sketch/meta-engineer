import RegroupHubGate

/-! Phase 159: Duplicate-hub gate — presenting
the same member twice cannot create or destroy
a hub, but it does inflate the hub's record:
existence is idempotent, accounting is not.

Phases 155-158 built hubs for finite families,
families of families, and regroupings, with
exact record accounting. This phase closes the
replay hole in that accounting: if a member
already in a family is presented again, a hub
overlapping every member of the enlarged family
exists iff one exists for the original family
(`duplicate_hub_iff`) — a repeat adds no new
agreement and removes none. But the constructed
hub's record is not idempotent: the repeated
member's whole record is carried again
(`duplicate_flatMap_record`,
`duplicate_hub_record`), so `n` copies of one
presentation give a hub record of length
`n * record.length` (`replicate_hub_record`),
with every lodgement counted `n` times over.
Duplication also cannot rescue a cross-fibre
family (`duplicate_no_rescue`): disagreeing
members stay disagreeing however often an
existing member is replayed. Concretely
(`duplicate_hub_concrete`), the party-1
presentation alone admits a hub carrying its
one lodgement once, while the same presentation
listed twice admits a hub carrying that
lodgement twice — same hub existence, doubled
accounting. So a hub record's length or counts
must never be read as a count of distinct
parties or distinct lodgements without a
separate distinctness check.

Honest scope: every hub here is a constructed
presentation, not evidence that any real party
ever presented a union or joint record, nor
that listed members are distinct parties rather
than one party presenting repeatedly; that every
lodgement really was lodged at that tick with a
party the experimenter does not control, that
no further commitment was lodged off-record,
that relay intermediaries are really
independent parties, a real uncontrolled clock,
complete lodged lists, collision-resistant
artefact hashes, a real frontier baseline, and
all Phase 130-158 TCB remain benchmark TCB.
`wideHash` is still a toy polynomial fold, not
a collision-resistant digest. The v1 proposer
is still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- Repeating a member repeats its whole record
    in the union: composition carries a replay
    verbatim, it does not deduplicate it. -/
theorem duplicate_flatMap_record
    (q : QuorumPresentation)
    (family : List QuorumPresentation) :
    (q :: q :: family).flatMap
        (fun r => r.record)
      = q.record ++ q.record
        ++ family.flatMap (fun r => r.record) := by
  simp [List.flatMap_cons]

/-- `n` copies of one presentation contribute
    `n` copies of its record to the union
    length: replay inflates accounting linearly,
    with no cap from the hub construction. -/
theorem replicate_flatMap_record_length
    (q : QuorumPresentation) (n : Nat) :
    ((List.replicate n q).flatMap
        (fun r => r.record)).length
      = n * q.record.length := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.replicate_succ,
        List.flatMap_cons, List.length_append,
        ih]
      rw [Nat.succ_mul]
      exact Nat.add_comm _ _

/-- Headline idempotence of existence: adding a
    repeat of a member already present neither
    creates nor destroys a common hub. A replay
    is not a new party and adds no agreement. -/
theorem duplicate_hub_iff
    {family : List QuorumPresentation}
    {q : QuorumPresentation}
    (hq : q ∈ family) :
    (∃ hub : QuorumPresentation,
      ∀ r ∈ q :: family,
        presentationsOverlap r hub)
    ↔ ∃ hub : QuorumPresentation,
        ∀ r ∈ family,
          presentationsOverlap r hub := by
  constructor
  · rintro ⟨hub, hover⟩
    exact ⟨hub, fun r hr =>
      hover r (List.mem_cons_of_mem q hr)⟩
  · rintro ⟨hub, hover⟩
    refine ⟨hub, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with h | hr
    · rw [h]; exact hover q hq
    · exact hover r hr

/-- But the constructed hub's record is not
    idempotent: one presentation listed twice
    admits a hub carrying its record twice, of
    twice the length, every lodgement counted
    twice. Existence repeats for free; accounting
    does not. -/
theorem duplicate_hub_record
    (q : QuorumPresentation) :
    ∃ hub : QuorumPresentation,
      presentationsOverlap q hub
      ∧ hub.record = q.record ++ q.record
      ∧ hub.record.length
        = 2 * q.record.length
      ∧ ∀ c, List.count c hub.record
          = 2 * List.count c q.record := by
  obtain ⟨hub, hover, hrec, -⟩ :=
    finite_family_hub (family := [q, q])
      (by simp)
      (fun a ha b hb => by
        simp at ha hb
        rcases ha with rfl | rfl <;>
          rcases hb with rfl | rfl <;>
          exact ⟨rfl, rfl, rfl⟩)
  have hrec' : hub.record
      = q.record ++ q.record := by
    rw [hrec]; simp
  refine ⟨hub, hover q (by simp), hrec', ?_,
    fun c => ?_⟩
  · rw [hrec', List.length_append]
    omega
  · rw [hrec', List.count_append]
    omega

/-- Any positive number of copies of one
    presentation admits a hub overlapping it
    whose record length is exactly the copy
    count times the record length: a hub record
    alone never bounds how often one party was
    replayed. -/
theorem replicate_hub_record
    (q : QuorumPresentation) {n : Nat}
    (hn : 0 < n) :
    ∃ hub : QuorumPresentation,
      presentationsOverlap q hub
      ∧ hub.record.length
        = n * q.record.length := by
  obtain ⟨hub, hover, hrec, -⟩ :=
    finite_family_hub
      (family := List.replicate n q)
      (by
        intro hnil
        have : (List.replicate n q).length
            = 0 := by rw [hnil]; rfl
        simp at this
        omega)
      (fun a ha b hb => by
        rw [List.mem_replicate] at ha hb
        rcases ha with ⟨-, rfl⟩
        rcases hb with ⟨-, rfl⟩
        exact ⟨rfl, rfl, rfl⟩)
  refine ⟨hub, hover q ?_, ?_⟩
  · rw [List.mem_replicate]
    exact ⟨by omega, rfl⟩
  · rw [hrec]
    exact replicate_flatMap_record_length q n

/-- Adversarial boundary: replaying an existing
    member cannot rescue a cross-fibre family.
    If two members disagree on the triple, the
    family with any member repeated still admits
    no common hub. -/
theorem duplicate_no_rescue
    {family : List QuorumPresentation}
    {a b q : QuorumPresentation}
    (ha : a ∈ family) (hb : b ∈ family)
    (hne : ¬ (a.roster = b.roster
      ∧ a.committedBase = b.committedBase
      ∧ a.committedHash = b.committedHash)) :
    ¬ ∃ hub : QuorumPresentation,
      ∀ r ∈ q :: family,
        presentationsOverlap r hub := by
  rintro ⟨hub, hover⟩
  exact hne (common_hub_pairwise_eq
    (fun r hr =>
      hover r (List.mem_cons_of_mem q hr))
    a ha b hb)

/-- Concretely: the party-1 presentation alone
    admits a hub carrying its lodgement once,
    and listed twice admits a hub carrying the
    same lodgement twice — identical hub
    existence, doubled length and count. A hub
    record is not a distinct-party count. -/
theorem duplicate_hub_concrete :
    ∃ p hub hub' : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ presentationsOverlap p hub
      ∧ presentationsOverlap p hub'
      ∧ hub.record = [(1, 0, 100, 70203)]
      ∧ hub'.record
        = [(1, 0, 100, 70203),
           (1, 0, 100, 70203)]
      ∧ hub.record.length = 1
      ∧ hub'.record.length = 2
      ∧ List.count (1, 0, 100, 70203)
          hub.record = 1
      ∧ List.count (1, 0, 100, 70203)
          hub'.record = 2 := by
  obtain ⟨p, _q, hp, -, -, -, -⟩ :=
    linked_concrete
  obtain ⟨hub, hover, hrec, -⟩ :=
    finite_family_hub (family := [p])
      (by simp)
      (fun a ha b hb => by
        simp at ha hb
        rcases ha with rfl
        rcases hb with rfl
        exact ⟨rfl, rfl, rfl⟩)
  obtain ⟨hub', hover', hrec', -, -⟩ :=
    duplicate_hub_record p
  have hh : hub.record
      = [(1, 0, 100, 70203)] := by
    rw [hrec]; simp [hp]
  have hh' : hub'.record
      = [(1, 0, 100, 70203),
         (1, 0, 100, 70203)] := by
    rw [hrec', hp]; rfl
  exact ⟨p, hub, hub', hp,
    hover p (by simp), hover', hh, hh',
    by rw [hh]; rfl, by rw [hh']; rfl,
    by rw [hh]; decide, by rw [hh']; decide⟩
