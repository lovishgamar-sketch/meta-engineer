import LengthFreeRosterGate

/-! Phase 149: Lodged-commitment gate — the
committed base and hash must themselves be
lodged, not chosen by the presenter.

Phase 148 pins the roster relative to a
committed base and hash, but those two values
were free parameters of the verdict: nothing
in the claim said they were fixed before the
presentation. That hole is real, and this
phase proves it adversarially first:
`length_free_posthoc_fittable` shows every
anchored roster can be fitted after the fact
with some base and hash making it a Phase 148
verdict — pick a base above every digit and
hash the roster you already have. So the
Phase 148 parameters alone pin nothing; only
a base and hash lodged before the fact do.

`lodgedCommitmentVerdict anchorTick
committedBase committedHash roster parties
entries commitments` therefore adds the lodged
record: `commitments` is a list of
`(partyId, tick, base, hash)` lodgements
whose party ids are exactly `roster` (no
party's commitment discarded, none added),
every lodgement tick is no later than the
anchor tick (so before every manifest
lodgement, commit and run), and every lodged
base and hash equals the presented committed
base and hash. Headline
(`lodged_commitment_unique`): two lodged
presentations sharing the same lodged record
present the identical roster even if their
presented anchor, base and hash parameters
differ — the record, not the presenter, fixes
the base and hash, and Phase 148 uniqueness
finishes. A late lodgement, a lodged base or
hash differing from the presented one, and a
missing or extra party commitment each kill
the claim, while the same registry still
passes Phase 148. Moving the anchor earlier
preserves the claim only down to the latest
lodgement tick (`lodged_commitment_mono`) —
unlike Phase 148, the anchor cannot move
before the commitment it anchors.

Honest scope: that the lodged record really
was lodged at those ticks with parties the
experimenter does not control, that no
further commitment was lodged off-record,
a real uncontrolled clock, really
independent parties, no off-roster
lodgement, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-148 TCB
remain benchmark TCB. `wideHash` is still a
toy polynomial fold, not a collision-
resistant digest. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- Some base exceeds every digit of any
    roster: the presenter can always choose
    one after seeing the roster. -/
theorem exists_base_gt_digits (r : List Nat) :
    ∃ base : Nat, ∀ x ∈ r, x + 1 < base := by
  induction r with
  | nil => exact ⟨2, by simp⟩
  | cons x xs ih =>
    obtain ⟨base, hbase⟩ := ih
    refine ⟨max base (x + 2), ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · have h := Nat.le_max_right base (y + 2)
      omega
    · have h1 := hbase y hy
      have h2 := Nat.le_max_left base (x + 2)
      omega

/-- The wide hash is never zero: the fold
    starts at 7 and every digit adds at
    least 1. -/
theorem wideHash_pos (base : Nat)
    (r : List Nat) : 0 < wideHash base r := by
  have key : ∀ (r : List Nat) (a : Nat),
      0 < a →
      0 < r.foldl
        (fun acc x => acc * base + (x + 1)) a := by
    intro r
    induction r with
    | nil => intro a ha; simpa using ha
    | cons x xs ih =>
      intro a ha
      simp only [List.foldl_cons]
      exact ih _ (by omega)
  exact key r 7 (by decide)

/-- Adversarial boundary: Phase 148's
    committed base and hash, as bare
    parameters, pin nothing. Every anchored
    roster is a length-free verdict for some
    base and hash chosen after the roster is
    known. The values must be lodged before
    the fact to bind anything. -/
theorem length_free_posthoc_fittable
    {anchorTick : Nat} {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : anchoredRosterVerdict anchorTick roster
      parties entries) :
    ∃ committedBase committedHash : Nat,
      lengthFreeRosterVerdict anchorTick
        committedBase committedHash roster
        parties entries := by
  obtain ⟨base, hbase⟩ := exists_base_gt_digits roster
  exact ⟨base, wideHash base roster, h, rfl,
    Nat.ne_of_gt (wideHash_pos base roster),
    hbase⟩

/-- The quotable claim for a lodged-commitment
    registry: a Phase 148 length-free verdict
    whose base and hash were lodged by every
    roster party, no later than the anchor
    tick, with no party's lodgement discarded
    or added. -/
def lodgedCommitmentVerdict
    (anchorTick committedBase committedHash : Nat)
    (roster : List Nat)
    (parties :
      List (Nat × List (Nat × List (Nat × Nat))))
    (entries : List IndexedEntry)
    (commitments :
      List (Nat × Nat × Nat × Nat)) : Prop :=
  lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster
      parties entries
  ∧ commitments.map Prod.fst = roster
  ∧ ∀ c ∈ commitments,
      c.2.1 ≤ anchorTick
      ∧ c.2.2.1 = committedBase
      ∧ c.2.2.2 = committedHash

/-- An empty roster fails, at any anchor tick,
    base, hash or lodged record. -/
theorem lodged_commitment_empty_roster_fails
    {anchorTick committedBase committedHash : Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)} :
    ¬ lodgedCommitmentVerdict anchorTick
        committedBase committedHash [] parties
        entries commitments :=
  fun h => length_free_empty_roster_fails h.1

/-- Every lodged-commitment registry is itself
    a Phase 148 length-free verdict. -/
theorem length_free_of_lodged_commitment
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    (h : lodgedCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments) :
    lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster
      parties entries :=
  h.1

/-- Headline: two lodged presentations sharing
    the same lodged record present the
    identical roster, whatever anchor, base
    and hash parameters each presenter chose.
    The record fixes the base and hash; the
    presenter cannot refit them. -/
theorem lodged_commitment_unique
    {t₁ t₂ b₁ b₂ hh₁ hh₂ : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    (h₁ : lodgedCommitmentVerdict t₁ b₁ hh₁
      r₁ p₁ e₁ commitments)
    (h₂ : lodgedCommitmentVerdict t₂ b₂ hh₂
      r₂ p₂ e₂ commitments) :
    r₁ = r₂ := by
  have hne : r₁ ≠ [] := fun h => by
    subst h
    exact length_free_empty_roster_fails h₁.1
  have hC : commitments ≠ [] := by
    intro hC
    apply hne
    rw [← h₁.2.1, hC]
    rfl
  obtain ⟨c, hc⟩ :=
    List.exists_mem_of_ne_nil commitments hC
  have hb : b₁ = b₂ :=
    (h₁.2.2 c hc).2.1.symm.trans (h₂.2.2 c hc).2.1
  have hhash : hh₁ = hh₂ :=
    (h₁.2.2 c hc).2.2.symm.trans (h₂.2.2 c hc).2.2
  subst hb
  subst hhash
  exact length_free_unique h₁.1 h₂.1

/-- Any two lodgements in one presentation
    agree on base and hash. -/
theorem lodged_commitments_agree
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {c d : Nat × Nat × Nat × Nat}
    (h : lodgedCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hc : c ∈ commitments) (hd : d ∈ commitments) :
    c.2.2 = d.2.2 := by
  have h1 := h.2.2 c hc
  have h2 := h.2.2 d hd
  exact Prod.ext (h1.2.1.trans h2.2.1.symm)
    (h1.2.2.trans h2.2.2.symm)

/-- A lodgement after the anchor tick kills
    the claim: that commitment could have
    been fitted to the surviving roster. -/
theorem late_commitment_kills
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {c : Nat × Nat × Nat × Nat}
    (hc : c ∈ commitments)
    (hlate : anchorTick < c.2.1) :
    ¬ lodgedCommitmentVerdict anchorTick
        committedBase committedHash roster
        parties entries commitments :=
  fun h =>
    Nat.not_lt_of_ge (h.2.2 c hc).1 hlate

/-- A lodged base differing from the presented
    committed base kills the claim. -/
theorem lodged_base_mismatch_kills
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {c : Nat × Nat × Nat × Nat}
    (hc : c ∈ commitments)
    (hne : c.2.2.1 ≠ committedBase) :
    ¬ lodgedCommitmentVerdict anchorTick
        committedBase committedHash roster
        parties entries commitments :=
  fun h => hne (h.2.2 c hc).2.1

/-- A lodged hash differing from the presented
    committed hash kills the claim. -/
theorem lodged_hash_mismatch_kills
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {c : Nat × Nat × Nat × Nat}
    (hc : c ∈ commitments)
    (hne : c.2.2.2 ≠ committedHash) :
    ¬ lodgedCommitmentVerdict anchorTick
        committedBase committedHash roster
        parties entries commitments :=
  fun h => hne (h.2.2 c hc).2.2

/-- A missing or extra party commitment kills
    the claim: the lodged ids must be exactly
    the roster. -/
theorem commitment_roster_mismatch_kills
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    (hne : commitments.map Prod.fst ≠ roster) :
    ¬ lodgedCommitmentVerdict anchorTick
        committedBase committedHash roster
        parties entries commitments :=
  fun h => hne h.2.1

/-- The lodged ids are duplicate-free, since
    they are exactly the roster. -/
theorem lodged_commitment_ids_nodup
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    (h : lodgedCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments) :
    (commitments.map Prod.fst).Nodup := by
  rw [h.2.1]
  exact h.1.1.1.2.2

/-- Every lodgement precedes every commit:
    lodgement tick ≤ anchor < commit. -/
theorem lodged_commitment_before_commit
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {c : Nat × Nat × Nat × Nat}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lodgedCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hc : c ∈ commitments)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    c.2.1 < e.2.2.2.1 :=
  Nat.lt_of_le_of_lt (h.2.2 c hc).1
    (length_free_anchor_before_commit h.1 hp hm he)

/-- Hence every lodgement also precedes every
    run. -/
theorem lodged_commitment_before_run
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {c : Nat × Nat × Nat × Nat}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lodgedCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hc : c ∈ commitments)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    c.2.1 < e.2.2.2.2.1 :=
  Nat.lt_of_le_of_lt (h.2.2 c hc).1
    (length_free_anchor_before_run h.1 hp hm he)

/-- Manifests still agree across parties. -/
theorem lodged_commitment_manifests_agree
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {p q : Nat × List (Nat × List (Nat × Nat))}
    {a b : Nat × List (Nat × Nat)}
    (h : lodgedCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hp : p ∈ parties) (hq : q ∈ parties)
    (ha : a ∈ p.2) (hb : b ∈ q.2) :
    a.2 = b.2 :=
  length_free_manifests_agree h.1 hp hq ha hb

/-- Headline bound carries over via any one
    roster party's lodgement. -/
theorem lodged_commitment_floor_bound
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lodgedCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          ((((entries.map Prod.snd).map
            (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length :=
  length_free_floor_bound h.1 hp hm he

/-- Total budget carries over via any one
    roster party's lodgement. -/
theorem lodged_commitment_total_budget
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lodgedCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    registryTotalBudget
        ((((entries.map Prod.snd).map
          (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.budget) :=
  length_free_total_budget h.1 hp hm he

/-- Moving the anchor earlier preserves the
    claim down to the latest lodgement tick,
    but no further: the anchor cannot move
    before the commitment it anchors. -/
theorem lodged_commitment_mono
    {t t' committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    (h : lodgedCommitmentVerdict t committedBase
      committedHash roster parties entries
      commitments)
    (hle : t' ≤ t)
    (hticks : ∀ c ∈ commitments, c.2.1 ≤ t') :
    lodgedCommitmentVerdict t' committedBase
      committedHash roster parties entries
      commitments :=
  ⟨length_free_mono h.1 hle, h.2.1,
    fun c hc =>
      ⟨hticks c hc, (h.2.2 c hc).2.1,
        (h.2.2 c hc).2.2⟩⟩

/-- Concretely: the Phase 148 registry passes
    lodged under base 100 and hash 70203 when
    both roster parties lodged that commitment
    at tick 0. The same registry still passes
    Phase 148, yet fails here if party 2's
    lodgement is late (tick 1), if party 2
    lodged a different hash, or if party 2's
    commitment is missing entirely. -/
theorem lodged_commitment_concrete :
    ∃ entries : List IndexedEntry,
      lodgedCommitmentVerdict 0 100 70203 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(1, 0, 100, 70203), (2, 0, 100, 70203)]
      ∧ lengthFreeRosterVerdict 0 100 70203 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
      ∧ ¬ lodgedCommitmentVerdict 0 100 70203
          [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(1, 0, 100, 70203), (2, 1, 100, 70203)]
      ∧ ¬ lodgedCommitmentVerdict 0 100 70203
          [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(1, 0, 100, 70203), (2, 0, 100, 70204)]
      ∧ ¬ lodgedCommitmentVerdict 0 100 70203
          [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(1, 0, 100, 70203)] := by
  obtain ⟨entries, h148, -, -, -⟩ :=
    length_free_concrete
  refine ⟨entries, ⟨h148, by decide, ?_⟩, h148,
    late_commitment_kills
      (c := (2, 1, 100, 70203)) (by simp)
      (by decide),
    lodged_hash_mismatch_kills
      (c := (2, 0, 100, 70204)) (by simp)
      (by decide),
    commitment_roster_mismatch_kills
      (by decide)⟩
  intro c hc
  simp at hc
  rcases hc with rfl | rfl <;> decide
