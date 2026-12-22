import LodgedCommitmentGate

/-! Phase 150: Quorum-commitment gate — one
lodged commitment pins the roster; requiring
every party to lodge was stronger than needed.

Phase 149 required the lodged record's party
ids to be exactly `roster`: every roster party
lodges the committed base and hash no later
than the anchor tick. This phase audits which
part of that requirement is load-bearing. The
answer: only nonemptiness. A single on-roster
lodgement already fixes the base and hash, so
two presentations sharing the same nonempty
record present the identical roster
(`quorum_commitment_unique`), and every
Phase 149 verdict is a quorum verdict
(`quorum_of_lodged_commitment`). Conversely a
quorum verdict whose record happens to cover
the whole roster is exactly Phase 149
(`lodged_of_quorum_commitment_full`), so
Phase 149 is the full-coverage special case,
not a stronger pin.

Nonemptiness, by contrast, is load-bearing,
proved adversarially: with an empty record
every anchored roster fits some base and hash
chosen after the fact
(`empty_commitments_posthoc`, from Phase
149's `length_free_posthoc_fittable`), so an
empty record pins nothing and is rejected
outright (`empty_commitments_kills`). The
remaining conditions still bind individually:
a lodgement by an off-roster party, a late
lodgement, and a lodged base or hash
differing from the presented one each kill
the claim. Moving the anchor earlier
preserves the claim down to the latest
lodgement tick (`quorum_commitment_mono`).

Honest scope: that the record really was
lodged at those ticks with parties the
experimenter does not control, that no
further commitment was lodged off-record,
a real uncontrolled clock, really
independent parties, no off-roster
lodgement, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-149 TCB
remain benchmark TCB. `wideHash` is still a
toy polynomial fold, not a collision-
resistant digest. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- Adversarial boundary: with an empty lodged
    record, any two anchored rosters each fit
    some base and hash chosen after the fact.
    Nonemptiness is what pins the parameters;
    drop it and the record binds nothing. -/
theorem empty_commitments_posthoc
    {anchorTick : Nat} {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    (h₁ : anchoredRosterVerdict anchorTick r₁
      p₁ e₁)
    (h₂ : anchoredRosterVerdict anchorTick r₂
      p₂ e₂) :
    ∃ b₁ hh₁ b₂ hh₂ : Nat,
      lengthFreeRosterVerdict anchorTick b₁ hh₁
          r₁ p₁ e₁
      ∧ lengthFreeRosterVerdict anchorTick b₂ hh₂
          r₂ p₂ e₂ := by
  obtain ⟨b₁, hh₁, hf₁⟩ :=
    length_free_posthoc_fittable h₁
  obtain ⟨b₂, hh₂, hf₂⟩ :=
    length_free_posthoc_fittable h₂
  exact ⟨b₁, hh₁, b₂, hh₂, hf₁, hf₂⟩

/-- The quotable claim for a quorum-commitment
    registry: a Phase 148 length-free verdict
    whose base and hash were lodged, no later
    than the anchor tick, by at least one
    roster party — not necessarily every one. -/
def quorumCommitmentVerdict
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
  ∧ commitments ≠ []
  ∧ (∀ c ∈ commitments, c.1 ∈ roster)
  ∧ ∀ c ∈ commitments,
      c.2.1 ≤ anchorTick
      ∧ c.2.2.1 = committedBase
      ∧ c.2.2.2 = committedHash

/-- An empty roster fails, at any anchor tick,
    base, hash or lodged record. -/
theorem quorum_commitment_empty_roster_fails
    {anchorTick committedBase committedHash : Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)} :
    ¬ quorumCommitmentVerdict anchorTick
        committedBase committedHash [] parties
        entries commitments :=
  fun h => length_free_empty_roster_fails h.1

/-- Every quorum-commitment registry is itself
    a Phase 148 length-free verdict. -/
theorem length_free_of_quorum_commitment
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    (h : quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments) :
    lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster
      parties entries :=
  h.1

/-- Headline: two quorum presentations sharing
    the same lodged record present the
    identical roster, whatever anchor, base
    and hash parameters each presenter chose.
    One lodgement in the record already fixes
    the base and hash; Phase 148 uniqueness
    finishes. -/
theorem quorum_commitment_unique
    {t₁ t₂ b₁ b₂ hh₁ hh₂ : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    (h₁ : quorumCommitmentVerdict t₁ b₁ hh₁
      r₁ p₁ e₁ commitments)
    (h₂ : quorumCommitmentVerdict t₂ b₂ hh₂
      r₂ p₂ e₂ commitments) :
    r₁ = r₂ := by
  obtain ⟨c, hc⟩ :=
    List.exists_mem_of_ne_nil commitments h₁.2.1
  have hb : b₁ = b₂ :=
    (h₁.2.2.2 c hc).2.1.symm.trans
      (h₂.2.2.2 c hc).2.1
  have hhash : hh₁ = hh₂ :=
    (h₁.2.2.2 c hc).2.2.symm.trans
      (h₂.2.2.2 c hc).2.2
  subst hb
  subst hhash
  exact length_free_unique h₁.1 h₂.1

/-- Every Phase 149 full-coverage verdict is a
    quorum verdict: full coverage was more
    than the pin needed. -/
theorem quorum_of_lodged_commitment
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
    quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments := by
  refine ⟨h.1, ?_, ?_, h.2.2⟩
  · intro hC
    have hne : roster ≠ [] := fun hr =>
      length_free_empty_roster_fails
        (hr ▸ h.1)
    apply hne
    rw [← h.2.1, hC]
    rfl
  · intro c hc
    have : c.1 ∈ commitments.map Prod.fst :=
      List.mem_map_of_mem hc
    rwa [h.2.1] at this

/-- Conversely, a quorum verdict whose record
    covers exactly the roster is Phase 149:
    full coverage adds coverage, not pinning
    strength. -/
theorem lodged_of_quorum_commitment_full
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    (h : quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hfull : commitments.map Prod.fst = roster) :
    lodgedCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments :=
  ⟨h.1, hfull, h.2.2.2⟩

/-- One on-roster lodgement suffices: a single
    commitment, lodged no later than the
    anchor with the presented base and hash,
    makes the whole claim. -/
theorem single_lodgement_suffices
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {c : Nat × Nat × Nat × Nat}
    (h : lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster
      parties entries)
    (hid : c.1 ∈ roster)
    (htick : c.2.1 ≤ anchorTick)
    (hbase : c.2.2.1 = committedBase)
    (hhash : c.2.2.2 = committedHash) :
    quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries [c] :=
  ⟨h, by simp, by
    intro d hd
    simp at hd
    exact hd ▸ hid, by
    intro d hd
    simp at hd
    exact hd ▸ ⟨htick, hbase, hhash⟩⟩

/-- An empty record kills the claim: as
    `empty_commitments_posthoc` shows, it
    could have been fitted to any roster. -/
theorem empty_commitments_kills
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry} :
    ¬ quorumCommitmentVerdict anchorTick
        committedBase committedHash roster
        parties entries [] :=
  fun h => h.2.1 rfl

/-- A lodgement by an off-roster party kills
    the claim: only roster parties can pin
    the roster. -/
theorem quorum_off_roster_commitment_kills
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {c : Nat × Nat × Nat × Nat}
    (hc : c ∈ commitments)
    (hoff : c.1 ∉ roster) :
    ¬ quorumCommitmentVerdict anchorTick
        committedBase committedHash roster
        parties entries commitments :=
  fun h => hoff (h.2.2.1 c hc)

/-- A lodgement after the anchor tick kills
    the claim. -/
theorem quorum_late_commitment_kills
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
    ¬ quorumCommitmentVerdict anchorTick
        committedBase committedHash roster
        parties entries commitments :=
  fun h =>
    Nat.not_lt_of_ge (h.2.2.2 c hc).1 hlate

/-- A lodged base differing from the presented
    committed base kills the claim. -/
theorem quorum_lodged_base_mismatch_kills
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
    ¬ quorumCommitmentVerdict anchorTick
        committedBase committedHash roster
        parties entries commitments :=
  fun h => hne (h.2.2.2 c hc).2.1

/-- A lodged hash differing from the presented
    committed hash kills the claim. -/
theorem quorum_lodged_hash_mismatch_kills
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
    ¬ quorumCommitmentVerdict anchorTick
        committedBase committedHash roster
        parties entries commitments :=
  fun h => hne (h.2.2.2 c hc).2.2

/-- Any two lodgements in one presentation
    agree on base and hash. -/
theorem quorum_commitments_agree
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {c d : Nat × Nat × Nat × Nat}
    (h : quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hc : c ∈ commitments) (hd : d ∈ commitments) :
    c.2.2 = d.2.2 := by
  have h1 := h.2.2.2 c hc
  have h2 := h.2.2.2 d hd
  exact Prod.ext (h1.2.1.trans h2.2.1.symm)
    (h1.2.2.trans h2.2.2.symm)

/-- Every lodgement precedes every commit:
    lodgement tick ≤ anchor < commit. -/
theorem quorum_commitment_before_commit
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
    (h : quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hc : c ∈ commitments)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    c.2.1 < e.2.2.2.1 :=
  Nat.lt_of_le_of_lt (h.2.2.2 c hc).1
    (length_free_anchor_before_commit h.1 hp hm he)

/-- Hence every lodgement also precedes every
    run. -/
theorem quorum_commitment_before_run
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
    (h : quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hc : c ∈ commitments)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    c.2.1 < e.2.2.2.2.1 :=
  Nat.lt_of_le_of_lt (h.2.2.2 c hc).1
    (length_free_anchor_before_run h.1 hp hm he)

/-- Manifests still agree across parties. -/
theorem quorum_commitment_manifests_agree
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    {p q : Nat × List (Nat × List (Nat × Nat))}
    {a b : Nat × List (Nat × Nat)}
    (h : quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries commitments)
    (hp : p ∈ parties) (hq : q ∈ parties)
    (ha : a ∈ p.2) (hb : b ∈ q.2) :
    a.2 = b.2 :=
  length_free_manifests_agree h.1 hp hq ha hb

/-- Headline bound carries over. -/
theorem quorum_commitment_floor_bound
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
    (h : quorumCommitmentVerdict anchorTick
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

/-- Total budget carries over. -/
theorem quorum_commitment_total_budget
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
    (h : quorumCommitmentVerdict anchorTick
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
    but no further. -/
theorem quorum_commitment_mono
    {t t' committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {commitments :
      List (Nat × Nat × Nat × Nat)}
    (h : quorumCommitmentVerdict t committedBase
      committedHash roster parties entries
      commitments)
    (hle : t' ≤ t)
    (hticks : ∀ c ∈ commitments, c.2.1 ≤ t') :
    quorumCommitmentVerdict t' committedBase
      committedHash roster parties entries
      commitments :=
  ⟨length_free_mono h.1 hle, h.2.1, h.2.2.1,
    fun c hc =>
      ⟨hticks c hc, (h.2.2.2 c hc).2.1,
        (h.2.2.2 c hc).2.2⟩⟩

/-- Concretely: the Phase 148 registry passes
    quorum under base 100 and hash 70203 with
    only party 1's lodgement at tick 0 — the
    same single-lodgement record fails
    Phase 149's full coverage. An empty
    record, an off-roster party-3 lodgement,
    and a late party-1 lodgement each fail
    here. -/
theorem quorum_commitment_concrete :
    ∃ entries : List IndexedEntry,
      quorumCommitmentVerdict 0 100 70203 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(1, 0, 100, 70203)]
      ∧ ¬ lodgedCommitmentVerdict 0 100 70203
          [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(1, 0, 100, 70203)]
      ∧ ¬ quorumCommitmentVerdict 0 100 70203
          [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          []
      ∧ ¬ quorumCommitmentVerdict 0 100 70203
          [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(3, 0, 100, 70203)]
      ∧ ¬ quorumCommitmentVerdict 0 100 70203
          [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(1, 1, 100, 70203)] := by
  obtain ⟨entries, h148, -, -, -⟩ :=
    length_free_concrete
  refine ⟨entries,
    single_lodgement_suffices h148 (by decide)
      (by decide) rfl rfl,
    commitment_roster_mismatch_kills
      (by decide),
    empty_commitments_kills,
    quorum_off_roster_commitment_kills
      (c := (3, 0, 100, 70203)) (by simp)
      (by decide),
    quorum_late_commitment_kills
      (c := (1, 1, 100, 70203)) (by simp)
      (by decide)⟩
