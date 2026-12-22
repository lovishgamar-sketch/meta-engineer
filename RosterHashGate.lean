import AnchoredRosterGate

/-! Phase 145: Roster-hash gate — the anchored
roster is the roster presented.

Phase 144 anchored the roster in time, but the
anchor was only a tick: nothing bound that tick
to the roster's contents. Anchor "a roster" at
tick 0, lodge with parties 1, 2 and 3, discard
party 3, then present roster `[1, 2]` claiming
it is the anchored one — the tick is early, so
Phase 144 still passes. An early tick attached
to no particular roster binds nothing.

This phase binds content to anchor.
`rosterHashVerdict anchorTick committedHash
roster parties entries` requires a Phase 144
anchored-roster verdict, `rosterHash roster =
committedHash`, and `committedHash ≠ 0` (zero
is the unbound placeholder, not a hash).
`rosterHash` is a fixed polynomial fold over the
roster ids, so order and membership both feed
the digest. Proved: an empty roster fails, a
roster whose hash differs from the committed
hash kills the claim (`swapped_roster_kills`),
a zero committed hash kills it
(`zero_roster_hash_kills`), the anchor still
precedes every commit and run, manifests agree,
ids stay duplicate-free, the Phase 144 bounds
carry over, and moving the anchor earlier
preserves the claim. Concretely
(`roster_hash_concrete`): the Phase 144
registry passes with the true hash of `[1, 2]`,
while presenting the same parties, entries and
anchor tick under a different committed hash —
the shape left by anchoring one roster and
presenting another — still passes Phase 144 yet
fails here.

Honest scope: `rosterHash` is a toy polynomial
fold, not a collision-resistant digest; that
the committed hash really was published at the
anchor tick to a party the experimenter does
not control, a real uncontrolled clock, really
independent parties, no off-roster lodgement,
complete lodged lists, collision-resistant
hashes of the artefacts, a real frontier
baseline, and all Phase 130-144 TCB remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- Fixed digest of a roster: a polynomial fold
    over the party ids, so both membership and
    order feed the value. A label here; real
    collision resistance is TCB. -/
def rosterHash (roster : List Nat) : Nat :=
  roster.foldl (fun acc x => acc * 31 + (x + 1)) 7

/-- The quotable claim for a roster-hash
    registry: a Phase 144 anchored-roster
    verdict whose presented roster hashes to
    exactly the committed, non-zero hash — the
    roster anchored early is the roster
    presented. -/
def rosterHashVerdict
    (anchorTick committedHash : Nat)
    (roster : List Nat)
    (parties :
      List (Nat × List (Nat × List (Nat × Nat))))
    (entries : List IndexedEntry) : Prop :=
  anchoredRosterVerdict anchorTick roster
      parties entries
  ∧ rosterHash roster = committedHash
  ∧ committedHash ≠ 0

/-- An empty roster hashes to nothing quotable,
    at any anchor tick or committed hash. -/
theorem roster_hash_empty_roster_fails
    {anchorTick committedHash : Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry} :
    ¬ rosterHashVerdict anchorTick committedHash
        [] parties entries :=
  fun h => anchored_roster_empty_roster_fails h.1

/-- Every roster-hash registry is itself a
    Phase 144 anchored-roster verdict. -/
theorem anchored_roster_of_roster_hash
    {anchorTick committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : rosterHashVerdict anchorTick
      committedHash roster parties entries) :
    anchoredRosterVerdict anchorTick roster
        parties entries :=
  h.1

/-- The presented roster hashes to the committed
    hash. -/
theorem roster_hash_eq_committed
    {anchorTick committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : rosterHashVerdict anchorTick
      committedHash roster parties entries) :
    rosterHash roster = committedHash :=
  h.2.1

/-- Headline: a roster whose hash differs from
    the committed hash kills the claim — that
    is not the roster that was anchored, however
    early the anchor tick is. -/
theorem swapped_roster_kills
    {anchorTick committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (hne : rosterHash roster ≠ committedHash) :
    ¬ rosterHashVerdict anchorTick committedHash
        roster parties entries :=
  fun h => hne h.2.1

/-- Zero is the unbound placeholder, not a hash:
    a zero committed hash kills the claim. -/
theorem zero_roster_hash_kills
    {anchorTick : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry} :
    ¬ rosterHashVerdict anchorTick 0 roster
        parties entries :=
  fun h => h.2.2 rfl

/-- Two presentations under one committed hash
    present rosters with equal digests: the
    anchor pins the digest, whatever roster
    realises it. -/
theorem roster_hash_unique_digest
    {t₁ t₂ committedHash : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    (h₁ : rosterHashVerdict t₁ committedHash r₁
      p₁ e₁)
    (h₂ : rosterHashVerdict t₂ committedHash r₂
      p₂ e₂) :
    rosterHash r₁ = rosterHash r₂ :=
  h₁.2.1.trans h₂.2.1.symm

/-- The anchor still precedes every commit. -/
theorem roster_hash_anchor_before_commit
    {anchorTick committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : rosterHashVerdict anchorTick
      committedHash roster parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    anchorTick < e.2.2.2.1 :=
  anchored_roster_anchor_before_commit h.1 hp
    hm he

/-- Hence the anchor also precedes every run. -/
theorem roster_hash_anchor_before_run
    {anchorTick committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : rosterHashVerdict anchorTick
      committedHash roster parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    anchorTick < e.2.2.2.2.1 :=
  anchored_roster_anchor_before_run h.1 hp hm he

/-- Manifests still agree across parties. -/
theorem roster_hash_manifests_agree
    {anchorTick committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p q : Nat × List (Nat × List (Nat × Nat))}
    {a b : Nat × List (Nat × Nat)}
    (h : rosterHashVerdict anchorTick
      committedHash roster parties entries)
    (hp : p ∈ parties) (hq : q ∈ parties)
    (ha : a ∈ p.2) (hb : b ∈ q.2) :
    a.2 = b.2 :=
  anchored_roster_manifests_agree h.1 hp hq ha hb

/-- Presented party ids are still
    duplicate-free. -/
theorem roster_hash_party_ids_nodup
    {anchorTick committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : rosterHashVerdict anchorTick
      committedHash roster parties entries) :
    (parties.map Prod.fst).Nodup :=
  anchored_roster_party_ids_nodup h.1

/-- Headline bound carries over via any one
    roster party's lodgement. -/
theorem roster_hash_floor_bound
    {anchorTick committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : rosterHashVerdict anchorTick
      committedHash roster parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          ((((entries.map Prod.snd).map
            (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length :=
  anchored_roster_floor_bound h.1 hp hm he

/-- Total budget carries over via any one
    roster party's lodgement. -/
theorem roster_hash_total_budget
    {anchorTick committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : rosterHashVerdict anchorTick
      committedHash roster parties entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    registryTotalBudget
        ((((entries.map Prod.snd).map
          (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.budget) :=
  anchored_roster_total_budget h.1 hp hm he

/-- Moving the anchor earlier preserves the
    claim: the hash binding is untouched. -/
theorem roster_hash_mono
    {t t' committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : rosterHashVerdict t committedHash roster
      parties entries)
    (hle : t' ≤ t) :
    rosterHashVerdict t' committedHash roster
        parties entries :=
  ⟨anchored_roster_mono h.1 hle, h.2.1, h.2.2⟩

/-- Concretely: the Phase 144 registry passes
    under the true hash of roster `[1, 2]`
    (6792). The same parties, entries and anchor
    tick under committed hash 6793 — the shape
    left by anchoring one roster and presenting
    another — still passes Phase 144 yet fails
    here, as does the zero placeholder. -/
theorem roster_hash_concrete :
    ∃ entries : List IndexedEntry,
      rosterHashVerdict 0 6792 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ anchoredRosterVerdict 0 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ ¬ rosterHashVerdict 0 6793 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ ¬ rosterHashVerdict 0 0 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries := by
  obtain ⟨entries, h144, -, -⟩ :=
    anchored_roster_concrete
  refine ⟨entries, ⟨h144, by decide, by decide⟩,
    h144, ?_, zero_roster_hash_kills⟩
  exact swapped_roster_kills (by decide)
