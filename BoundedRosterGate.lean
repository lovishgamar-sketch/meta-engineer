import RosterHashGate

/-! Phase 146: Bounded-roster gate — the roster
hash actually pins the roster.

Phase 145 bound the presented roster to a
committed hash, but `rosterHash` is a polynomial
fold with unbounded digits: the digit fed at each
step is `x + 1` for party id `x`, and nothing
stops a digit from carrying into the next base-31
place. Concretely `rosterHash [1, 2] = 6792` and
`rosterHash [0, 33] = 6792` — two different
rosters, one committed hash. An experimenter who
anchored roster `[1, 2]` could present roster
`[0, 33]` under the same committed hash and
Phase 145 would still pass: the hash pins a
digest, not a roster.

This phase closes the carry. `boundedRosterVerdict
anchorTick committedHash committedLength roster
parties entries` requires a Phase 145 verdict,
every roster id `< 30` (so every digit `x + 1`
lies in `1..30`, strictly below the base 31 — no
digit can carry), and `roster.length =
committedLength`. Under those two extra bindings
the digest is injective: `rosterHash_inj_of_bounded`
proves two bounded rosters of equal length with
equal hashes are the same roster, by peeling the
last digit with `% 31` and the prefix hash with
`/ 31`. Hence two bounded presentations under one
committed hash and length present the identical
roster (`bounded_roster_unique`) — not merely
equal digests as in Phase 145. An id `≥ 30` kills
the claim (`unbounded_id_kills`), as does a length
mismatch (`roster_length_mismatch_kills`); the
anchor still precedes every commit and run,
manifests agree, ids stay duplicate-free, the
Phase 145 bounds carry over, and moving the anchor
earlier preserves the claim. Concretely
(`bounded_roster_concrete`): the Phase 145
registry passes bounded under hash 6792 and length
2, the colliding roster `[0, 33]` hashes to the
same 6792 yet fails here at any parties/entries,
and length 3 kills the true roster.

Honest scope: ids are still labels — that id 33
is really a different party from ids 1 and 2, that
the committed hash and length really were
published at the anchor tick to a party the
experimenter does not control, a real uncontrolled
clock, really independent parties, no off-roster
lodgement, complete lodged lists,
collision-resistant hashes of the artefacts, a
real frontier baseline, and all Phase 130-145 TCB
remain benchmark TCB. The bound `< 30` also caps
this gate at 30 distinct party ids; larger rosters
need a wider base, not a weaker bound. The v1
proposer is still synthetic, not a frontier LLM,
and no lower-cost or superiority claim is made.
-/

/-- Every non-empty list is a prefix plus a last
    element. -/
theorem exists_append_singleton_of_ne_nil
    {α : Type} {l : List α} (h : l ≠ []) :
    ∃ xs x, l = xs ++ [x] := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    cases l with
    | nil => exact ⟨[], a, rfl⟩
    | cons b l =>
      obtain ⟨xs, x, hx⟩ := ih (by simp)
      exact ⟨a :: xs, x, by simp [hx]⟩

/-- Appending one party updates the digest by
    exactly one base-31 digit. -/
theorem rosterHash_append_singleton
    (xs : List Nat) (x : Nat) :
    rosterHash (xs ++ [x])
      = rosterHash xs * 31 + (x + 1) := by
  simp [rosterHash, List.foldl_append]

/-- Headline lemma: under the id bound, the
    digest is injective at fixed length. The last
    digit is recovered by `% 31` (no carry is
    possible below the base) and the prefix hash
    by `/ 31`, so induction on length recovers
    the whole roster. -/
theorem rosterHash_inj_of_bounded :
    ∀ (n : Nat) (r₁ r₂ : List Nat),
      r₁.length = n → r₂.length = n →
      (∀ x ∈ r₁, x < 30) → (∀ x ∈ r₂, x < 30) →
      rosterHash r₁ = rosterHash r₂ → r₁ = r₂ := by
  intro n
  induction n with
  | zero =>
    intro r₁ r₂ h₁ h₂ _ _ _
    rw [List.length_eq_zero_iff.mp h₁,
      List.length_eq_zero_iff.mp h₂]
  | succ n ih =>
    intro r₁ r₂ h₁ h₂ hb₁ hb₂ hhash
    obtain ⟨xs, x, rfl⟩ :=
      exists_append_singleton_of_ne_nil (l := r₁)
        (fun h => by simp [h] at h₁)
    obtain ⟨ys, y, rfl⟩ :=
      exists_append_singleton_of_ne_nil (l := r₂)
        (fun h => by simp [h] at h₂)
    simp only [List.length_append,
      List.length_singleton] at h₁ h₂
    have hxs : xs.length = n := by omega
    have hys : ys.length = n := by omega
    have hx : x < 30 := hb₁ x (by simp)
    have hy : y < 30 := hb₂ y (by simp)
    have hbxs : ∀ z ∈ xs, z < 30 :=
      fun z hz => hb₁ z (by simp [hz])
    have hbys : ∀ z ∈ ys, z < 30 :=
      fun z hz => hb₂ z (by simp [hz])
    rw [rosterHash_append_singleton,
      rosterHash_append_singleton] at hhash
    have hxy : x = y := by omega
    have hpre : rosterHash xs = rosterHash ys := by
      omega
    have hxs_eq : xs = ys :=
      ih xs ys hxs hys hbxs hbys hpre
    rw [hxs_eq, hxy]

/-- The quotable claim for a bounded-roster
    registry: a Phase 145 roster-hash verdict
    whose roster ids are all `< 30` and whose
    roster length is the committed length — the
    committed digest now pins the roster itself,
    not just a digest some other roster could
    also realise. -/
def boundedRosterVerdict
    (anchorTick committedHash committedLength : Nat)
    (roster : List Nat)
    (parties :
      List (Nat × List (Nat × List (Nat × Nat))))
    (entries : List IndexedEntry) : Prop :=
  rosterHashVerdict anchorTick committedHash roster
      parties entries
  ∧ (∀ x ∈ roster, x < 30)
  ∧ roster.length = committedLength

/-- An empty roster fails, at any anchor tick,
    committed hash or committed length. -/
theorem bounded_roster_empty_roster_fails
    {anchorTick committedHash committedLength : Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry} :
    ¬ boundedRosterVerdict anchorTick committedHash
        committedLength [] parties entries :=
  fun h => roster_hash_empty_roster_fails h.1

/-- Every bounded-roster registry is itself a
    Phase 145 roster-hash verdict. -/
theorem roster_hash_of_bounded_roster
    {anchorTick committedHash committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : boundedRosterVerdict anchorTick
      committedHash committedLength roster parties
      entries) :
    rosterHashVerdict anchorTick committedHash
        roster parties entries :=
  h.1

/-- Headline: two bounded presentations under one
    committed hash and one committed length
    present the identical roster. Phase 145 only
    pinned the digest; the bound removes the
    carry that let a different roster realise
    the same digest. -/
theorem bounded_roster_unique
    {t₁ t₂ committedHash committedLength : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    (h₁ : boundedRosterVerdict t₁ committedHash
      committedLength r₁ p₁ e₁)
    (h₂ : boundedRosterVerdict t₂ committedHash
      committedLength r₂ p₂ e₂) :
    r₁ = r₂ :=
  rosterHash_inj_of_bounded committedLength r₁ r₂
    h₁.2.2 h₂.2.2 h₁.2.1 h₂.2.1
    (h₁.1.2.1.trans h₂.1.2.1.symm)

/-- Headline: an id at or above the bound kills
    the claim — its digit could carry, so the
    digest would no longer pin the roster. -/
theorem unbounded_id_kills
    {anchorTick committedHash committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {x : Nat} (hx : x ∈ roster) (hge : 30 ≤ x) :
    ¬ boundedRosterVerdict anchorTick committedHash
        committedLength roster parties entries :=
  fun h => absurd (h.2.1 x hx) (by omega)

/-- A roster of any length other than the
    committed length kills the claim. -/
theorem roster_length_mismatch_kills
    {anchorTick committedHash committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (hne : roster.length ≠ committedLength) :
    ¬ boundedRosterVerdict anchorTick committedHash
        committedLength roster parties entries :=
  fun h => hne h.2.2

/-- The anchor still precedes every commit. -/
theorem bounded_roster_anchor_before_commit
    {anchorTick committedHash committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : boundedRosterVerdict anchorTick
      committedHash committedLength roster parties
      entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    anchorTick < e.2.2.2.1 :=
  roster_hash_anchor_before_commit h.1 hp hm he

/-- Hence the anchor also precedes every run. -/
theorem bounded_roster_anchor_before_run
    {anchorTick committedHash committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : boundedRosterVerdict anchorTick
      committedHash committedLength roster parties
      entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    anchorTick < e.2.2.2.2.1 :=
  roster_hash_anchor_before_run h.1 hp hm he

/-- Manifests still agree across parties. -/
theorem bounded_roster_manifests_agree
    {anchorTick committedHash committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p q : Nat × List (Nat × List (Nat × Nat))}
    {a b : Nat × List (Nat × Nat)}
    (h : boundedRosterVerdict anchorTick
      committedHash committedLength roster parties
      entries)
    (hp : p ∈ parties) (hq : q ∈ parties)
    (ha : a ∈ p.2) (hb : b ∈ q.2) :
    a.2 = b.2 :=
  roster_hash_manifests_agree h.1 hp hq ha hb

/-- Presented party ids are still
    duplicate-free. -/
theorem bounded_roster_party_ids_nodup
    {anchorTick committedHash committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : boundedRosterVerdict anchorTick
      committedHash committedLength roster parties
      entries) :
    (parties.map Prod.fst).Nodup :=
  roster_hash_party_ids_nodup h.1

/-- Headline bound carries over via any one
    roster party's lodgement. -/
theorem bounded_roster_floor_bound
    {anchorTick committedHash committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : boundedRosterVerdict anchorTick
      committedHash committedLength roster parties
      entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.floor)
      ≤ (registryHeldout
          ((((entries.map Prod.snd).map
            (fun x => x.2.2)).map
            (fun x => x.2.2)).map Prod.snd)).length :=
  roster_hash_floor_bound h.1 hp hm he

/-- Total budget carries over via any one roster
    party's lodgement. -/
theorem bounded_roster_total_budget
    {anchorTick committedHash committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : boundedRosterVerdict anchorTick
      committedHash committedLength roster parties
      entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    registryTotalBudget
        ((((entries.map Prod.snd).map
          (fun x => x.2.2)).map
          (fun x => x.2.2)).map Prod.snd)
      = entries.length
        * (e.2.2.2.2.2.2.1.trialCount
          * e.2.2.2.2.2.2.1.budget) :=
  roster_hash_total_budget h.1 hp hm he

/-- Moving the anchor earlier preserves the
    claim: the bound and length bindings are
    untouched. -/
theorem bounded_roster_mono
    {t t' committedHash committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : boundedRosterVerdict t committedHash
      committedLength roster parties entries)
    (hle : t' ≤ t) :
    boundedRosterVerdict t' committedHash
        committedLength roster parties entries :=
  ⟨roster_hash_mono h.1 hle, h.2.1, h.2.2⟩

/-- Concretely: the Phase 145 registry passes
    bounded under the true hash of roster `[1, 2]`
    (6792) at committed length 2. The colliding
    roster `[0, 33]` hashes to the same 6792 —
    the carry Phase 145 could not see — yet fails
    here, as does the true roster presented at
    committed length 3. -/
theorem bounded_roster_concrete :
    ∃ entries : List IndexedEntry,
      boundedRosterVerdict 0 6792 2 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ rosterHash [0, 33] = rosterHash [1, 2]
      ∧ ¬ boundedRosterVerdict 0 6792 2 [0, 33]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ ¬ boundedRosterVerdict 0 6792 3 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries := by
  obtain ⟨entries, h145, -, -, -⟩ :=
    roster_hash_concrete
  refine ⟨entries, ⟨h145, ?_, rfl⟩, by decide, ?_,
    roster_length_mismatch_kills (by decide)⟩
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> decide
  · exact unbounded_id_kills (x := 33) (by simp) (by decide)
