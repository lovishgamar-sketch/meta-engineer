import BoundedRosterGate

/-! Phase 147: Wide-roster gate — lifting the
30-id cap with a committed base.

Phase 146 made the roster digest injective, but
only by capping every party id below 30: the
fixed base 31 leaves no room for a larger id,
so a registry with 31 or more parties — or one
party whose id is 33 — cannot use the gate at
all. The cap is an artefact of the fixed base,
not of the idea. This phase commits the base
itself. `wideHash base roster` is the same
polynomial fold with `base` in place of 31, and
`wideRosterVerdict anchorTick committedBase
committedHash committedLength roster parties
entries` requires a Phase 144 anchored-roster
verdict, `wideHash committedBase roster =
committedHash`, a non-zero committed hash, every
digit `x + 1` strictly below the committed base
(so no digit can carry, at any base), and
`roster.length = committedLength`. The
injectivity proof is Phase 146's, generalised:
`wideHash_inj_of_bounded` peels the last digit
with `% base` and the prefix hash with `/ base`,
for every base, so two wide presentations under
one committed base, hash and length present the
identical roster (`wide_roster_unique`) — with
ids up to `committedBase - 2`, unbounded as the
committed base grows. An id whose digit reaches
the base kills the claim (`digit_at_base_kills`),
as do a hash mismatch, the zero placeholder and
a length mismatch; the anchor still precedes
every commit and run, manifests agree, ids stay
duplicate-free, the Phase 144 bounds carry over,
and moving the anchor earlier preserves the
claim. Phase 146 is the special case base 31
(`bounded_roster_of_wide_31` recovers its bound
and length bindings; the hashes coincide by
`wideHash_31`). Concretely
(`wide_roster_concrete`), the Phase 144 registry
passes wide under base 100, hash 70203, length
2; the roster `[0, 33]` that collided under
base 31 hashes differently at base 100 and
fails, and base 3 is too narrow for roster
`[1, 2]` — its digit 3 would carry.

Honest scope: `wideHash` is still a toy
polynomial fold, not a collision-resistant
digest, and a larger base only widens the id
range — it buys no collision resistance. That
the committed base, hash and length really were
published at the anchor tick to a party the
experimenter does not control, a real
uncontrolled clock, really independent parties,
no off-roster lodgement, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-146 TCB
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- Roster digest at a committed base: the
    Phase 145 fold with `base` in place of 31. -/
def wideHash (base : Nat) (roster : List Nat) :
    Nat :=
  roster.foldl (fun acc x => acc * base + (x + 1)) 7

/-- At base 31 the wide digest is exactly the
    Phase 145 roster hash. -/
theorem wideHash_31 (roster : List Nat) :
    wideHash 31 roster = rosterHash roster :=
  rfl

/-- Appending one party updates the wide digest
    by exactly one base-`base` digit. -/
theorem wideHash_append_singleton
    (base : Nat) (xs : List Nat) (x : Nat) :
    wideHash base (xs ++ [x])
      = wideHash base xs * base + (x + 1) := by
  simp [wideHash, List.foldl_append]

/-- Headline lemma: at any base, under the digit
    bound, the wide digest is injective at fixed
    length. The last digit is recovered by
    `% base` (no carry is possible below the
    base) and the prefix hash by `/ base`, so
    induction on length recovers the whole
    roster — Phase 146's argument with 31
    replaced by an arbitrary committed base. -/
theorem wideHash_inj_of_bounded :
    ∀ (base n : Nat) (r₁ r₂ : List Nat),
      r₁.length = n → r₂.length = n →
      (∀ x ∈ r₁, x + 1 < base) →
      (∀ x ∈ r₂, x + 1 < base) →
      wideHash base r₁ = wideHash base r₂ →
      r₁ = r₂ := by
  intro base n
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
    have hx : x + 1 < base := hb₁ x (by simp)
    have hy : y + 1 < base := hb₂ y (by simp)
    have hbxs : ∀ z ∈ xs, z + 1 < base :=
      fun z hz => hb₁ z (by simp [hz])
    have hbys : ∀ z ∈ ys, z + 1 < base :=
      fun z hz => hb₂ z (by simp [hz])
    rw [wideHash_append_singleton,
      wideHash_append_singleton] at hhash
    have hbase : 0 < base := by omega
    have hmod :
        (wideHash base xs * base + (x + 1)) % base
          = (wideHash base ys * base + (y + 1))
            % base := by rw [hhash]
    have hmod_key : ∀ H d : Nat, d < base →
        (H * base + d) % base = d := by
      intro H d hd
      rw [Nat.add_comm (H * base) d, Nat.mul_comm H base,
        Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hd]
    rw [hmod_key _ _ hx, hmod_key _ _ hy] at hmod
    have hxy : x = y := by omega
    have hdiv :
        (wideHash base xs * base + (x + 1)) / base
          = (wideHash base ys * base + (y + 1))
            / base := by rw [hhash]
    have hdiv_key : ∀ H d : Nat, d < base →
        (H * base + d) / base = H := by
      intro H d hd
      rw [Nat.add_comm (H * base) d, Nat.mul_comm H base,
        Nat.add_mul_div_left d H hbase,
        Nat.div_eq_of_lt hd, Nat.zero_add]
    rw [hdiv_key _ _ hx, hdiv_key _ _ hy] at hdiv
    have hpre :
        wideHash base xs = wideHash base ys := by
      omega
    have hxs_eq : xs = ys :=
      ih xs ys hxs hys hbxs hbys hpre
    rw [hxs_eq, hxy]

/-- The quotable claim for a wide-roster
    registry: a Phase 144 anchored-roster verdict
    whose roster hashes, at the committed base,
    to exactly the committed non-zero hash, with
    every digit below the base and the roster
    length the committed length — the committed
    digest pins the roster itself, at any id
    range the committed base admits. -/
def wideRosterVerdict
    (anchorTick committedBase committedHash
      committedLength : Nat)
    (roster : List Nat)
    (parties :
      List (Nat × List (Nat × List (Nat × Nat))))
    (entries : List IndexedEntry) : Prop :=
  anchoredRosterVerdict anchorTick roster
      parties entries
  ∧ wideHash committedBase roster = committedHash
  ∧ committedHash ≠ 0
  ∧ (∀ x ∈ roster, x + 1 < committedBase)
  ∧ roster.length = committedLength

/-- An empty roster fails, at any anchor tick,
    committed base, hash or length. -/
theorem wide_roster_empty_roster_fails
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry} :
    ¬ wideRosterVerdict anchorTick committedBase
        committedHash committedLength [] parties
        entries :=
  fun h => anchored_roster_empty_roster_fails h.1

/-- Every wide-roster registry is itself a
    Phase 144 anchored-roster verdict. -/
theorem anchored_roster_of_wide_roster
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : wideRosterVerdict anchorTick committedBase
      committedHash committedLength roster parties
      entries) :
    anchoredRosterVerdict anchorTick roster
        parties entries :=
  h.1

/-- Headline: two wide presentations under one
    committed base, hash and length present the
    identical roster — with no fixed cap on party
    ids, only the committed base. -/
theorem wide_roster_unique
    {t₁ t₂ committedBase committedHash
      committedLength : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    (h₁ : wideRosterVerdict t₁ committedBase
      committedHash committedLength r₁ p₁ e₁)
    (h₂ : wideRosterVerdict t₂ committedBase
      committedHash committedLength r₂ p₂ e₂) :
    r₁ = r₂ :=
  wideHash_inj_of_bounded committedBase
    committedLength r₁ r₂ h₁.2.2.2.2 h₂.2.2.2.2
    h₁.2.2.2.1 h₂.2.2.2.1
    (h₁.2.1.trans h₂.2.1.symm)

/-- Headline: an id whose digit reaches the
    committed base kills the claim — its digit
    could carry, so the digest would no longer
    pin the roster. Widen the base or fail. -/
theorem digit_at_base_kills
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {x : Nat} (hx : x ∈ roster)
    (hge : committedBase ≤ x + 1) :
    ¬ wideRosterVerdict anchorTick committedBase
        committedHash committedLength roster
        parties entries :=
  fun h => absurd (h.2.2.2.1 x hx) (by omega)

/-- A roster hashing, at the committed base, to
    anything other than the committed hash kills
    the claim. -/
theorem wide_swapped_roster_kills
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (hne :
      wideHash committedBase roster ≠ committedHash) :
    ¬ wideRosterVerdict anchorTick committedBase
        committedHash committedLength roster
        parties entries :=
  fun h => hne h.2.1

/-- Zero is the unbound placeholder, not a hash:
    a zero committed hash kills the claim. -/
theorem wide_zero_hash_kills
    {anchorTick committedBase committedLength :
      Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry} :
    ¬ wideRosterVerdict anchorTick committedBase 0
        committedLength roster parties entries :=
  fun h => h.2.2.1 rfl

/-- A roster of any length other than the
    committed length kills the claim. -/
theorem wide_roster_length_mismatch_kills
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (hne : roster.length ≠ committedLength) :
    ¬ wideRosterVerdict anchorTick committedBase
        committedHash committedLength roster
        parties entries :=
  fun h => hne h.2.2.2.2

/-- The committed base exceeds every presented
    digit, so in particular it is at least 2
    whenever the roster is non-empty. -/
theorem wide_base_gt_digit
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {x : Nat}
    (h : wideRosterVerdict anchorTick committedBase
      committedHash committedLength roster parties
      entries)
    (hx : x ∈ roster) :
    x + 1 < committedBase :=
  h.2.2.2.1 x hx

/-- Phase 146 is the base-31 special case: a
    wide verdict at base 31 is a bounded-roster
    verdict under the same committed hash and
    length. -/
theorem bounded_roster_of_wide_31
    {anchorTick committedHash committedLength :
      Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : wideRosterVerdict anchorTick 31
      committedHash committedLength roster parties
      entries) :
    boundedRosterVerdict anchorTick committedHash
        committedLength roster parties entries :=
  ⟨⟨h.1, by rw [← wideHash_31]; exact h.2.1,
      h.2.2.1⟩,
    fun x hx => by
      have := h.2.2.2.1 x hx; omega,
    h.2.2.2.2⟩

/-- The anchor still precedes every commit. -/
theorem wide_roster_anchor_before_commit
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : wideRosterVerdict anchorTick committedBase
      committedHash committedLength roster parties
      entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    anchorTick < e.2.2.2.1 :=
  anchored_roster_anchor_before_commit h.1 hp hm he

/-- Hence the anchor also precedes every run. -/
theorem wide_roster_anchor_before_run
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : wideRosterVerdict anchorTick committedBase
      committedHash committedLength roster parties
      entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    anchorTick < e.2.2.2.2.1 :=
  anchored_roster_anchor_before_run h.1 hp hm he

/-- Manifests still agree across parties. -/
theorem wide_roster_manifests_agree
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p q : Nat × List (Nat × List (Nat × Nat))}
    {a b : Nat × List (Nat × Nat)}
    (h : wideRosterVerdict anchorTick committedBase
      committedHash committedLength roster parties
      entries)
    (hp : p ∈ parties) (hq : q ∈ parties)
    (ha : a ∈ p.2) (hb : b ∈ q.2) :
    a.2 = b.2 :=
  anchored_roster_manifests_agree h.1 hp hq ha hb

/-- Presented party ids are still
    duplicate-free. -/
theorem wide_roster_party_ids_nodup
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : wideRosterVerdict anchorTick committedBase
      committedHash committedLength roster parties
      entries) :
    (parties.map Prod.fst).Nodup :=
  anchored_roster_party_ids_nodup h.1

/-- Headline bound carries over via any one
    roster party's lodgement. -/
theorem wide_roster_floor_bound
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : wideRosterVerdict anchorTick committedBase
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
  anchored_roster_floor_bound h.1 hp hm he

/-- Total budget carries over via any one roster
    party's lodgement. -/
theorem wide_roster_total_budget
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : wideRosterVerdict anchorTick committedBase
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
  anchored_roster_total_budget h.1 hp hm he

/-- Moving the anchor earlier preserves the
    claim: the base, hash, digit and length
    bindings are untouched. -/
theorem wide_roster_mono
    {t t' committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : wideRosterVerdict t committedBase
      committedHash committedLength roster parties
      entries)
    (hle : t' ≤ t) :
    wideRosterVerdict t' committedBase
        committedHash committedLength roster
        parties entries :=
  ⟨anchored_roster_mono h.1 hle, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2⟩

/-- Concretely: the Phase 144 registry passes
    wide under base 100, the true wide hash of
    roster `[1, 2]` (70203) and length 2. The
    roster `[0, 33]`, which collided with `[1, 2]`
    under base 31, hashes to 70134 at base 100 —
    no collision, and presenting it under the
    committed 70203 fails. Base 3 is too narrow
    for `[1, 2]`: digit 3 reaches the base and
    would carry, so that presentation fails at
    any committed hash. -/
theorem wide_roster_concrete :
    ∃ entries : List IndexedEntry,
      wideRosterVerdict 0 100 70203 2 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ wideHash 100 [0, 33] ≠ wideHash 100 [1, 2]
      ∧ ¬ wideRosterVerdict 0 100 70203 2 [0, 33]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ ¬ wideRosterVerdict 0 3 70203 2 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries := by
  obtain ⟨entries, h144, -, -⟩ :=
    anchored_roster_concrete
  refine ⟨entries, ⟨h144, by decide, by decide,
      ?_, rfl⟩, by decide,
    wide_swapped_roster_kills (by decide),
    digit_at_base_kills (x := 2) (by simp)
      (by decide)⟩
  intro x hx
  simp at hx
  rcases hx with rfl | rfl <;> decide
