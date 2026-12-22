import WideRosterGate

/-! Phase 148: Length-free roster gate — the
committed length was redundant, the committed
base is not.

Phase 147 pinned the roster with three committed
values: base, hash and length. This phase audits
which of those commitments are actually
load-bearing. The length is not: at any base
`≥ 2`, with every digit `x + 1` below the base,
the wide hash of a length-`n` roster lies in
`[7 * base^n, 8 * base^n)`, and those intervals
are disjoint across lengths (the next length
starts at `7 * base^(n+1) ≥ 14 * base^n`), so
the hash magnitude alone recovers the length
(`wideHash_length_eq_of_bounded`) and the digest
is injective across all lengths at a fixed base
(`wideHash_inj_of_bounded_any_length`).
`lengthFreeRosterVerdict anchorTick
committedBase committedHash roster parties
entries` therefore drops the committed length:
two length-free presentations under one committed
base and hash present the identical roster
(`length_free_unique`), and Phase 147 is
recovered by committing the presented length
(`wide_of_length_free`).

The base, by contrast, is load-bearing, and this
phase proves it adversarially instead of assuming
it: `cross_base_collision` exhibits two different
rosters, `[1, 2]` at base 100 and `[202]` at
base 10000, both digit-bounded at their own base,
hashing to the same 70203. Drop the base
commitment and one committed hash pins nothing.
Within one committed base, a digit reaching the
base, a swapped roster and the zero placeholder
still kill the claim; the anchor still precedes
every commit and run, manifests agree, ids stay
duplicate-free, the Phase 144 bounds carry over,
and moving the anchor earlier preserves the
claim.

Honest scope: `wideHash` is still a toy
polynomial fold, not a collision-resistant
digest; the length recovery above is a magnitude
argument about this fold, not a security
property. That the committed base and hash really
were published at the anchor tick to a party the
experimenter does not control, a real uncontrolled
clock, really independent parties, no off-roster
lodgement, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-147 TCB
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made.
-/

/-- Fold bounds: starting from accumulator `a`,
    folding a length-`n` roster of digits below
    the base lands in `[a * base^n,
    (a + 1) * base^n)`. The upper end is stated
    as `+ 1 ≤` to stay subtraction-free. -/
theorem wideFold_bounds :
    ∀ (base : Nat) (r : List Nat) (a : Nat),
      2 ≤ base →
      (∀ x ∈ r, x + 1 < base) →
      a * base ^ r.length
          ≤ r.foldl
              (fun acc x => acc * base + (x + 1)) a
      ∧ (r.foldl
            (fun acc x => acc * base + (x + 1)) a)
          + 1
        ≤ (a + 1) * base ^ r.length := by
  intro base r
  induction r with
  | nil =>
    intro a _ _
    simp
  | cons x xs ih =>
    intro a hb hd
    have hx : x + 1 < base := hd x (by simp)
    have hxs : ∀ y ∈ xs, y + 1 < base :=
      fun y hy => hd y (by simp [hy])
    obtain ⟨hlo, hhi⟩ :=
      ih (a * base + (x + 1)) hb hxs
    simp only [List.foldl_cons, List.length_cons]
    constructor
    · have hstep :
          a * base ^ (xs.length + 1)
            ≤ (a * base + (x + 1))
              * base ^ xs.length := by
        rw [Nat.pow_succ]
        have heq : a * (base ^ xs.length * base)
            = (a * base) * base ^ xs.length := by
          rw [Nat.mul_comm (base ^ xs.length) base,
            Nat.mul_assoc]
        rw [heq]
        exact Nat.mul_le_mul_right _
          (by omega)
      exact Nat.le_trans hstep hlo
    · have hstep :
          (a * base + (x + 1) + 1)
              * base ^ xs.length
            ≤ (a + 1) * base ^ (xs.length + 1) := by
        rw [Nat.pow_succ]
        have heq : (a + 1) * (base ^ xs.length * base)
            = ((a + 1) * base) * base ^ xs.length := by
          rw [Nat.mul_comm (base ^ xs.length) base,
            Nat.mul_assoc]
        rw [heq]
        apply Nat.mul_le_mul_right
        have hexp : (a + 1) * base
            = a * base + base := by
          simp [Nat.add_mul]
        omega
      exact Nat.le_trans hhi hstep

/-- The wide hash of a length-`n` digit-bounded
    roster lies in `[7 * base^n, 8 * base^n)`. -/
theorem wideHash_bounds
    {base : Nat} {roster : List Nat}
    (hb : 2 ≤ base)
    (hd : ∀ x ∈ roster, x + 1 < base) :
    7 * base ^ roster.length
        ≤ wideHash base roster
    ∧ wideHash base roster + 1
        ≤ 8 * base ^ roster.length :=
  wideFold_bounds base roster 7 hb hd

/-- Headline magnitude step: at a fixed base
    `≥ 2`, a strictly shorter digit-bounded
    roster can never hash to the same value as a
    longer one — the length intervals are
    disjoint, since the longer roster's hash is
    at least `14 * base^n` where the shorter
    one's is below `8 * base^n`. -/
theorem wideHash_ne_of_length_lt
    {base : Nat} {r₁ r₂ : List Nat}
    (hb : 2 ≤ base)
    (hd₁ : ∀ x ∈ r₁, x + 1 < base)
    (hd₂ : ∀ x ∈ r₂, x + 1 < base)
    (hlt : r₁.length < r₂.length) :
    wideHash base r₁ ≠ wideHash base r₂ := by
  intro hhash
  obtain ⟨-, hhi₁⟩ := wideHash_bounds hb hd₁
  obtain ⟨hlo₂, -⟩ := wideHash_bounds hb hd₂
  have hpow : base ^ (r₁.length + 1)
      ≤ base ^ r₂.length :=
    Nat.pow_le_pow_right (by omega) hlt
  have hge : 14 * base ^ r₁.length
      ≤ wideHash base r₂ := by
    have h1 : 7 * base ^ (r₁.length + 1)
        ≤ 7 * base ^ r₂.length :=
      Nat.mul_le_mul_left 7 hpow
    have h2 : 14 * base ^ r₁.length
        ≤ 7 * base ^ (r₁.length + 1) := by
      rw [Nat.pow_succ]
      have heq : 7 * (base ^ r₁.length * base)
          = (7 * base) * base ^ r₁.length := by
        rw [Nat.mul_comm (base ^ r₁.length) base,
          Nat.mul_assoc]
      rw [heq]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h2 (Nat.le_trans h1 hlo₂)
  have hpos : 1 ≤ base ^ r₁.length :=
    Nat.one_le_pow _ _ (by omega)
  omega

/-- Equal wide hashes at one base force equal
    lengths: the committed length of Phase 147
    was recoverable from the hash all along. -/
theorem wideHash_length_eq_of_bounded
    {base : Nat} {r₁ r₂ : List Nat}
    (hb : 2 ≤ base)
    (hd₁ : ∀ x ∈ r₁, x + 1 < base)
    (hd₂ : ∀ x ∈ r₂, x + 1 < base)
    (hhash : wideHash base r₁ = wideHash base r₂) :
    r₁.length = r₂.length := by
  by_cases h : r₁.length < r₂.length
  · exact absurd hhash
      (wideHash_ne_of_length_lt hb hd₁ hd₂ h)
  by_cases h' : r₂.length < r₁.length
  · exact absurd hhash.symm
      (wideHash_ne_of_length_lt hb hd₂ hd₁ h')
  · omega

/-- Headline lemma: at a fixed base `≥ 2`, under
    the digit bound, the wide digest is injective
    across all lengths — no committed length
    needed. Length is recovered by magnitude,
    then Phase 147's fixed-length injectivity
    finishes. -/
theorem wideHash_inj_of_bounded_any_length
    {base : Nat} {r₁ r₂ : List Nat}
    (hb : 2 ≤ base)
    (hd₁ : ∀ x ∈ r₁, x + 1 < base)
    (hd₂ : ∀ x ∈ r₂, x + 1 < base)
    (hhash : wideHash base r₁ = wideHash base r₂) :
    r₁ = r₂ :=
  wideHash_inj_of_bounded base r₁.length r₁ r₂
    rfl
    (wideHash_length_eq_of_bounded hb hd₁ hd₂
      hhash).symm
    hd₁ hd₂ hhash

/-- Adversarial boundary: the committed base is
    load-bearing. Two different rosters, each
    digit-bounded at its own base, hash to the
    same 70203 at different bases — so a
    commitment that dropped the base would pin
    no roster at all. -/
theorem cross_base_collision :
    wideHash 100 [1, 2] = wideHash 10000 [202]
    ∧ [1, 2] ≠ [202]
    ∧ (∀ x ∈ [1, 2], x + 1 < 100)
    ∧ (∀ x ∈ [202], x + 1 < 10000) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> decide
  · intro x hx
    simp at hx
    rcases hx with rfl
    decide

/-- The quotable claim for a length-free
    registry: a Phase 144 anchored-roster verdict
    whose roster hashes, at the committed base,
    to exactly the committed non-zero hash, with
    every digit below the base. No committed
    length — the hash magnitude carries it. -/
def lengthFreeRosterVerdict
    (anchorTick committedBase committedHash : Nat)
    (roster : List Nat)
    (parties :
      List (Nat × List (Nat × List (Nat × Nat))))
    (entries : List IndexedEntry) : Prop :=
  anchoredRosterVerdict anchorTick roster
      parties entries
  ∧ wideHash committedBase roster = committedHash
  ∧ committedHash ≠ 0
  ∧ (∀ x ∈ roster, x + 1 < committedBase)

/-- An empty roster fails, at any anchor tick,
    committed base or hash. -/
theorem length_free_empty_roster_fails
    {anchorTick committedBase committedHash : Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry} :
    ¬ lengthFreeRosterVerdict anchorTick
        committedBase committedHash [] parties
        entries :=
  fun h => anchored_roster_empty_roster_fails h.1

/-- Every length-free registry is itself a
    Phase 144 anchored-roster verdict. -/
theorem anchored_roster_of_length_free
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster parties
      entries) :
    anchoredRosterVerdict anchorTick roster
        parties entries :=
  h.1

/-- Headline: two length-free presentations under
    one committed base and hash present the
    identical roster — with no committed length
    anywhere in the claim. -/
theorem length_free_unique
    {t₁ t₂ committedBase committedHash : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    (h₁ : lengthFreeRosterVerdict t₁ committedBase
      committedHash r₁ p₁ e₁)
    (h₂ : lengthFreeRosterVerdict t₂ committedBase
      committedHash r₂ p₂ e₂) :
    r₁ = r₂ := by
  have hne : r₁ ≠ [] := fun h => by
    subst h
    exact anchored_roster_empty_roster_fails h₁.1
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil r₁ hne
  have hb : 2 ≤ committedBase := by
    have := h₁.2.2.2 x hx
    omega
  exact wideHash_inj_of_bounded_any_length hb
    h₁.2.2.2 h₂.2.2.2 (h₁.2.1.trans h₂.2.1.symm)

/-- In particular the two presentations even
    agree on roster length, recovered from the
    hash magnitude alone. -/
theorem length_free_lengths_eq
    {t₁ t₂ committedBase committedHash : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    (h₁ : lengthFreeRosterVerdict t₁ committedBase
      committedHash r₁ p₁ e₁)
    (h₂ : lengthFreeRosterVerdict t₂ committedBase
      committedHash r₂ p₂ e₂) :
    r₁.length = r₂.length := by
  rw [length_free_unique h₁ h₂]

/-- An id whose digit reaches the committed base
    kills the claim, exactly as in Phase 147. -/
theorem length_free_digit_at_base_kills
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {x : Nat} (hx : x ∈ roster)
    (hge : committedBase ≤ x + 1) :
    ¬ lengthFreeRosterVerdict anchorTick
        committedBase committedHash roster parties
        entries :=
  fun h => absurd (h.2.2.2 x hx) (by omega)

/-- A roster hashing, at the committed base, to
    anything other than the committed hash kills
    the claim — including a roster of a different
    length, which no longer needs a length
    commitment to be caught. -/
theorem length_free_swapped_roster_kills
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (hne :
      wideHash committedBase roster ≠ committedHash) :
    ¬ lengthFreeRosterVerdict anchorTick
        committedBase committedHash roster parties
        entries :=
  fun h => hne h.2.1

/-- Zero is the unbound placeholder, not a hash:
    a zero committed hash kills the claim. -/
theorem length_free_zero_hash_kills
    {anchorTick committedBase : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry} :
    ¬ lengthFreeRosterVerdict anchorTick
        committedBase 0 roster parties entries :=
  fun h => h.2.2.1 rfl

/-- The committed base exceeds every presented
    digit. -/
theorem length_free_base_gt_digit
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {x : Nat}
    (h : lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster parties
      entries)
    (hx : x ∈ roster) :
    x + 1 < committedBase :=
  h.2.2.2 x hx

/-- Phase 147 is recovered by committing the
    presented length: every length-free verdict
    is a wide verdict at its own roster length. -/
theorem wide_of_length_free
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster parties
      entries) :
    ∃ committedLength : Nat,
      wideRosterVerdict anchorTick committedBase
        committedHash committedLength roster
        parties entries :=
  ⟨roster.length, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩

/-- And every Phase 147 wide verdict is
    length-free: the committed length can simply
    be forgotten. -/
theorem length_free_of_wide
    {anchorTick committedBase committedHash
      committedLength : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : wideRosterVerdict anchorTick committedBase
      committedHash committedLength roster parties
      entries) :
    lengthFreeRosterVerdict anchorTick
        committedBase committedHash roster parties
        entries :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The anchor still precedes every commit. -/
theorem length_free_anchor_before_commit
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster parties
      entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    anchorTick < e.2.2.2.1 :=
  anchored_roster_anchor_before_commit h.1 hp hm he

/-- Hence the anchor also precedes every run. -/
theorem length_free_anchor_before_run
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster parties
      entries)
    (hp : p ∈ parties) (hm : m ∈ p.2)
    (he : e ∈ entries) :
    anchorTick < e.2.2.2.2.1 :=
  anchored_roster_anchor_before_run h.1 hp hm he

/-- Manifests still agree across parties. -/
theorem length_free_manifests_agree
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p q : Nat × List (Nat × List (Nat × Nat))}
    {a b : Nat × List (Nat × Nat)}
    (h : lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster parties
      entries)
    (hp : p ∈ parties) (hq : q ∈ parties)
    (ha : a ∈ p.2) (hb : b ∈ q.2) :
    a.2 = b.2 :=
  anchored_roster_manifests_agree h.1 hp hq ha hb

/-- Presented party ids are still
    duplicate-free. -/
theorem length_free_party_ids_nodup
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster parties
      entries) :
    (parties.map Prod.fst).Nodup :=
  anchored_roster_party_ids_nodup h.1

/-- Headline bound carries over via any one
    roster party's lodgement. -/
theorem length_free_floor_bound
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster parties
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
theorem length_free_total_budget
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {p : Nat × List (Nat × List (Nat × Nat))}
    {m : Nat × List (Nat × Nat)}
    {e : IndexedEntry}
    (h : lengthFreeRosterVerdict anchorTick
      committedBase committedHash roster parties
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
    claim: the base, hash and digit bindings are
    untouched. -/
theorem length_free_mono
    {t t' committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    (h : lengthFreeRosterVerdict t committedBase
      committedHash roster parties entries)
    (hle : t' ≤ t) :
    lengthFreeRosterVerdict t' committedBase
        committedHash roster parties entries :=
  ⟨anchored_roster_mono h.1 hle, h.2.1, h.2.2.1,
    h.2.2.2⟩

/-- Concretely: the Phase 144 registry passes
    length-free under base 100 and hash 70203,
    with no length committed. The shorter roster
    `[1]` hashes to 702 at the same base and
    fails under 70203 — caught by magnitude, not
    by a length commitment — and `[0, 33]` still
    fails as in Phase 147. -/
theorem length_free_concrete :
    ∃ entries : List IndexedEntry,
      lengthFreeRosterVerdict 0 100 70203 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ wideHash 100 [1] ≠ wideHash 100 [1, 2]
      ∧ ¬ lengthFreeRosterVerdict 0 100 70203 [1]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries
      ∧ ¬ lengthFreeRosterVerdict 0 100 70203
          [0, 33]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])] entries := by
  obtain ⟨entries, h144, -, -⟩ :=
    anchored_roster_concrete
  refine ⟨entries, ⟨h144, by decide, by decide,
      ?_⟩, by decide,
    length_free_swapped_roster_kills (by decide),
    length_free_swapped_roster_kills (by decide)⟩
  intro x hx
  simp at hx
  rcases hx with rfl | rfl <;> decide
