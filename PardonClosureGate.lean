import PardonCascadeGate

/-! Phase 110: Pardon closure gate — the cascade
terminates, with a bound.

Phase 109 proved iterated self-reconciliation
shrinks naming monotonically and can cascade, but
left termination informal: subset monotonicity over
a finite list bounds distinct names, yet no formal
bound was proved. This phase closes that gap.

The measure is the number of *distinct* named ids
(`distinctIds`, defined here because the project
uses Lean core only): duplicates in a culprit list
cannot inflate or fake progress. A round that
changes naming at all strictly lowers the measure
(`distinctIds_length_lt_of_strict_subset`), because
the new distinct list fits inside the old one with
the removed id erased. Strong induction on the
measure then gives the headline
(`reconcileIter_reaches_fixed_point`): from any
state, some round `n` no larger than the initial
distinct-culprit count is a fixed point for naming
— round `n+1` names exactly who round `n` names.
Closure is reached, not just approached, and the
number of rounds needed is at most the number of
distinct ids named at the start.

Also proved: the fixed-point characterisation is
exact in both directions
(`reconcileSelf_fixed_iff_no_valid`): naming is
unchanged by a round iff no carried certificate
valid against the current culprits pardons a
currently named id — Phase 109 proved the
if-direction, this adds the converse, so "stable"
and "no live pardon" are the same statement, not
merely a sufficient condition. And a fixed point
stays fixed (`reconcileIter_fixed_forever`): once
two consecutive rounds name the same ids, every
later round does too, so stopping at closure is
sound — further exchanges cannot resurrect or
newly clear anybody.

Tightness (`pardon_cascade_bound_tight`): the bound
cannot be improved in general. Culprits `[1, 4, 8]`
on previous roster `[4, 5, 6, 7, 8]`, pardons of 8
by `[5, 6, 7]`, of 4 by `[5, 6, 7, 8]`, of 1 by
`[4, 5, 6, 7, 8]`: rounds clear exactly one id each
— `[1, 4]`, then `[1]`, then `[]` — so three
distinct culprits really can need three rounds.
Checked by `decide`.

Honest scope: the bound counts distinct named ids,
not list length, and it bounds rounds of repeated
batch self-reconciliation, not gossip messages or
wall-clock time; a gossip schedule that delivers
certificates late is a deployment question.
Installation of a roster stays Phase 89's step.
Modelled ids, signature binding, Sybil resistance
and gossip delivery remain TCB/deployment items.
Certificate existence is not liveness. No claim
beyond what is proved here.
-/

/-- Distinct ids of a list, first occurrence kept
    in effect: an id already present later in the
    list is dropped here. Lean core has no dedup,
    so the measure is defined and proved locally. -/
def distinctIds : List Nat → List Nat
  | [] => []
  | a :: l => if a ∈ l then distinctIds l
              else a :: distinctIds l

/-- Membership is preserved exactly by
    `distinctIds`: nobody added, nobody lost. -/
theorem mem_distinctIds {a : Nat} {l : List Nat} :
    a ∈ distinctIds l ↔ a ∈ l := by
  induction l with
  | nil => simp [distinctIds]
  | cons b l ih =>
    by_cases hb : b ∈ l
    · show a ∈ (if b ∈ l then distinctIds l
          else b :: distinctIds l) ↔ a ∈ b :: l
      rw [show (if b ∈ l then distinctIds l
            else b :: distinctIds l)
          = distinctIds l from by simp [hb],
        ih, List.mem_cons]
      constructor
      · exact fun h => Or.inr h
      · rintro (rfl | h)
        · exact hb
        · exact h
    · simp [distinctIds, hb, ih]

/-- The distinct list really is duplicate-free. -/
theorem nodup_distinctIds (l : List Nat) :
    (distinctIds l).Nodup := by
  induction l with
  | nil => simp [distinctIds]
  | cons b l ih =>
    by_cases hb : b ∈ l
    · simp [distinctIds, hb, ih]
    · simp only [distinctIds, hb, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      rw [mem_distinctIds]
      exact hb

/-- Strict shrinkage of naming strictly lowers the
    distinct count: if every id named by `l₁` is
    named by `l₂` and some id named by `l₂` is not
    named by `l₁`, then `l₁` has fewer distinct
    ids. Duplicates cannot fake progress. -/
theorem distinctIds_length_lt_of_strict_subset
    {l₁ l₂ : List Nat} {w : Nat}
    (hsub : ∀ a ∈ l₁, a ∈ l₂)
    (hw₂ : w ∈ l₂) (hw₁ : w ∉ l₁) :
    (distinctIds l₁).length
      < (distinctIds l₂).length := by
  have hw : w ∈ distinctIds l₂ :=
    mem_distinctIds.mpr hw₂
  have hle : (distinctIds l₁).length
      ≤ ((distinctIds l₂).erase w).length := by
    apply List.Nodup.length_le_of_subset
      (nodup_distinctIds l₁)
    intro a ha
    have ha₁ : a ∈ l₁ := mem_distinctIds.mp ha
    have ha₂ : a ∈ distinctIds l₂ :=
      mem_distinctIds.mpr (hsub a ha₁)
    have hne : a ≠ w := fun h => hw₁ (h ▸ ha₁)
    exact (List.mem_erase_of_ne hne).mpr ha₂
  rw [List.length_erase_of_mem hw] at hle
  have hpos : 0 < (distinctIds l₂).length :=
    List.length_pos_of_mem hw
  omega

/-- Iterating from the first round onward is
    iterating the whole: `n` rounds after one
    self-reconcile is `n + 1` rounds. -/
theorem reconcileIter_succ_eq (n : Nat)
    (x : PardonForkState) :
    reconcileIter n (reconcileSelf x)
      = reconcileIter (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show reconcileSelf (reconcileIter n
        (reconcileSelf x)) = _
    rw [ih]
    rfl

/-- Exact fixed-point characterisation: a round
    leaves naming unchanged iff no carried
    certificate valid against the current culprits
    pardons a currently named id. Phase 109 gave
    the if-direction; the converse says a round
    that changes nothing really has no live
    pardon — stability is not an accident of
    ordering. -/
theorem reconcileSelf_fixed_iff_no_valid
    {x : PardonForkState} :
    (∀ w : Nat,
      w ∈ (reconcileSelf x).fork.base.culprits
        ↔ w ∈ x.fork.base.culprits)
    ↔ ∀ p ∈ x.pardons,
        pardonCertOk x.fork.prevRoster
            x.fork.base.culprits p = true
        → p.subject ∉ x.fork.base.culprits := by
  constructor
  · intro hfixed p hp hok hsubj
    have hmem := (hfixed p.subject).mpr hsubj
    exact (mem_reconcileSelf_iff.mp hmem).2
      p hp hok rfl
  · intro hno w
    rw [mem_reconcileSelf_iff]
    constructor
    · exact fun h => h.1
    · intro hw
      refine ⟨hw, fun p hp hok hweq => ?_⟩
      exact hno p hp hok (hweq ▸ hw)

/-- A self-reconcile carries exactly the same
    certificates: none fabricated, none dropped. -/
theorem mem_reconcileSelf_pardons
    {x : PardonForkState} {p : RehabProposal} :
    p ∈ (reconcileSelf x).pardons ↔ p ∈ x.pardons := by
  show p ∈ batchPardons (pardonForkCarrier x)
      [pardonForkCarrier x] ↔ p ∈ x.pardons
  rw [mem_batchPardons]
  constructor
  · rintro (h | ⟨y, hy, h⟩)
    · exact h
    · rw [List.mem_singleton] at hy
      subst hy
      exact h
  · exact fun h => Or.inl h

/-- Iteration never changes the judge roster. -/
theorem reconcileIter_prevRoster (n : Nat)
    (x : PardonForkState) :
    (reconcileIter n x).fork.prevRoster
      = x.fork.prevRoster := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (reconcileSelf (reconcileIter n
        x)).fork.prevRoster = _
    rw [(reconcileSelf_preserves
      (reconcileIter n x)).2.2.2.2.1]
    exact ih

/-- Iteration carries exactly the starting
    certificates at every round. -/
theorem mem_reconcileIter_pardons (n : Nat)
    {x : PardonForkState} {p : RehabProposal} :
    p ∈ (reconcileIter n x).pardons
      ↔ p ∈ x.pardons := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    show p ∈ (reconcileSelf (reconcileIter n
        x)).pardons ↔ _
    exact Iff.trans mem_reconcileSelf_pardons ih

/-- Once two consecutive rounds name the same ids,
    every later round names the same ids: closure,
    once reached, is permanent. Stopping there is
    sound. The reason is the exact characterisation
    above: a fixed round has no live pardon, and
    judge roster, certificates and naming all stay
    put, so no pardon can become live later. -/
theorem reconcileIter_fixed_forever
    {n : Nat} {x : PardonForkState}
    (hfixed : ∀ w : Nat,
      w ∈ (reconcileIter (n + 1) x).fork.base.culprits
        ↔ w ∈ (reconcileIter n x).fork.base.culprits)
    (k : Nat) {w : Nat} :
    w ∈ (reconcileIter (n + k) x).fork.base.culprits
      ↔ w ∈ (reconcileIter n x).fork.base.culprits := by
  have hno : ∀ p ∈ (reconcileIter n x).pardons,
      pardonCertOk (reconcileIter n x).fork.prevRoster
          (reconcileIter n x).fork.base.culprits p
        = true
      → p.subject ∉ (reconcileIter n
          x).fork.base.culprits :=
    reconcileSelf_fixed_iff_no_valid.mp hfixed
  have key : ∀ k : Nat, ∀ v : Nat,
      v ∈ (reconcileIter (n + k) x).fork.base.culprits
        ↔ v ∈ (reconcileIter n
            x).fork.base.culprits := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro w
      have hstep : ∀ v : Nat,
          v ∈ (reconcileIter (n + k + 1)
              x).fork.base.culprits
            ↔ v ∈ (reconcileIter (n + k)
                x).fork.base.culprits := by
        apply reconcileSelf_fixed_iff_no_valid.mpr
        intro p hp hok hsubj
        -- Transport the live pardon at round
        -- `n + k` back to round `n`, where the
        -- fixed point says none exists.
        have hp0 : p ∈ (reconcileIter n
            x).pardons :=
          (mem_reconcileIter_pardons n).mpr
            ((mem_reconcileIter_pardons
              (n + k)).mp hp)
        have hprev : (reconcileIter (n + k)
              x).fork.prevRoster
            = (reconcileIter n
                x).fork.prevRoster := by
          rw [reconcileIter_prevRoster,
            reconcileIter_prevRoster]
        have hok0 : pardonCertOk
              (reconcileIter n x).fork.prevRoster
              (reconcileIter n
                x).fork.base.culprits p
            = true := by
          have h := hok
          rwa [hprev,
            pardonCertOk_eq_of_culprits_mem_eq
              ih] at h
        exact hno p hp0 hok0
          ((ih p.subject).mp hsubj)
      have heq : n + (k + 1) = n + k + 1 := by
        omega
      rw [heq]
      exact Iff.trans (hstep w) (ih w)
  exact key k w

/-- Headline: the cascade terminates within the
    distinct-culprit bound. From any state there
    is a round `n`, at most the number of distinct
    ids named at the start, after which naming is
    a fixed point. -/
theorem reconcileIter_reaches_fixed_point
    (x : PardonForkState) :
    ∃ n ≤ (distinctIds
        x.fork.base.culprits).length,
      ∀ w : Nat,
        w ∈ (reconcileIter (n + 1)
            x).fork.base.culprits
          ↔ w ∈ (reconcileIter n
              x).fork.base.culprits := by
  -- Strong induction on the distinct count.
  have key : ∀ m : Nat, ∀ y : PardonForkState,
      (distinctIds y.fork.base.culprits).length = m
      → ∃ n ≤ m, ∀ w : Nat,
          w ∈ (reconcileIter (n + 1)
              y).fork.base.culprits
            ↔ w ∈ (reconcileIter n
                y).fork.base.culprits := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro y hm
      by_cases hfixed : ∀ w : Nat,
          w ∈ (reconcileSelf y).fork.base.culprits
            ↔ w ∈ y.fork.base.culprits
      · refine ⟨0, Nat.zero_le m, fun w => ?_⟩
        exact hfixed w
      · -- Some named id is cleared this round, so
        -- the measure strictly drops.
        have hex : ∃ w, w ∈ y.fork.base.culprits
            ∧ w ∉ (reconcileSelf
                y).fork.base.culprits := by
          refine Classical.byContradiction
            fun hcon => ?_
          apply hfixed
          intro w
          constructor
          · exact reconcileSelf_subset
          · intro hw
            refine Classical.byContradiction
              fun hnot => ?_
            exact hcon ⟨w, hw, hnot⟩
        obtain ⟨w, hw, hnot⟩ := hex
        have hlt : (distinctIds
              (reconcileSelf y).fork.base.culprits
            ).length < m := by
          rw [← hm]
          exact distinctIds_length_lt_of_strict_subset
            (fun a ha => reconcileSelf_subset ha)
            hw hnot
        obtain ⟨n, hn, hstab⟩ :=
          ih _ hlt (reconcileSelf y) rfl
        refine ⟨n + 1, by omega, fun v => ?_⟩
        have e1 := reconcileIter_succ_eq (n + 1) y
        have e2 := reconcileIter_succ_eq n y
        have h := hstab v
        rw [e1] at h
        rw [e2] at h
        have : n + 1 + 1 = n + 1 + 1 := rfl
        exact h
  exact key _ x rfl

/-- Tightness: three distinct culprits can need
    all three rounds. Each round clears exactly
    one id, in dependency order, so the bound in
    `reconcileIter_reaches_fixed_point` cannot be
    lowered in general. Checked by `decide`. -/
theorem pardon_cascade_bound_tight :
    ∃ x : PardonForkState,
      x.fork.base.culprits = [1, 4, 8]
      ∧ (distinctIds x.fork.base.culprits).length
          = 3
      ∧ (reconcileIter 1 x).fork.base.culprits
          = [1, 4]
      ∧ (reconcileIter 2 x).fork.base.culprits
          = [1]
      ∧ (reconcileIter 3 x).fork.base.culprits
          = [] := by
  refine ⟨⟨⟨⟨[4, 5, 6, 7, 8], 3, treeHeadOf [20, 10],
      [1, 4, 8], 0⟩, 1, [4, 5, 6, 7, 8], none⟩,
      [⟨8, [5, 6, 7]⟩, ⟨4, [5, 6, 7, 8]⟩,
       ⟨1, [4, 5, 6, 7, 8]⟩]⟩, ?_⟩
  decide
