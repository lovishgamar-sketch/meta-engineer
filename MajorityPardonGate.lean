import ThresholdPardonGate

/-! Phase 115: Majority pardon gate — the threshold
that tracks the active set breaks monotonicity.

Phase 114 proved an *absolute* threshold `k`
(at least `k` approvers) keeps closure monotone in
certificates at every fixed `k`, and left open
whether `k` should instead track the active-set
size. This phase answers that question for the
canonical relative rule, strict majority
(`majorityPardonCertOk`): subset-valid *and*
approvers are more than half the active set,
`(activeSigners roster culprits).length
  < 2 * p.approvers.length`.

The answer is no — and the reason is structural,
not a tuning accident. Phase 114's monotonicity
rested on the count condition reading only the
certificate, never the culprit list. A relative
threshold reads the culprit list through the
active-set size: clearing somebody *enlarges* the
active set and *raises* the bar, so a certificate
that was a majority can stop being one precisely
because other pardons succeeded. Validity does
not persist when culprits shrink
(`majority_validity_not_persistent`), which is
exactly the mechanism Phase 113 identified as the
one that broke the exact rule in Phase 112.

What is proved:

* The rule sits strictly between subset and exact
  (`majority_strictly_between`): one approver of a
  four-member active set is subset-valid but not a
  majority; three of four is a majority but not
  exact. Exact certificates are always majorities
  (duplicate-free roster,
  `exact_imp_majority`), majority certificates are
  always subset-valid (`majority_imp_subset`), and
  the safety floor is untouched: no approver is a
  culprit, no self-pardon
  (`majorityPardon_approver_not_culprit`,
  `majorityPardon_subject_not_approver`). The
  bought-back veto is precise
  (`majority_invalid_of_not_majority`): approvers
  at or below half the active set never pardon,
  however clean they are.
* Closure is real, not fuel
  (`majorityClosure_fixed`,
  `majorityClosure_no_live_pardon`), by the same
  distinct-count measure as Phases 110/113 — so
  the counterexample below is about the rule, not
  about running out of rounds.
* Headline (`majority_resurrection`,
  `majorityClosure_not_antitone_pardons`): on
  roster `[1,2,3,4,5]` naming `[1,2,3]`, the
  certificates `⟨2,[4,5]⟩` and `⟨1,[2,4]⟩` close
  to `[3]` — 2 is pardoned by the active pair,
  which makes 2 active, and then `[2,4]` is a
  majority of the three-member active set and
  pardons 1. Add one more genuine majority
  certificate, `⟨3,[4,5]⟩`, and closure is `[1]`:
  the extra pardon clears 3 in the same first
  round as 2, the active set jumps straight to
  four, `[2,4]` is exactly half rather than a
  majority, and 1 — cleared without the extra
  certificate — is named forever. An extra
  certificate resurrects somebody. That is Phase
  112's failure returning through the relative
  threshold, at the most natural setting of it.

Design consequence: monotonicity under gossip
survives an absolute approver floor (Phase 114)
but not a floor that tracks the active set,
because the tracked quantity moves the wrong way
when pardons succeed. A deployment that wants a
fraction-of-active rule must pay Phase 112's
price again — re-issuance against the new active
set — or fix the denominator at issuance time
rather than evaluation time, which is a different
rule and not proved here. This phase does not
change the installed rule.

Honest scope: strict majority of modelled ids on
a shared roster, batch rounds, not a gossip
schedule; other fractions are not evaluated here
(the mechanism — denominator grows as culprits
shrink — is the same shape, but that is an
observation, not a theorem of this phase).
Installation stays Phase 89's step. Modelled ids,
signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items.
Certificate existence is not liveness. No claim
beyond what is proved here.
-/

/-- The majority pardon rule: subset-valid and
    approvers strictly more than half the active
    set. Unlike Phase 114's absolute `k`, the bar
    moves with the culprit list. -/
def majorityPardonCertOk (roster culprits : List Nat)
    (p : RehabProposal) : Bool :=
  subsetPardonCertOk roster culprits p
    && decide ((activeSigners roster culprits).length
        < 2 * p.approvers.length)

/-- The majority rule unfolds exactly. -/
theorem majorityPardonCertOk_iff
    {roster culprits : List Nat} {p : RehabProposal} :
    majorityPardonCertOk roster culprits p = true
      ↔ subsetPardonCertOk roster culprits p = true
        ∧ (activeSigners roster culprits).length
            < 2 * p.approvers.length := by
  simp only [majorityPardonCertOk, Bool.and_eq_true,
    decide_eq_true_eq]

/-- Majority-valid implies subset-valid. -/
theorem majority_imp_subset
    {roster culprits : List Nat} {p : RehabProposal}
    (h : majorityPardonCertOk roster culprits p
      = true) :
    subsetPardonCertOk roster culprits p = true :=
  (majorityPardonCertOk_iff.mp h).1

/-- The bought-back veto, precisely: approvers at
    or below half the active set never pardon. -/
theorem majority_invalid_of_not_majority
    {roster culprits : List Nat} {p : RehabProposal}
    (h : 2 * p.approvers.length
      ≤ (activeSigners roster culprits).length) :
    majorityPardonCertOk roster culprits p ≠ true := by
  intro hok
  exact absurd (majorityPardonCertOk_iff.mp hok).2
    (Nat.not_lt_of_ge h)

/-- No approver under the majority rule is a
    culprit, inherited from Phase 113. -/
theorem majorityPardon_approver_not_culprit
    {roster culprits : List Nat} {p : RehabProposal}
    (h : majorityPardonCertOk roster culprits p
      = true)
    {w : Nat} (hw : w ∈ p.approvers) :
    w ∉ culprits :=
  subsetPardon_approver_not_culprit
    (majority_imp_subset h) hw

/-- No self-pardon under the majority rule. -/
theorem majorityPardon_subject_not_approver
    {roster culprits : List Nat} {p : RehabProposal}
    (h : majorityPardonCertOk roster culprits p
      = true) :
    p.subject ∉ p.approvers :=
  subsetPardon_subject_not_approver
    (majority_imp_subset h)

/-- An exact-rule certificate is always a majority
    (duplicate-free roster): its approvers cover
    the nonempty active set, so there are more of
    them than half of it. -/
theorem exact_imp_majority
    {roster culprits : List Nat}
    (hroster : roster.Nodup) {p : RehabProposal}
    (h : pardonCertOk roster culprits p = true) :
    majorityPardonCertOk roster culprits p = true := by
  have hact : (activeSigners roster culprits).Nodup := by
    unfold activeSigners honestSigners
    exact nodup_filter_of_nodup _ hroster
  have hle : (activeSigners roster culprits).length
      ≤ p.approvers.length :=
    List.Nodup.length_le_of_subset hact
      (pardonCertOk_iff.mp h).2.2.2.1
  have hpos := (pardonCertOk_iff.mp h).2.2.2.2
  exact majorityPardonCertOk_iff.mpr
    ⟨pardonCertOk_imp_subsetPardonCertOk h, by omega⟩

/-- Majority validation sees culprits only as a
    set: same membership, same verdict. -/
theorem majorityPardonCertOk_eq_of_culprits_mem_eq
    {roster c₁ c₂ : List Nat} {p : RehabProposal}
    (h : ∀ w, w ∈ c₁ ↔ w ∈ c₂) :
    majorityPardonCertOk roster c₁ p
      = majorityPardonCertOk roster c₂ p := by
  unfold majorityPardonCertOk
  rw [subsetPardonCertOk_eq_of_culprits_mem_eq h,
    activeSigners_eq_of_culprits_mem_eq h]

/-- The mechanism that breaks monotonicity, in one
    certificate: majority validity does *not*
    persist when the culprit list shrinks. `⟨1,[2,4]⟩`
    is a majority of the active set `{2,4,5}` while
    `[1,3]` are named; clear 3 and the active set
    grows to `{2,3,4,5}`, where `[2,4]` is exactly
    half. Phase 114's absolute threshold cannot do
    this; a relative one must be able to.
    Checked by `decide`. -/
theorem majority_validity_not_persistent :
    majorityPardonCertOk [1, 2, 3, 4, 5] [1, 3]
        ⟨1, [2, 4]⟩ = true
    ∧ majorityPardonCertOk [1, 2, 3, 4, 5] [1]
        ⟨1, [2, 4]⟩ ≠ true := by
  decide

/-- One majority round: keep exactly the named ids
    no carried majority-valid certificate pardons. -/
def majorityRound (roster : List Nat)
    (certs : List RehabProposal)
    (culprits : List Nat) : List Nat :=
  culprits.filter (fun w => decide
    (∀ p ∈ certs,
      majorityPardonCertOk roster culprits p = true
        → w ≠ p.subject))

/-- Exactness of a majority round. -/
theorem mem_majorityRound_iff
    {roster : List Nat} {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat} :
    w ∈ majorityRound roster certs culprits
      ↔ w ∈ culprits
        ∧ ∀ p ∈ certs,
            majorityPardonCertOk roster culprits p
                = true
              → w ≠ p.subject := by
  rw [majorityRound, List.mem_filter]
  simp only [decide_eq_true_eq]

/-- A majority round fabricates nobody. -/
theorem majorityRound_subset
    {roster : List Nat} {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ majorityRound roster certs culprits) :
    w ∈ culprits :=
  (mem_majorityRound_iff.mp hw).1

/-- A majority round's naming depends only on who
    is named, not on culprit order or duplicates. -/
theorem majorityRound_mem_eq_of_mem_eq
    {roster : List Nat} {certs : List RehabProposal}
    {c₁ c₂ : List Nat}
    (h : ∀ w, w ∈ c₁ ↔ w ∈ c₂) {w : Nat} :
    w ∈ majorityRound roster certs c₁
      ↔ w ∈ majorityRound roster certs c₂ := by
  rw [mem_majorityRound_iff, mem_majorityRound_iff, h w]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨hw, fun p hp hok => hno p hp ?_⟩
    rw [majorityPardonCertOk_eq_of_culprits_mem_eq h]
    exact hok
  · rintro ⟨hw, hno⟩
    refine ⟨hw, fun p hp hok => hno p hp ?_⟩
    rw [← majorityPardonCertOk_eq_of_culprits_mem_eq h]
    exact hok

/-- Iterate majority rounds. -/
def majorityIter : Nat → List Nat
    → List RehabProposal → List Nat → List Nat
  | 0, _, _, culprits => culprits
  | n + 1, roster, certs, culprits =>
      majorityRound roster certs
        (majorityIter n roster certs culprits)

/-- Iterated naming never grows beyond the start. -/
theorem mem_majorityIter_subset_initial
    {n : Nat} {roster : List Nat}
    {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ majorityIter n roster certs culprits) :
    w ∈ culprits := by
  induction n with
  | zero => exact hw
  | succ n ih => exact ih (majorityRound_subset hw)

/-- Iterating from the first round onward is
    iterating the whole. -/
theorem majorityIter_succ_eq (n : Nat)
    (roster : List Nat) (certs : List RehabProposal)
    (culprits : List Nat) :
    majorityIter n roster certs
        (majorityRound roster certs culprits)
      = majorityIter (n + 1) roster certs culprits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show majorityRound roster certs
        (majorityIter n roster certs
          (majorityRound roster certs culprits)) = _
    rw [ih]
    rfl

/-- Some round within the distinct-culprit bound is
    a naming fixed point for majority iteration, by
    strong descent on the distinct count
    (Phase 110's measure). -/
theorem majorityIter_reaches_fixed_point
    (roster : List Nat) (certs : List RehabProposal)
    (culprits : List Nat) :
    ∃ n ≤ (distinctIds culprits).length,
      ∀ w : Nat,
        w ∈ majorityRound roster certs
            (majorityIter n roster certs culprits)
          ↔ w ∈ majorityIter n roster certs culprits := by
  have key : ∀ k : Nat, ∀ c : List Nat,
      (distinctIds c).length ≤ k →
      ∃ n ≤ k, ∀ w : Nat,
        w ∈ majorityRound roster certs
            (majorityIter n roster certs c)
          ↔ w ∈ majorityIter n roster certs c := by
    intro k
    induction k with
    | zero =>
      intro c hc
      refine ⟨0, Nat.zero_le 0, fun w => ?_⟩
      have hempty : ∀ a : Nat, a ∉ c := by
        intro a ha
        have hmem : a ∈ distinctIds c :=
          mem_distinctIds.mpr ha
        have hlen := List.length_pos_of_mem hmem
        omega
      exact ⟨fun h => absurd (majorityRound_subset h)
        (hempty w), fun h => absurd h (hempty w)⟩
    | succ k ih =>
      intro c hc
      by_cases hfixed : ∀ w : Nat,
          w ∈ majorityRound roster certs c ↔ w ∈ c
      · exact ⟨0, Nat.zero_le _, hfixed⟩
      · obtain ⟨w, hw⟩ : ∃ w : Nat,
            ¬ (w ∈ majorityRound roster certs c
              ↔ w ∈ c) :=
          Classical.byContradiction fun hcon =>
            hfixed fun a =>
              Classical.byContradiction fun ha =>
                hcon ⟨a, ha⟩
        have hw₂ : w ∈ c := by
          by_cases hnot : w ∈ c
          · exact hnot
          · exact absurd ⟨fun h =>
              absurd (majorityRound_subset h) hnot,
              fun h => absurd h hnot⟩ hw
        have hw₁ : w ∉ majorityRound roster certs c :=
          fun h => hw ⟨fun _ => hw₂, fun _ => h⟩
        have hlt : (distinctIds
              (majorityRound roster certs c)).length
            < (distinctIds c).length :=
          distinctIds_length_lt_of_strict_subset
            (fun a ha => majorityRound_subset ha) hw₂ hw₁
        obtain ⟨n, hn, hfix⟩ := ih
          (majorityRound roster certs c) (by omega)
        refine ⟨n + 1, by omega, fun a => ?_⟩
        rw [← majorityIter_succ_eq n roster certs c]
        exact hfix a
  exact key _ culprits (Nat.le_refl _)

/-- A naming fixed point of majority iteration
    stays fixed. -/
theorem majorityIter_fixed_forever
    {roster : List Nat} {certs : List RehabProposal}
    {culprits : List Nat} {n : Nat}
    (hfixed : ∀ w : Nat,
      w ∈ majorityRound roster certs
          (majorityIter n roster certs culprits)
        ↔ w ∈ majorityIter n roster certs culprits)
    (m : Nat) {w : Nat} :
    w ∈ majorityIter (n + m) roster certs culprits
      ↔ w ∈ majorityIter n roster certs culprits := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    have hstep : majorityIter (n + (m + 1)) roster certs
          culprits
        = majorityRound roster certs
            (majorityIter (n + m) roster certs
              culprits) := by
      have harith : n + (m + 1) = (n + m) + 1 := by
        omega
      rw [harith]
      rfl
    rw [hstep,
      majorityRound_mem_eq_of_mem_eq (fun a => ih (w := a)),
      hfixed w]

/-- Majority closure: iterate exactly the initial
    distinct-culprit count of rounds. -/
def majorityClosure (roster : List Nat)
    (certs : List RehabProposal)
    (culprits : List Nat) : List Nat :=
  majorityIter (distinctIds culprits).length roster
    certs culprits

/-- Majority closure fabricates nobody. -/
theorem majorityClosure_subset_initial
    {roster : List Nat} {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ majorityClosure roster certs culprits) :
    w ∈ culprits :=
  mem_majorityIter_subset_initial hw

/-- Majority closure is genuinely closed: one more
    round names exactly the same ids. The
    counterexample below is the rule failing, not
    fuel running out. -/
theorem majorityClosure_fixed
    (roster : List Nat) (certs : List RehabProposal)
    (culprits : List Nat) {w : Nat} :
    w ∈ majorityRound roster certs
        (majorityClosure roster certs culprits)
      ↔ w ∈ majorityClosure roster certs culprits := by
  obtain ⟨n, hn, hfixed⟩ :=
    majorityIter_reaches_fixed_point roster certs
      culprits
  have hfuel : (distinctIds culprits).length
      = n + ((distinctIds culprits).length - n) := by
    omega
  have hmem : ∀ a : Nat,
      a ∈ majorityClosure roster certs culprits
        ↔ a ∈ majorityIter n roster certs culprits := by
    intro a
    unfold majorityClosure
    rw [hfuel]
    exact majorityIter_fixed_forever hfixed _ 
  constructor
  · intro h
    rw [hmem] 
    exact (hfixed w).mp
      ((majorityRound_mem_eq_of_mem_eq
        (fun a => hmem a)).mp h)
  · intro h
    exact (majorityRound_mem_eq_of_mem_eq
      (fun a => hmem a)).mpr ((hfixed w).mpr
        ((hmem w).mp h))

/-- At majority closure no live majority pardon
    remains. -/
theorem majorityClosure_no_live_pardon
    {roster : List Nat} {certs : List RehabProposal}
    {culprits : List Nat} {p : RehabProposal}
    (hp : p ∈ certs)
    (hok : majorityPardonCertOk roster
        (majorityClosure roster certs culprits) p
      = true) :
    p.subject ∉ majorityClosure roster certs
      culprits := by
  intro hsubj
  have hround : p.subject ∈ majorityRound roster certs
      (majorityClosure roster certs culprits) :=
    (majorityClosure_fixed roster certs culprits).mpr
      hsubj
  exact (mem_majorityRound_iff.mp hround).2 p hp hok rfl

/-- The rule sits strictly between subset and
    exact: one approver of four is subset-valid
    but not a majority; three of four is a majority
    but not exact. Checked by `decide`. -/
theorem majority_strictly_between :
    subsetPardonCertOk [2, 3, 4, 5] [1] ⟨1, [2]⟩
      = true
    ∧ majorityPardonCertOk [2, 3, 4, 5] [1] ⟨1, [2]⟩
      ≠ true
    ∧ majorityPardonCertOk [2, 3, 4, 5] [1]
        ⟨1, [2, 3, 4]⟩ = true
    ∧ pardonCertOk [2, 3, 4, 5] [1] ⟨1, [2, 3, 4]⟩
      ≠ true := by
  decide

/-- Headline counterexample: an extra genuine
    majority certificate resurrects 1. Without
    `⟨3,[4,5]⟩` closure is `[3]`; with it, closure
    is `[1]`. The extra pardon clears 3 in the
    same round as 2, the active set jumps to four,
    and `[2,4]` stops being a majority.
    Checked by `decide`. -/
theorem majority_resurrection :
    majorityClosure [1, 2, 3, 4, 5]
        [⟨2, [4, 5]⟩, ⟨1, [2, 4]⟩] [1, 2, 3]
      = [3]
    ∧ majorityClosure [1, 2, 3, 4, 5]
        [⟨2, [4, 5]⟩, ⟨1, [2, 4]⟩, ⟨3, [4, 5]⟩]
        [1, 2, 3]
      = [1] := by
  decide

/-- Majority closure is not antitone in
    certificates — the exact negation of Phase
    114's headline, for the relative rule. More
    certificates can leave somebody named who
    fewer cleared. -/
theorem majorityClosure_not_antitone_pardons :
    ¬ ∀ certsX certsY : List RehabProposal,
      (∀ p ∈ certsX, p ∈ certsY) →
      ∀ w : Nat,
        w ∈ majorityClosure [1, 2, 3, 4, 5] certsY
            [1, 2, 3]
          → w ∈ majorityClosure [1, 2, 3, 4, 5] certsX
            [1, 2, 3] := by
  intro h
  have h1 : (1 : Nat) ∈ majorityClosure [1, 2, 3, 4, 5]
      [⟨2, [4, 5]⟩, ⟨1, [2, 4]⟩, ⟨3, [4, 5]⟩]
      [1, 2, 3] := by
    rw [majority_resurrection.2]
    exact List.mem_singleton_self 1
  have h2 := h [⟨2, [4, 5]⟩, ⟨1, [2, 4]⟩]
    [⟨2, [4, 5]⟩, ⟨1, [2, 4]⟩, ⟨3, [4, 5]⟩]
    (by decide) 1 h1
  rw [majority_resurrection.1] at h2
  exact absurd h2 (by decide)
