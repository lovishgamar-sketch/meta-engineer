import PardonSubsetGate

/-! Phase 114: Threshold pardon gate — buying back
part of the veto without paying Phase 112's price.

Phase 113 left a stark trade: the exact rule
(approvers = the whole active set) keeps the
unanimity veto but its closure is not monotone in
certificates (Phase 112); the subset rule (any
nonempty set of active approvers) is monotone but
a single approver pardons and a withholding witness
has no veto. This phase evaluates the interpolation
a deployment would reach for next: the *threshold*
rule (`thresholdPardonCertOk k`) — subset-valid
*and* at least `k` approvers. Approvers are still
duplicate-free and all active, so `k` counts
distinct modelled ids, no culprit approves, and
there is still no self-pardon.

What is proved:

* The ladder is real and ordered. `k = 0` and
  `k = 1` are exactly the subset rule
  (`threshold_zero_eq_subset`,
  `threshold_one_eq_subset` — the subset rule's
  nonemptiness already forces one approver, so
  `k = 0` cannot smuggle in an empty-approver
  pardon). Raising `k` only ever refuses more
  (`threshold_antitone_k`), and the refusal bites:
  a certificate with fewer than `k` approvers is
  invalid however clean its approvers are
  (`threshold_invalid_of_length_lt`). That is the
  bought-back veto, stated precisely: any coalition
  that keeps the approver count below `k` blocks
  the pardon, where under the subset rule one
  approver sufficed.
* Exact certificates still validate at any
  threshold they meet (`exact_imp_threshold`):
  unanimity is the top of the ladder, not a
  different rule — an exact certificate is
  threshold-valid for every `k` up to its approver
  count, and (with a duplicate-free roster) for
  every `k` up to the active-set size
  (`exact_imp_threshold_of_active_le`).
* Monotonicity survives at every fixed `k`, which
  is the headline. The reason is structural: the
  threshold condition reads only the certificate,
  never the culprit list, so threshold validity
  persists when culprits shrink exactly as subset
  validity does
  (`thresholdPardonCertOk_of_culprits_subset`), and
  a threshold round *is* a subset round over the
  certificates meeting the threshold
  (`thresholdRound`, defined that way). Hence
  closure is antitone in certificates at fixed `k`
  (`thresholdClosure_antitone_pardons`): gossip
  delivering an extra certificate still cannot
  resurrect anybody — Phase 112's failure does not
  return at any `k`. Closure is also antitone in
  `k` the other way (`thresholdClosure_antitone_k`):
  raising the threshold never clears anybody a
  lower threshold left named.
* Closure is real, not fuel: one more threshold
  round at closure names exactly the same ids and
  no live threshold pardon remains
  (`thresholdClosure_fixed`,
  `thresholdClosure_no_live_pardon`), inherited
  from Phase 113's closure over the filtered pool.
* Concretely (`threshold_ladder_example`,
  `threshold_repairs_phase112`,
  `threshold_too_high_stalls`): one approver out of
  a four-member active set pardons under the subset
  rule but not at `k = 2`; two approvers pardon at
  `k = 2` while the exact rule still refuses.
  Phase 112's counterexample stays repaired at
  `k = 2` (closure `[3]` without the extra pardon,
  `[]` with it). But `k = 3` stalls that same
  cascade completely — the two-approver certificates
  are filtered out and nobody is cleared — so the
  threshold is a real dial with a failure mode at
  the top, not a free upgrade.

Design consequence: monotonicity under gossip does
not force the single-approver rule. Any fixed `k`
keeps it; what `k` trades is liveness of cascades
(certificates issued with fewer than `k` approvers
never fire) against the size of coalition needed
to pardon. Which `k` a deployment picks, and
whether `k` should track the active-set size
instead of being absolute, is governance; this
phase does not change the installed rule.

Honest scope: `k` is an absolute count of modelled
ids, not a fraction of the active set, and nothing
here chooses or justifies a value of `k`. Same
roster, batch rounds, not a gossip schedule.
Installation stays Phase 89's step. Modelled ids,
signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items — `k` distinct
ids are only as distinct as the identity layer
makes them. Certificate existence is not liveness.
No claim beyond what is proved here.
-/

/-- The threshold pardon rule: subset-valid (subject
    named, approvers duplicate-free, nonempty, all
    active) and at least `k` approvers. `k = 1` is
    Phase 113; larger `k` buys back part of the
    veto Phase 113 gave up. -/
def thresholdPardonCertOk (k : Nat)
    (roster culprits : List Nat)
    (p : RehabProposal) : Bool :=
  subsetPardonCertOk roster culprits p
    && decide (k ≤ p.approvers.length)

/-- The threshold rule unfolds exactly: subset-valid
    plus the approver-count condition. -/
theorem thresholdPardonCertOk_iff
    {k : Nat} {roster culprits : List Nat}
    {p : RehabProposal} :
    thresholdPardonCertOk k roster culprits p = true
      ↔ subsetPardonCertOk roster culprits p = true
        ∧ k ≤ p.approvers.length := by
  simp only [thresholdPardonCertOk, Bool.and_eq_true,
    decide_eq_true_eq]

/-- Threshold-valid implies subset-valid: the
    threshold only ever refuses certificates
    Phase 113 accepts. -/
theorem threshold_imp_subset
    {k : Nat} {roster culprits : List Nat}
    {p : RehabProposal}
    (h : thresholdPardonCertOk k roster culprits p
      = true) :
    subsetPardonCertOk roster culprits p = true :=
  (thresholdPardonCertOk_iff.mp h).1

/-- `k = 0` is exactly the subset rule: the subset
    rule's nonemptiness condition means `k = 0`
    cannot admit an empty-approver pardon. -/
theorem threshold_zero_eq_subset
    (roster culprits : List Nat) (p : RehabProposal) :
    thresholdPardonCertOk 0 roster culprits p
      = subsetPardonCertOk roster culprits p := by
  simp [thresholdPardonCertOk]

/-- `k = 1` is exactly the subset rule: subset
    validity already forces a nonempty approver
    list, so demanding one approver refuses nothing
    Phase 113 accepts. -/
theorem threshold_one_eq_subset
    (roster culprits : List Nat) (p : RehabProposal) :
    thresholdPardonCertOk 1 roster culprits p
      = subsetPardonCertOk roster culprits p := by
  by_cases h : subsetPardonCertOk roster culprits p
      = true
  · have hlen := (subsetPardonCertOk_iff.mp h).2.2.1
    simp [thresholdPardonCertOk, h,
      show 1 ≤ p.approvers.length from hlen]
  · simp [thresholdPardonCertOk,
      Bool.eq_false_iff.mpr h]

/-- Raising the threshold only refuses more: valid
    at `k'` implies valid at every `k ≤ k'`. -/
theorem threshold_antitone_k
    {k k' : Nat} (hk : k ≤ k')
    {roster culprits : List Nat} {p : RehabProposal}
    (h : thresholdPardonCertOk k' roster culprits p
      = true) :
    thresholdPardonCertOk k roster culprits p
      = true := by
  rw [thresholdPardonCertOk_iff] at h ⊢
  exact ⟨h.1, Nat.le_trans hk h.2⟩

/-- The bought-back veto, precisely: fewer than `k`
    approvers is invalid however clean the approvers
    are. A coalition that keeps the approver count
    below `k` blocks the pardon. -/
theorem threshold_invalid_of_length_lt
    {k : Nat} {roster culprits : List Nat}
    {p : RehabProposal}
    (h : p.approvers.length < k) :
    thresholdPardonCertOk k roster culprits p
      ≠ true := by
  intro hok
  exact absurd (thresholdPardonCertOk_iff.mp hok).2
    (Nat.not_le_of_gt h)

/-- No approver under the threshold rule is a
    culprit, inherited from Phase 113. -/
theorem thresholdPardon_approver_not_culprit
    {k : Nat} {roster culprits : List Nat}
    {p : RehabProposal}
    (h : thresholdPardonCertOk k roster culprits p
      = true)
    {w : Nat} (hw : w ∈ p.approvers) :
    w ∉ culprits :=
  subsetPardon_approver_not_culprit
    (threshold_imp_subset h) hw

/-- No self-pardon under the threshold rule either. -/
theorem thresholdPardon_subject_not_approver
    {k : Nat} {roster culprits : List Nat}
    {p : RehabProposal}
    (h : thresholdPardonCertOk k roster culprits p
      = true) :
    p.subject ∉ p.approvers :=
  subsetPardon_subject_not_approver
    (threshold_imp_subset h)

/-- An exact-rule certificate is threshold-valid at
    every `k` up to its approver count: unanimity is
    the top of the ladder, not a different rule. -/
theorem exact_imp_threshold
    {k : Nat} {roster culprits : List Nat}
    {p : RehabProposal}
    (h : pardonCertOk roster culprits p = true)
    (hk : k ≤ p.approvers.length) :
    thresholdPardonCertOk k roster culprits p
      = true :=
  thresholdPardonCertOk_iff.mpr
    ⟨pardonCertOk_imp_subsetPardonCertOk h, hk⟩

/-- With a duplicate-free roster, an exact-rule
    certificate is threshold-valid at every `k` up
    to the active-set size: its approvers cover the
    active set, so there are at least that many. -/
theorem exact_imp_threshold_of_active_le
    {k : Nat} {roster culprits : List Nat}
    (hroster : roster.Nodup) {p : RehabProposal}
    (h : pardonCertOk roster culprits p = true)
    (hk : k ≤ (activeSigners roster culprits).length) :
    thresholdPardonCertOk k roster culprits p
      = true := by
  apply exact_imp_threshold h
  refine Nat.le_trans hk ?_
  have hact : (activeSigners roster culprits).Nodup := by
    unfold activeSigners honestSigners
    exact nodup_filter_of_nodup _ hroster
  exact List.Nodup.length_le_of_subset hact
    (pardonCertOk_iff.mp h).2.2.2.1

/-- The mechanism that keeps monotonicity at every
    `k`: threshold validity persists when the culprit
    list shrinks. The count condition reads only the
    certificate, and subset validity persists by
    Phase 113. -/
theorem thresholdPardonCertOk_of_culprits_subset
    {k : Nat} {roster c₁ c₂ : List Nat}
    {p : RehabProposal}
    (hsub : ∀ w ∈ c₂, w ∈ c₁)
    (hsubj : p.subject ∈ c₂)
    (h : thresholdPardonCertOk k roster c₁ p = true) :
    thresholdPardonCertOk k roster c₂ p = true := by
  rw [thresholdPardonCertOk_iff] at h ⊢
  exact ⟨subsetPardonCertOk_of_culprits_subset
    hsub hsubj h.1, h.2⟩

/-- The certificates meeting threshold `k`. The
    filter reads only each certificate, never the
    culprit list — that independence is why the
    threshold rule inherits Phase 113's machinery
    instead of needing its own. -/
def thresholdCerts (k : Nat)
    (certs : List RehabProposal) :
    List RehabProposal :=
  certs.filter (fun p =>
    decide (k ≤ p.approvers.length))

/-- Membership in the threshold pool is exactly
    being carried and meeting the count. -/
theorem mem_thresholdCerts
    {k : Nat} {certs : List RehabProposal}
    {p : RehabProposal} :
    p ∈ thresholdCerts k certs
      ↔ p ∈ certs ∧ k ≤ p.approvers.length := by
  simp [thresholdCerts]

/-- One threshold round is one subset round over the
    threshold pool: the count condition does not
    depend on who is currently named, so it can be
    applied to the pool once, up front. -/
def thresholdRound (k : Nat) (roster : List Nat)
    (certs : List RehabProposal)
    (culprits : List Nat) : List Nat :=
  subsetRound roster (thresholdCerts k certs)
    culprits

/-- Exactness of a threshold round: `w` survives iff
    `w` was named and no carried threshold-valid
    certificate pardons `w`. -/
theorem mem_thresholdRound_iff
    {k : Nat} {roster : List Nat}
    {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat} :
    w ∈ thresholdRound k roster certs culprits
      ↔ w ∈ culprits
        ∧ ∀ p ∈ certs,
            thresholdPardonCertOk k roster culprits p
                = true
              → w ≠ p.subject := by
  rw [thresholdRound, mem_subsetRound_iff]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨hw, fun p hp hok => ?_⟩
    exact hno p
      (mem_thresholdCerts.mpr
        ⟨hp, (thresholdPardonCertOk_iff.mp hok).2⟩)
      (threshold_imp_subset hok)
  · rintro ⟨hw, hno⟩
    refine ⟨hw, fun p hp hok => ?_⟩
    rw [mem_thresholdCerts] at hp
    exact hno p hp.1
      (thresholdPardonCertOk_iff.mpr ⟨hok, hp.2⟩)

/-- Threshold closure: Phase 113 closure over the
    threshold pool, same distinct-count fuel. -/
def thresholdClosure (k : Nat) (roster : List Nat)
    (certs : List RehabProposal)
    (culprits : List Nat) : List Nat :=
  subsetClosure roster (thresholdCerts k certs)
    culprits

/-- Threshold closure fabricates nobody. -/
theorem thresholdClosure_subset_initial
    {k : Nat} {roster : List Nat}
    {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ thresholdClosure k roster certs
      culprits) :
    w ∈ culprits :=
  subsetClosure_subset_initial hw

/-- Threshold closure is genuinely closed: one more
    threshold round names exactly the same ids. -/
theorem thresholdClosure_fixed
    (k : Nat) (roster : List Nat)
    (certs : List RehabProposal)
    (culprits : List Nat) {w : Nat} :
    w ∈ thresholdRound k roster certs
        (thresholdClosure k roster certs culprits)
      ↔ w ∈ thresholdClosure k roster certs
        culprits :=
  subsetClosure_fixed roster
    (thresholdCerts k certs) culprits

/-- At threshold closure no live threshold pardon
    remains. -/
theorem thresholdClosure_no_live_pardon
    {k : Nat} {roster : List Nat}
    {certs : List RehabProposal}
    {culprits : List Nat} {p : RehabProposal}
    (hp : p ∈ certs)
    (hok : thresholdPardonCertOk k roster
        (thresholdClosure k roster certs culprits) p
      = true) :
    p.subject ∉ thresholdClosure k roster certs
      culprits :=
  subsetClosure_no_live_pardon
    (mem_thresholdCerts.mpr
      ⟨hp, (thresholdPardonCertOk_iff.mp hok).2⟩)
    (threshold_imp_subset hok)

/-- Headline: at every fixed `k`, threshold closure
    is antitone in certificates. More certificates
    never leave anybody named who fewer cleared —
    Phase 112's resurrection does not return at any
    threshold, because the count condition is
    culprit-independent and Phase 113's monotonicity
    carries over the filtered pool. -/
theorem thresholdClosure_antitone_pardons
    {k : Nat} {roster : List Nat}
    {certsX certsY : List RehabProposal}
    {culprits : List Nat}
    (hcerts : ∀ p ∈ certsX, p ∈ certsY)
    {w : Nat}
    (hw : w ∈ thresholdClosure k roster certsY
      culprits) :
    w ∈ thresholdClosure k roster certsX culprits := by
  apply subsetClosure_antitone_pardons _ hw
  intro p hp
  rw [mem_thresholdCerts] at hp ⊢
  exact ⟨hcerts p hp.1, hp.2⟩

/-- Raising the threshold never clears more: anybody
    still named at the lower threshold's closure is
    still named at the higher one's. The dial trades
    cascade liveness for coalition size, in one
    direction only. -/
theorem thresholdClosure_antitone_k
    {k k' : Nat} (hk : k ≤ k') {roster : List Nat}
    {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ thresholdClosure k roster certs
      culprits) :
    w ∈ thresholdClosure k' roster certs culprits := by
  apply subsetClosure_antitone_pardons _ hw
  intro p hp
  rw [mem_thresholdCerts] at hp ⊢
  exact ⟨hp.1, Nat.le_trans hk hp.2⟩

/-- The ladder, concretely: with a four-member
    active set, one approver pardons under the
    subset rule but not at `k = 2`, and two approvers
    pardon at `k = 2` while the exact rule still
    refuses. The threshold sits strictly between
    Phase 113 and unanimity. Checked by `decide`. -/
theorem threshold_ladder_example :
    subsetPardonCertOk [2, 3, 4, 5] [1] ⟨1, [2]⟩
      = true
    ∧ thresholdPardonCertOk 2 [2, 3, 4, 5] [1]
        ⟨1, [2]⟩ ≠ true
    ∧ thresholdPardonCertOk 2 [2, 3, 4, 5] [1]
        ⟨1, [2, 3]⟩ = true
    ∧ pardonCertOk [2, 3, 4, 5] [1] ⟨1, [2, 3]⟩
      ≠ true := by
  decide

/-- Phase 112's counterexample stays repaired at
    `k = 2`: closure names `[3]` without the extra
    pardon and `[]` with it, exactly as Phase 113.
    Buying back a two-approver floor did not cost
    monotonicity on the case that broke the exact
    rule. Checked by `decide`. -/
theorem threshold_repairs_phase112 :
    thresholdClosure 2 [2, 3, 4, 5]
        [⟨2, [4, 5]⟩, ⟨1, [2, 4, 5]⟩] [1, 2, 3]
      = [3]
    ∧ thresholdClosure 2 [2, 3, 4, 5]
        [⟨2, [4, 5]⟩, ⟨1, [2, 4, 5]⟩, ⟨3, [4, 5]⟩]
        [1, 2, 3]
      = [] := by
  decide

/-- The dial's failure mode: at `k = 3` the same
    cascade stalls completely, with or without the
    extra pardon — the two-approver certificates
    never fire, so the three-approver certificate's
    approver is never cleared. A threshold above
    what certificates are actually issued with is a
    pardon rule that pardons nobody. Checked by
    `decide`. -/
theorem threshold_too_high_stalls :
    thresholdClosure 3 [2, 3, 4, 5]
        [⟨2, [4, 5]⟩, ⟨1, [2, 4, 5]⟩] [1, 2, 3]
      = [1, 2, 3]
    ∧ thresholdClosure 3 [2, 3, 4, 5]
        [⟨2, [4, 5]⟩, ⟨1, [2, 4, 5]⟩, ⟨3, [4, 5]⟩]
        [1, 2, 3]
      = [1, 2, 3] := by
  decide
