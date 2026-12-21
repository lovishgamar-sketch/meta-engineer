import PardonMonotonicityGate

/-! Phase 113: Pardon subset gate — the design
question Phase 112 exposed, answered with its
price tag attached.

Phase 112 proved closure under the exact
active-set rule (approvers *exactly* the active
set, Phase 101) is not monotone in certificates:
an extra genuine pardon can clear an approver,
overshoot a later certificate's approver list,
and leave somebody named who would otherwise
have been cleared. It left open whether the rule
should change. This phase evaluates the natural
alternative instead of assuming it: the *subset*
rule (`subsetPardonCertOk`) — subject named,
approvers duplicate-free and nonempty, and every
approver active, but approvers need not be *all*
of the active set. Unanimity is dropped; "no
culprit approves" is kept.

What is proved:

* The subset rule is a strict weakening of the
  exact rule (`pardonCertOk_imp_subsetPardonCertOk`,
  `subset_pardon_strictly_weaker`): every exact
  certificate validates, and some certificates
  validate that the exact rule refuses — concretely
  one approver out of a two-member active set.
  That is the price, stated plainly: the veto of
  a withholding active witness (Phase 101) is
  gone. A single active approver can pardon.
  What is *not* lost: no approver is a culprit
  (`subsetPardon_approver_not_culprit`) and there
  is no self-pardon
  (`subsetPardon_subject_not_approver`), because
  approvers must still be active.
* The mechanism that broke monotonicity is gone:
  subset validity *persists* when culprits shrink
  (`subsetPardonCertOk_of_culprits_subset`). Under
  the exact rule, clearing somebody enlarges the
  active set and can invalidate a certificate
  whose approvers no longer match it exactly;
  under the subset rule, enlarging the active set
  can only help a certificate whose approvers
  were already all active, as long as its subject
  is still named.
* Headline: iterated subset reconciliation is
  monotone in certificates at *every* round count
  (`subsetIter_antitone_pardons`), hence at
  closure (`subsetClosure_antitone_pardons`): same
  roster, same starting naming, more certificates
  never leaves anybody named who fewer
  certificates cleared. The statement proved is
  slightly stronger — the better-supplied side may
  even start naming a subset. Gossip delivering an
  extra certificate can no longer resurrect
  anybody, which is exactly the property Phase 112
  showed the exact rule lacks.
* Closure is real, not just fuel: iterating the
  distinct-culprit count of rounds reaches a
  naming fixed point with no live subset pardon
  (`subsetClosure_fixed`,
  `subsetClosure_no_live_pardon`), by the same
  distinct-count measure as Phase 110.
* Phase 112's counterexample is repaired
  (`subset_pardon_repairs_phase112`): on its exact
  states, the subset closure names `[3]` without
  the extra certificate and `[]` with it — 1 is
  cleared either way, and the extra pardon only
  helps.

Design consequence, stated plainly: monotonicity
under gossip and the unanimity veto cannot both
be had from this rule shape; the exact rule buys
the veto and pays with non-monotone closure
(re-issuance against the new active set is the
workaround), the subset rule buys monotonicity
and pays with the veto. Which price a deployment
prefers is governance; this phase proves both
sides of the trade so the choice is made with
eyes open. This phase does not change the
installed rule — Phases 101–112 stand as they
are; it evaluates the alternative beside them.

Honest scope: same roster assumed, batch rounds
of one carrier's certificates, not a gossip
schedule; installation stays Phase 89's step.
Modelled ids, signature binding, Sybil resistance
and gossip delivery remain TCB/deployment items.
Certificate existence is not liveness. No claim
beyond what is proved here.
-/

/-- The subset pardon rule: subject really named,
    approvers duplicate-free, nonempty, and every
    approver active — but approvers need not exhaust
    the active set. Phase 101's unanimity is the
    one condition dropped. -/
def subsetPardonCertOk (roster culprits : List Nat)
    (p : RehabProposal) : Bool :=
  decide (p.subject ∈ culprits)
    && decide p.approvers.Nodup
    && decide (0 < p.approvers.length)
    && p.approvers.all (fun w =>
        (activeSigners roster culprits).contains w)

/-- The subset rule unfolds exactly: subject named,
    approvers duplicate-free, nonempty, all active. -/
theorem subsetPardonCertOk_iff
    {roster culprits : List Nat} {p : RehabProposal} :
    subsetPardonCertOk roster culprits p = true
      ↔ p.subject ∈ culprits
        ∧ p.approvers.Nodup
        ∧ 0 < p.approvers.length
        ∧ ∀ w ∈ p.approvers,
            w ∈ activeSigners roster culprits := by
  simp only [subsetPardonCertOk, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem]
  constructor
  · intro h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩

/-- Every exact-rule certificate validates under the
    subset rule: the subset rule accepts everything
    Phases 101–112 accept. Nonemptiness of approvers
    comes from the exact rule's nonempty active set
    being contained in the approvers. -/
theorem pardonCertOk_imp_subsetPardonCertOk
    {roster culprits : List Nat} {p : RehabProposal}
    (h : pardonCertOk roster culprits p = true) :
    subsetPardonCertOk roster culprits p = true := by
  rw [pardonCertOk_iff] at h
  rw [subsetPardonCertOk_iff]
  obtain ⟨w, hw⟩ :=
    List.exists_mem_of_length_pos h.2.2.2.2
  exact ⟨h.1, h.2.1,
    List.length_pos_of_mem (h.2.2.2.1 w hw),
    h.2.2.1⟩

/-- No approver under the subset rule is a culprit:
    approvers must be active, and the active set
    excludes culprits by construction. Dropping
    unanimity did not drop this. -/
theorem subsetPardon_approver_not_culprit
    {roster culprits : List Nat} {p : RehabProposal}
    (h : subsetPardonCertOk roster culprits p = true)
    {w : Nat} (hw : w ∈ p.approvers) :
    w ∉ culprits :=
  (mem_activeSigners.mp
    ((subsetPardonCertOk_iff.mp h).2.2.2 w hw)).2

/-- No self-pardon under the subset rule either: the
    subject is a culprit, approvers never are. -/
theorem subsetPardon_subject_not_approver
    {roster culprits : List Nat} {p : RehabProposal}
    (h : subsetPardonCertOk roster culprits p = true) :
    p.subject ∉ p.approvers := fun hw =>
  subsetPardon_approver_not_culprit h hw
    (subsetPardonCertOk_iff.mp h).1

/-- The mechanism Phase 112 lacked: subset validity
    persists when the culprit list shrinks. Clearing
    somebody enlarges the active set, and approvers
    who were all active stay all active; only the
    subject must still be named. Under the exact
    rule this is false — that is the whole of
    Phase 112's counterexample. -/
theorem subsetPardonCertOk_of_culprits_subset
    {roster c₁ c₂ : List Nat} {p : RehabProposal}
    (hsub : ∀ w ∈ c₂, w ∈ c₁)
    (hsubj : p.subject ∈ c₂)
    (h : subsetPardonCertOk roster c₁ p = true) :
    subsetPardonCertOk roster c₂ p = true := by
  rw [subsetPardonCertOk_iff] at h ⊢
  refine ⟨hsubj, h.2.1, h.2.2.1, fun w hw => ?_⟩
  have hact := mem_activeSigners.mp (h.2.2.2 w hw)
  exact mem_activeSigners.mpr
    ⟨hact.1, fun hw₂ => hact.2 (hsub w hw₂)⟩

/-- Subset validation sees culprits only as a set:
    same roster and same culprit membership give the
    same verdict, order and duplicates aside. -/
theorem subsetPardonCertOk_eq_of_culprits_mem_eq
    {roster c₁ c₂ : List Nat} {p : RehabProposal}
    (h : ∀ w, w ∈ c₁ ↔ w ∈ c₂) :
    subsetPardonCertOk roster c₁ p
      = subsetPardonCertOk roster c₂ p := by
  unfold subsetPardonCertOk
  rw [show decide (p.subject ∈ c₁)
        = decide (p.subject ∈ c₂) from by
      simp [h p.subject],
    activeSigners_eq_of_culprits_mem_eq h]

/-- One subset round: keep exactly the named ids no
    carried certificate, valid against the current
    culprits under the subset rule, pardons. -/
def subsetRound (roster : List Nat)
    (certs : List RehabProposal)
    (culprits : List Nat) : List Nat :=
  culprits.filter (fun w => decide
    (∀ p ∈ certs,
      subsetPardonCertOk roster culprits p = true
        → w ≠ p.subject))

/-- Exactness of a subset round: `w` survives iff
    `w` was named and no carried subset-valid
    certificate pardons `w`. -/
theorem mem_subsetRound_iff
    {roster : List Nat} {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat} :
    w ∈ subsetRound roster certs culprits
      ↔ w ∈ culprits
        ∧ ∀ p ∈ certs,
            subsetPardonCertOk roster culprits p
                = true
              → w ≠ p.subject := by
  rw [subsetRound, List.mem_filter]
  simp only [decide_eq_true_eq]

/-- A subset round fabricates nobody. -/
theorem subsetRound_subset
    {roster : List Nat} {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ subsetRound roster certs culprits) :
    w ∈ culprits :=
  (mem_subsetRound_iff.mp hw).1

/-- A subset round's naming depends only on who is
    named, not on culprit order or duplicates. -/
theorem subsetRound_mem_eq_of_mem_eq
    {roster : List Nat} {certs : List RehabProposal}
    {c₁ c₂ : List Nat}
    (h : ∀ w, w ∈ c₁ ↔ w ∈ c₂) {w : Nat} :
    w ∈ subsetRound roster certs c₁
      ↔ w ∈ subsetRound roster certs c₂ := by
  rw [mem_subsetRound_iff, mem_subsetRound_iff, h w]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨hw, fun p hp hok => hno p hp ?_⟩
    rw [subsetPardonCertOk_eq_of_culprits_mem_eq h]
    exact hok
  · rintro ⟨hw, hno⟩
    refine ⟨hw, fun p hp hok => hno p hp ?_⟩
    rw [← subsetPardonCertOk_eq_of_culprits_mem_eq h]
    exact hok

/-- Iterate subset rounds. -/
def subsetIter : Nat → List Nat
    → List RehabProposal → List Nat → List Nat
  | 0, _, _, culprits => culprits
  | n + 1, roster, certs, culprits =>
      subsetRound roster certs
        (subsetIter n roster certs culprits)

/-- Iterated naming never grows beyond the start. -/
theorem mem_subsetIter_subset_initial
    {n : Nat} {roster : List Nat}
    {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ subsetIter n roster certs culprits) :
    w ∈ culprits := by
  induction n with
  | zero => exact hw
  | succ n ih => exact ih (subsetRound_subset hw)

/-- Iterating from the first round onward is
    iterating the whole. -/
theorem subsetIter_succ_eq (n : Nat)
    (roster : List Nat) (certs : List RehabProposal)
    (culprits : List Nat) :
    subsetIter n roster certs
        (subsetRound roster certs culprits)
      = subsetIter (n + 1) roster certs culprits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show subsetRound roster certs
        (subsetIter n roster certs
          (subsetRound roster certs culprits)) = _
    rw [ih]
    rfl

/-- Headline: subset iteration is monotone in
    certificates at every round count. Same roster;
    if every certificate `certsX` carries is also
    carried by `certsY`, and `y` starts naming a
    subset of who `x` names (in particular, the
    same naming), then after any number of rounds
    `y` still names a subset of who `x` names.
    Extra certificates can only clear more people —
    the property Phase 112 proved the exact rule
    does not have. The engine is validity
    persistence: a certificate valid against `x`'s
    culprits stays valid against `y`'s subset. -/
theorem subsetIter_antitone_pardons
    {roster : List Nat}
    {certsX certsY : List RehabProposal}
    {cX cY : List Nat}
    (hcerts : ∀ p ∈ certsX, p ∈ certsY)
    (hstart : ∀ w ∈ cY, w ∈ cX)
    (n : Nat) {w : Nat}
    (hw : w ∈ subsetIter n roster certsY cY) :
    w ∈ subsetIter n roster certsX cX := by
  induction n generalizing w with
  | zero => exact hstart w hw
  | succ n ih =>
    have hw' : w ∈ subsetRound roster certsY
        (subsetIter n roster certsY cY) := hw
    rw [mem_subsetRound_iff] at hw'
    show w ∈ subsetRound roster certsX
      (subsetIter n roster certsX cX)
    rw [mem_subsetRound_iff]
    replace hw := hw'
    refine ⟨ih hw.1, fun p hp hok hweq => ?_⟩
    apply hw.2 p (hcerts p hp) _ hweq
    exact subsetPardonCertOk_of_culprits_subset
      (fun a ha => ih ha) (hweq ▸ hw.1) hok

/-- Some round within the distinct-culprit bound is
    a naming fixed point for subset iteration, by
    strong descent on the distinct count
    (Phase 110's measure): a round that changes
    naming strictly lowers it. -/
theorem subsetIter_reaches_fixed_point
    (roster : List Nat) (certs : List RehabProposal)
    (culprits : List Nat) :
    ∃ n ≤ (distinctIds culprits).length,
      ∀ w : Nat,
        w ∈ subsetRound roster certs
            (subsetIter n roster certs culprits)
          ↔ w ∈ subsetIter n roster certs culprits := by
  have key : ∀ k : Nat, ∀ c : List Nat,
      (distinctIds c).length ≤ k →
      ∃ n ≤ k, ∀ w : Nat,
        w ∈ subsetRound roster certs
            (subsetIter n roster certs c)
          ↔ w ∈ subsetIter n roster certs c := by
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
      exact ⟨fun h => absurd (subsetRound_subset h)
        (hempty w), fun h => absurd h (hempty w)⟩
    | succ k ih =>
      intro c hc
      by_cases hfixed : ∀ w : Nat,
          w ∈ subsetRound roster certs c ↔ w ∈ c
      · exact ⟨0, Nat.zero_le _, hfixed⟩
      · obtain ⟨w, hw⟩ : ∃ w : Nat,
            ¬ (w ∈ subsetRound roster certs c
              ↔ w ∈ c) :=
          Classical.byContradiction fun hcon =>
            hfixed fun a =>
              Classical.byContradiction fun ha =>
                hcon ⟨a, ha⟩
        have hw₂ : w ∈ c := by
          by_cases hnot : w ∈ c
          · exact hnot
          · exact absurd ⟨fun h =>
              absurd (subsetRound_subset h) hnot,
              fun h => absurd h hnot⟩ hw
        have hw₁ : w ∉ subsetRound roster certs c :=
          fun h => hw ⟨fun _ => hw₂, fun _ => h⟩
        have hlt : (distinctIds
              (subsetRound roster certs c)).length
            < (distinctIds c).length :=
          distinctIds_length_lt_of_strict_subset
            (fun a ha => subsetRound_subset ha) hw₂ hw₁
        obtain ⟨n, hn, hfix⟩ := ih
          (subsetRound roster certs c) (by omega)
        refine ⟨n + 1, by omega, fun a => ?_⟩
        rw [← subsetIter_succ_eq n roster certs c]
        exact hfix a
  exact key _ culprits (Nat.le_refl _)

/-- A naming fixed point of subset iteration stays
    fixed: round naming depends only on who is
    named, so once two consecutive rounds name the
    same ids, every later round does too. -/
theorem subsetIter_fixed_forever
    {roster : List Nat} {certs : List RehabProposal}
    {culprits : List Nat} {n : Nat}
    (hfixed : ∀ w : Nat,
      w ∈ subsetRound roster certs
          (subsetIter n roster certs culprits)
        ↔ w ∈ subsetIter n roster certs culprits)
    (m : Nat) {w : Nat} :
    w ∈ subsetIter (n + m) roster certs culprits
      ↔ w ∈ subsetIter n roster certs culprits := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    have hstep : subsetIter (n + (m + 1)) roster certs
          culprits
        = subsetRound roster certs
            (subsetIter (n + m) roster certs
              culprits) := by
      have harith : n + (m + 1) = (n + m) + 1 := by
        omega
      rw [harith]
      rfl
    rw [hstep,
      subsetRound_mem_eq_of_mem_eq (fun a => ih (w := a)),
      hfixed w]

/-- Subset closure: iterate exactly the initial
    distinct-culprit count of rounds — Phase 110's
    bound used as fuel, no search. -/
def subsetClosure (roster : List Nat)
    (certs : List RehabProposal)
    (culprits : List Nat) : List Nat :=
  subsetIter (distinctIds culprits).length roster
    certs culprits

/-- Subset closure fabricates nobody. -/
theorem subsetClosure_subset_initial
    {roster : List Nat} {certs : List RehabProposal}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ subsetClosure roster certs culprits) :
    w ∈ culprits :=
  mem_subsetIter_subset_initial hw

/-- Subset closure is genuinely closed: one more
    round names exactly the same ids, because the
    fixed round within the bound stays fixed up to
    the bound. Closure is the cascade exhausted,
    not fuel running out. -/
theorem subsetClosure_fixed
    (roster : List Nat) (certs : List RehabProposal)
    (culprits : List Nat) {w : Nat} :
    w ∈ subsetRound roster certs
        (subsetClosure roster certs culprits)
      ↔ w ∈ subsetClosure roster certs culprits := by
  obtain ⟨n, hn, hfixed⟩ :=
    subsetIter_reaches_fixed_point roster certs
      culprits
  have hfuel : (distinctIds culprits).length
      = n + ((distinctIds culprits).length - n) := by
    omega
  have hmem : ∀ a : Nat,
      a ∈ subsetClosure roster certs culprits
        ↔ a ∈ subsetIter n roster certs culprits := by
    intro a
    unfold subsetClosure
    rw [hfuel]
    exact subsetIter_fixed_forever hfixed _
  rw [subsetRound_mem_eq_of_mem_eq hmem, hfixed w,
    ← hmem w]

/-- At subset closure no live pardon remains: no
    carried certificate valid against the closed
    culprits pardons a named id. -/
theorem subsetClosure_no_live_pardon
    {roster : List Nat} {certs : List RehabProposal}
    {culprits : List Nat} {p : RehabProposal}
    (hp : p ∈ certs)
    (hok : subsetPardonCertOk roster
        (subsetClosure roster certs culprits) p
      = true) :
    p.subject ∉ subsetClosure roster certs
      culprits := by
  intro hsubj
  have hround := (subsetClosure_fixed roster certs
    culprits (w := p.subject)).mpr hsubj
  exact (mem_subsetRound_iff.mp hround).2 p hp hok
    rfl

/-- Closure form of the headline: same roster, same
    starting naming, more certificates never leaves
    anybody named at subset closure who fewer
    certificates cleared. This is the exact negation
    of Phase 112's headline for the exact rule. -/
theorem subsetClosure_antitone_pardons
    {roster : List Nat}
    {certsX certsY : List RehabProposal}
    {culprits : List Nat}
    (hcerts : ∀ p ∈ certsX, p ∈ certsY)
    {w : Nat}
    (hw : w ∈ subsetClosure roster certsY culprits) :
    w ∈ subsetClosure roster certsX culprits :=
  subsetIter_antitone_pardons hcerts
    (fun _a ha => ha) _ hw

/-- The price, concretely: the subset rule is
    strictly weaker. One approver out of a
    two-member active set pardons under the subset
    rule while the exact rule refuses, and the
    other active witness — who withheld approval —
    has no veto. Monotonicity is bought with
    unanimity. Checked by `decide`. -/
theorem subset_pardon_strictly_weaker :
    ∃ roster culprits : List Nat, ∃ p : RehabProposal,
      subsetPardonCertOk roster culprits p = true
      ∧ pardonCertOk roster culprits p ≠ true
      ∧ (∃ w ∈ activeSigners roster culprits,
          w ∉ p.approvers) := by
  exact ⟨[2, 3, 4, 5], [1, 2, 3], ⟨2, [4]⟩, by decide⟩

/-- Phase 112's counterexample, repaired: on its
    exact roster, culprits and certificates, subset
    closure names `[3]` without the extra pardon
    and `[]` with it. 1 is cleared either way; the
    extra genuine pardon only helps, instead of
    resurrecting 1 by overshooting the active set.
    Checked by `decide`. -/
theorem subset_pardon_repairs_phase112 :
    subsetClosure [2, 3, 4, 5]
        [⟨2, [4, 5]⟩, ⟨1, [2, 4, 5]⟩] [1, 2, 3]
      = [3]
    ∧ subsetClosure [2, 3, 4, 5]
        [⟨2, [4, 5]⟩, ⟨1, [2, 4, 5]⟩, ⟨3, [4, 5]⟩]
        [1, 2, 3]
      = []
    ∧ 1 ∉ subsetClosure [2, 3, 4, 5]
        [⟨2, [4, 5]⟩, ⟨1, [2, 4, 5]⟩] [1, 2, 3]
    ∧ 1 ∉ subsetClosure [2, 3, 4, 5]
        [⟨2, [4, 5]⟩, ⟨1, [2, 4, 5]⟩, ⟨3, [4, 5]⟩]
        [1, 2, 3] := by
  decide
