import MajorityPardonGate

/-! Phase 116: Fixed-denominator pardon gate — a
majority frozen at issuance keeps monotonicity;
the price is staleness.

Phase 115 proved strict majority of the *current*
active set resurrects: clearing somebody enlarges
the active set, raises the bar, and a certificate
that was a majority stops being one. It named the
untried alternative: fix the denominator at
issuance time rather than evaluation time. This
phase proves that alternative.

A `FixedDenomCert` carries its denominator `denom`
(the active-set size when issued) inside the
certificate. Validity is subset-valid (Phase 113)
plus `denom < 2 * approvers.length`: approvers were
a strict majority of the issuance-time active set.
The count condition now reads only the certificate,
never the culprit list — exactly the independence
Phase 114 identified as the mechanism behind
monotonicity. So validity persists as culprits
shrink (`fixedDenom_validity_persistent`, the exact
negation of Phase 115's
`majority_validity_not_persistent`), the rule is a
culprit-independent pool filter over Phase 113
closure, and headline
`fixedDenomClosure_antitone_pardons` holds: more
certificates never leave anybody named who fewer
cleared. On Phase 115's own counterexample the
resurrection is repaired
(`fixedDenom_repairs_phase115`): closure `[3]`
without the extra pardon, `[]` with it. At
issuance the two rules agree exactly
(`fixedDenom_eq_majority_at_issuance`): when
`denom` equals the current active-set size, fixed
denominator *is* majority. They diverge only as
the active set moves after issuance.

The price is staleness, in both directions, and it
is proved, not hidden. A denominator frozen when
the active set was small admits a pardon by a
minority of the current active set
(`fixedDenom_stale_small_admits_minority`): one
approver of four pardons with `denom = 1`, where
current majority refuses — the veto Phase 115
bought is only as fresh as the denominator. A
denominator frozen when the active set was large
stalls the cascade completely
(`fixedDenom_stale_large_stalls`): the same
certificates that repair Phase 115 at honest
denominators pardon nobody at `denom = 5`.
Monotonicity is recovered, but governance must now
bound denominator age or re-issue; nothing here
chooses or justifies such a bound, and a forged or
misreported denominator is indistinguishable inside
this model — binding `denom` to a real issuance
state is a deployment/TCB item, like signature
binding. This phase does not change the installed
rule.

Honest scope: modelled ids, shared roster, batch
rounds, not a gossip schedule. Installation stays
Phase 89's step. Modelled ids, signature binding,
denominator authenticity, Sybil resistance and
gossip delivery remain TCB/deployment items.
Certificate existence is not liveness. No claim
beyond what is proved here.
-/

/-- A pardon certificate with its majority
    denominator frozen at issuance: the proposal
    plus the active-set size it was issued
    against. -/
structure FixedDenomCert where
  proposal : RehabProposal
  denom : Nat
deriving DecidableEq, Repr

/-- The fixed-denominator rule: subset-valid and
    approvers a strict majority of the frozen
    denominator. The count condition reads only
    the certificate. -/
def fixedDenomPardonCertOk (roster culprits : List Nat)
    (c : FixedDenomCert) : Bool :=
  subsetPardonCertOk roster culprits c.proposal
    && decide (c.denom
        < 2 * c.proposal.approvers.length)

/-- The fixed-denominator rule unfolds exactly. -/
theorem fixedDenomPardonCertOk_iff
    {roster culprits : List Nat} {c : FixedDenomCert} :
    fixedDenomPardonCertOk roster culprits c = true
      ↔ subsetPardonCertOk roster culprits c.proposal
          = true
        ∧ c.denom < 2 * c.proposal.approvers.length := by
  simp only [fixedDenomPardonCertOk, Bool.and_eq_true,
    decide_eq_true_eq]

/-- Fixed-denominator-valid implies subset-valid. -/
theorem fixedDenom_imp_subset
    {roster culprits : List Nat} {c : FixedDenomCert}
    (h : fixedDenomPardonCertOk roster culprits c
      = true) :
    subsetPardonCertOk roster culprits c.proposal
      = true :=
  (fixedDenomPardonCertOk_iff.mp h).1

/-- The veto against the frozen denominator,
    precisely: approvers at or below half the
    denominator never pardon. -/
theorem fixedDenom_invalid_of_not_majority
    {roster culprits : List Nat} {c : FixedDenomCert}
    (h : 2 * c.proposal.approvers.length ≤ c.denom) :
    fixedDenomPardonCertOk roster culprits c ≠ true := by
  intro hok
  exact absurd (fixedDenomPardonCertOk_iff.mp hok).2
    (Nat.not_lt_of_ge h)

/-- No approver under the fixed-denominator rule is
    a culprit, inherited from Phase 113. -/
theorem fixedDenomPardon_approver_not_culprit
    {roster culprits : List Nat} {c : FixedDenomCert}
    (h : fixedDenomPardonCertOk roster culprits c
      = true)
    {w : Nat} (hw : w ∈ c.proposal.approvers) :
    w ∉ culprits :=
  subsetPardon_approver_not_culprit
    (fixedDenom_imp_subset h) hw

/-- No self-pardon under the fixed-denominator
    rule. -/
theorem fixedDenomPardon_subject_not_approver
    {roster culprits : List Nat} {c : FixedDenomCert}
    (h : fixedDenomPardonCertOk roster culprits c
      = true) :
    c.proposal.subject ∉ c.proposal.approvers :=
  subsetPardon_subject_not_approver
    (fixedDenom_imp_subset h)

/-- At issuance the rules agree exactly: when the
    frozen denominator equals the current active-set
    size, fixed-denominator validity *is* Phase
    115 majority validity. Divergence is purely
    post-issuance movement of the active set. -/
theorem fixedDenom_eq_majority_at_issuance
    {roster culprits : List Nat} {c : FixedDenomCert}
    (hdenom : c.denom
      = (activeSigners roster culprits).length) :
    fixedDenomPardonCertOk roster culprits c
      = majorityPardonCertOk roster culprits
          c.proposal := by
  unfold fixedDenomPardonCertOk majorityPardonCertOk
  rw [hdenom]

/-- A smaller denominator only admits more: valid
    at `denom'` implies valid at every
    `denom ≤ denom'` for the same proposal. The
    staleness dial turns one way. -/
theorem fixedDenom_antitone_denom
    {roster culprits : List Nat} {p : RehabProposal}
    {d d' : Nat} (hd : d ≤ d')
    (h : fixedDenomPardonCertOk roster culprits
      ⟨p, d'⟩ = true) :
    fixedDenomPardonCertOk roster culprits ⟨p, d⟩
      = true := by
  rw [fixedDenomPardonCertOk_iff] at h ⊢
  exact ⟨h.1, Nat.lt_of_le_of_lt hd h.2⟩

/-- An exact-rule certificate is fixed-denominator
    valid at every denominator below twice its
    approver count. -/
theorem exact_imp_fixedDenom
    {roster culprits : List Nat} {p : RehabProposal}
    {d : Nat}
    (h : pardonCertOk roster culprits p = true)
    (hd : d < 2 * p.approvers.length) :
    fixedDenomPardonCertOk roster culprits ⟨p, d⟩
      = true :=
  fixedDenomPardonCertOk_iff.mpr
    ⟨pardonCertOk_imp_subsetPardonCertOk h, hd⟩

/-- The mechanism Phase 115 lacked: fixed-
    denominator validity persists when the culprit
    list shrinks (subject still named). The count
    condition reads only the certificate, and
    subset validity persists by Phase 113. Exact
    negation of `majority_validity_not_persistent`'s
    mechanism. -/
theorem fixedDenom_validity_persistent
    {roster c₁ c₂ : List Nat} {c : FixedDenomCert}
    (hsub : ∀ w ∈ c₂, w ∈ c₁)
    (hsubj : c.proposal.subject ∈ c₂)
    (h : fixedDenomPardonCertOk roster c₁ c = true) :
    fixedDenomPardonCertOk roster c₂ c = true := by
  rw [fixedDenomPardonCertOk_iff] at h ⊢
  exact ⟨subsetPardonCertOk_of_culprits_subset
    hsub hsubj h.1, h.2⟩

/-- The pool of proposals whose frozen denominator
    is met. The filter reads only each certificate,
    never the culprit list — that independence is
    why this rule inherits Phase 113's machinery. -/
def fixedDenomPool (certs : List FixedDenomCert) :
    List RehabProposal :=
  (certs.filter (fun c => decide (c.denom
    < 2 * c.proposal.approvers.length))).map
    FixedDenomCert.proposal

/-- Membership in the pool is exactly being the
    proposal of a carried certificate meeting its
    frozen denominator. -/
theorem mem_fixedDenomPool
    {certs : List FixedDenomCert} {p : RehabProposal} :
    p ∈ fixedDenomPool certs
      ↔ ∃ c ∈ certs, c.denom
          < 2 * c.proposal.approvers.length
        ∧ c.proposal = p := by
  simp only [fixedDenomPool, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc, hdenom⟩, rfl⟩
    exact ⟨c, hc, hdenom, rfl⟩
  · rintro ⟨c, hc, hdenom, rfl⟩
    exact ⟨c, ⟨hc, hdenom⟩, rfl⟩

/-- One fixed-denominator round is one subset round
    over the pool. -/
def fixedDenomRound (roster : List Nat)
    (certs : List FixedDenomCert)
    (culprits : List Nat) : List Nat :=
  subsetRound roster (fixedDenomPool certs) culprits

/-- Exactness of a fixed-denominator round: `w`
    survives iff named and no carried
    fixed-denominator-valid certificate pardons
    `w`. -/
theorem mem_fixedDenomRound_iff
    {roster : List Nat} {certs : List FixedDenomCert}
    {culprits : List Nat} {w : Nat} :
    w ∈ fixedDenomRound roster certs culprits
      ↔ w ∈ culprits
        ∧ ∀ c ∈ certs,
            fixedDenomPardonCertOk roster culprits c
                = true
              → w ≠ c.proposal.subject := by
  rw [fixedDenomRound, mem_subsetRound_iff]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨hw, fun c hc hok => ?_⟩
    exact hno c.proposal
      (mem_fixedDenomPool.mpr
        ⟨c, hc, (fixedDenomPardonCertOk_iff.mp hok).2,
          rfl⟩)
      (fixedDenom_imp_subset hok)
  · rintro ⟨hw, hno⟩
    refine ⟨hw, fun p hp hok => ?_⟩
    rw [mem_fixedDenomPool] at hp
    obtain ⟨c, hc, hdenom, rfl⟩ := hp
    exact hno c hc
      (fixedDenomPardonCertOk_iff.mpr ⟨hok, hdenom⟩)

/-- Fixed-denominator closure: Phase 113 closure
    over the pool, same distinct-count fuel. -/
def fixedDenomClosure (roster : List Nat)
    (certs : List FixedDenomCert)
    (culprits : List Nat) : List Nat :=
  subsetClosure roster (fixedDenomPool certs)
    culprits

/-- Fixed-denominator closure fabricates nobody. -/
theorem fixedDenomClosure_subset_initial
    {roster : List Nat} {certs : List FixedDenomCert}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ fixedDenomClosure roster certs
      culprits) :
    w ∈ culprits :=
  subsetClosure_subset_initial hw

/-- Fixed-denominator closure is genuinely closed:
    one more round names exactly the same ids. -/
theorem fixedDenomClosure_fixed
    (roster : List Nat) (certs : List FixedDenomCert)
    (culprits : List Nat) {w : Nat} :
    w ∈ fixedDenomRound roster certs
        (fixedDenomClosure roster certs culprits)
      ↔ w ∈ fixedDenomClosure roster certs
        culprits :=
  subsetClosure_fixed roster
    (fixedDenomPool certs) culprits

/-- At fixed-denominator closure no live pardon
    remains. -/
theorem fixedDenomClosure_no_live_pardon
    {roster : List Nat} {certs : List FixedDenomCert}
    {culprits : List Nat} {c : FixedDenomCert}
    (hc : c ∈ certs)
    (hok : fixedDenomPardonCertOk roster
        (fixedDenomClosure roster certs culprits) c
      = true) :
    c.proposal.subject ∉ fixedDenomClosure roster
      certs culprits :=
  subsetClosure_no_live_pardon
    (mem_fixedDenomPool.mpr
      ⟨c, hc, (fixedDenomPardonCertOk_iff.mp hok).2,
        rfl⟩)
    (fixedDenom_imp_subset hok)

/-- Headline: fixed-denominator closure is antitone
    in certificates. More certificates never leave
    anybody named who fewer cleared — Phase 115's
    resurrection does not return once the
    denominator is frozen in the certificate,
    because the count condition is
    culprit-independent and Phase 113's
    monotonicity carries over the pool. -/
theorem fixedDenomClosure_antitone_pardons
    {roster : List Nat}
    {certsX certsY : List FixedDenomCert}
    {culprits : List Nat}
    (hcerts : ∀ c ∈ certsX, c ∈ certsY)
    {w : Nat}
    (hw : w ∈ fixedDenomClosure roster certsY
      culprits) :
    w ∈ fixedDenomClosure roster certsX culprits := by
  apply subsetClosure_antitone_pardons _ hw
  intro p hp
  rw [mem_fixedDenomPool] at hp ⊢
  obtain ⟨c, hc, hdenom, rfl⟩ := hp
  exact ⟨c, hcerts c hc, hdenom, rfl⟩

/-- Phase 115's counterexample, repaired at honest
    issuance denominators: `⟨2,[4,5]⟩` and
    `⟨3,[4,5]⟩` issued against the two-member
    active set, `⟨1,[2,4]⟩` against the
    three-member set it was a majority of. Closure
    is `[3]` without the extra pardon and `[]`
    with it — 1 is cleared either way, because
    `[2,4]` stays a majority of its frozen
    denominator 3 even after the active set grows
    to four. Checked by `decide`. -/
theorem fixedDenom_repairs_phase115 :
    fixedDenomClosure [1, 2, 3, 4, 5]
        [⟨⟨2, [4, 5]⟩, 2⟩, ⟨⟨1, [2, 4]⟩, 3⟩]
        [1, 2, 3]
      = [3]
    ∧ fixedDenomClosure [1, 2, 3, 4, 5]
        [⟨⟨2, [4, 5]⟩, 2⟩, ⟨⟨1, [2, 4]⟩, 3⟩,
          ⟨⟨3, [4, 5]⟩, 2⟩]
        [1, 2, 3]
      = [] := by
  decide

/-- The price, first direction: a denominator
    frozen when the active set was small admits a
    minority pardon. One approver of a four-member
    active set pardons at `denom = 1`, where
    current majority (Phase 115) refuses. The veto
    is only as fresh as the denominator.
    Checked by `decide`. -/
theorem fixedDenom_stale_small_admits_minority :
    fixedDenomPardonCertOk [1, 2, 3, 4, 5] [1]
        ⟨⟨1, [2]⟩, 1⟩ = true
    ∧ majorityPardonCertOk [1, 2, 3, 4, 5] [1]
        ⟨1, [2]⟩ ≠ true := by
  decide

/-- The price, second direction: denominators
    frozen when the active set was large stall the
    cascade completely. The certificates that
    repair Phase 115 pardon nobody at `denom = 5`,
    with or without the extra pardon — a
    denominator above what approvers can meet is a
    pardon rule that pardons nobody.
    Checked by `decide`. -/
theorem fixedDenom_stale_large_stalls :
    fixedDenomClosure [1, 2, 3, 4, 5]
        [⟨⟨2, [4, 5]⟩, 5⟩, ⟨⟨1, [2, 4]⟩, 5⟩]
        [1, 2, 3]
      = [1, 2, 3]
    ∧ fixedDenomClosure [1, 2, 3, 4, 5]
        [⟨⟨2, [4, 5]⟩, 5⟩, ⟨⟨1, [2, 4]⟩, 5⟩,
          ⟨⟨3, [4, 5]⟩, 5⟩]
        [1, 2, 3]
      = [1, 2, 3] := by
  decide
