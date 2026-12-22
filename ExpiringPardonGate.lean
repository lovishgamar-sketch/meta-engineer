import FixedDenominatorPardonGate

/-! Phase 117: Expiring fixed-denominator pardon
gate — bounding denominator staleness by epoch
without giving monotonicity back.

Phase 116 recovered monotonicity by freezing the
majority denominator in the certificate, and proved
the price: a denominator frozen small admits a
minority pardon forever, one frozen large stalls
forever. It said governance must bound denominator
age or re-issue, and chose no bound. This phase
proves one such bound and exactly what it costs.

An `ExpiringCert` is a Phase 116 certificate plus
the epoch it was issued at. At evaluation epoch
`now` with window `window`, it is valid iff it is
fixed-denominator valid and `issued ≤ now ≤
issued + window`. The freshness condition reads
only the certificate and the epoch parameters —
never the culprit list — so at any fixed epoch the
Phase 116 mechanism survives intact: validity
persists as culprits shrink
(`expiring_validity_persistent_culprits`) and
closure is antitone in certificates
(`expiringClosure_antitone_pardons`). Phase 115's
counterexample is still repaired inside the window
(`expiring_repairs_phase115_within_window`), and a
wider window never names anybody a narrower window
cleared (`expiringClosure_antitone_window`).

What expiry buys is a hard end to staleness: past
`issued + window` a certificate pardons nobody,
however favourable its frozen denominator
(`expiring_expired_invalid`), and Phase 116's
minority pardon is refused once its window closes
(`expiring_stale_small_refused_after_expiry`). A
certificate from the future is likewise inert
(`expiring_future_invalid`).

What expiry costs is persistence in time, proved
not hidden: validity is not persistent across
epochs (`expiring_validity_not_persistent_time`),
and after every window closes the cascade stalls
completely (`expiring_all_expired_stalls`) — the
named stay named until somebody re-issues against
a fresh denominator. Monotonicity is therefore a
per-epoch property here: more certificates never
hurt at a fixed epoch, but time itself can retire
a pardon that was live. No window length is chosen
or justified; that is governance, and a forged
`issued` epoch is indistinguishable inside this
model, so binding it to a real issuance time is a
deployment item, like denominator authenticity in
Phase 116. This phase does not change the
installed rule.

Honest scope: modelled ids and epochs, shared
roster, batch rounds, not a gossip schedule or a
clock. Installation stays Phase 89's step.
Modelled ids, signature binding, denominator and
epoch authenticity, Sybil resistance and gossip
delivery remain TCB/deployment items. Certificate
existence is not liveness. No claim beyond what is
proved here.
-/

/-- A fixed-denominator certificate stamped with
    the epoch it was issued at. -/
structure ExpiringCert where
  base : FixedDenomCert
  issued : Nat
deriving DecidableEq, Repr

/-- The expiring rule at epoch `now` with freshness
    `window`: fixed-denominator valid and inside
    `[issued, issued + window]`. Reads the
    certificate and the epoch parameters, never
    the culprit list beyond Phase 116's subset
    check. -/
def expiringPardonCertOk (roster culprits : List Nat)
    (now window : Nat) (c : ExpiringCert) : Bool :=
  fixedDenomPardonCertOk roster culprits c.base
    && decide (c.issued ≤ now)
    && decide (now ≤ c.issued + window)

/-- The expiring rule unfolds exactly. -/
theorem expiringPardonCertOk_iff
    {roster culprits : List Nat} {now window : Nat}
    {c : ExpiringCert} :
    expiringPardonCertOk roster culprits now window c
        = true
      ↔ fixedDenomPardonCertOk roster culprits c.base
            = true
        ∧ c.issued ≤ now
        ∧ now ≤ c.issued + window := by
  simp only [expiringPardonCertOk, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

/-- Expiring-valid implies Phase 116 valid. -/
theorem expiring_imp_fixedDenom
    {roster culprits : List Nat} {now window : Nat}
    {c : ExpiringCert}
    (h : expiringPardonCertOk roster culprits now
      window c = true) :
    fixedDenomPardonCertOk roster culprits c.base
      = true :=
  (expiringPardonCertOk_iff.mp h).1

/-- Expiring-valid implies subset-valid. -/
theorem expiring_imp_subset
    {roster culprits : List Nat} {now window : Nat}
    {c : ExpiringCert}
    (h : expiringPardonCertOk roster culprits now
      window c = true) :
    subsetPardonCertOk roster culprits
        c.base.proposal = true :=
  fixedDenom_imp_subset (expiring_imp_fixedDenom h)

/-- The expiry veto, precisely: past the window a
    certificate pardons nobody, whatever its
    frozen denominator says. -/
theorem expiring_expired_invalid
    {roster culprits : List Nat} {now window : Nat}
    {c : ExpiringCert}
    (h : c.issued + window < now) :
    expiringPardonCertOk roster culprits now window c
      ≠ true := by
  intro hok
  exact absurd (expiringPardonCertOk_iff.mp hok).2.2
    (Nat.not_le_of_gt h)

/-- A certificate issued in the future is inert. -/
theorem expiring_future_invalid
    {roster culprits : List Nat} {now window : Nat}
    {c : ExpiringCert}
    (h : now < c.issued) :
    expiringPardonCertOk roster culprits now window c
      ≠ true := by
  intro hok
  exact absurd (expiringPardonCertOk_iff.mp hok).2.1
    (Nat.not_le_of_gt h)

/-- No approver under the expiring rule is a
    culprit, inherited from Phase 113 via 116. -/
theorem expiringPardon_approver_not_culprit
    {roster culprits : List Nat} {now window : Nat}
    {c : ExpiringCert}
    (h : expiringPardonCertOk roster culprits now
      window c = true)
    {w : Nat} (hw : w ∈ c.base.proposal.approvers) :
    w ∉ culprits :=
  fixedDenomPardon_approver_not_culprit
    (expiring_imp_fixedDenom h) hw

/-- No self-pardon under the expiring rule. -/
theorem expiringPardon_subject_not_approver
    {roster culprits : List Nat} {now window : Nat}
    {c : ExpiringCert}
    (h : expiringPardonCertOk roster culprits now
      window c = true) :
    c.base.proposal.subject
      ∉ c.base.proposal.approvers :=
  fixedDenomPardon_subject_not_approver
    (expiring_imp_fixedDenom h)

/-- At a fixed epoch, validity persists when the
    culprit list shrinks (subject still named):
    the freshness condition does not read the
    culprit list, so Phase 116 persistence carries
    over unchanged. -/
theorem expiring_validity_persistent_culprits
    {roster c₁ c₂ : List Nat} {now window : Nat}
    {c : ExpiringCert}
    (hsub : ∀ w ∈ c₂, w ∈ c₁)
    (hsubj : c.base.proposal.subject ∈ c₂)
    (h : expiringPardonCertOk roster c₁ now window c
      = true) :
    expiringPardonCertOk roster c₂ now window c
      = true := by
  rw [expiringPardonCertOk_iff] at h ⊢
  exact ⟨fixedDenom_validity_persistent hsub hsubj
    h.1, h.2⟩

/-- The pool of proposals live at this epoch: the
    filter reads only each certificate and the
    epoch parameters, never the culprit list —
    that independence is why this rule inherits
    Phase 113's machinery at a fixed epoch. -/
def expiringPool (now window : Nat)
    (certs : List ExpiringCert) :
    List RehabProposal :=
  (certs.filter (fun c => decide (c.base.denom
      < 2 * c.base.proposal.approvers.length)
    && decide (c.issued ≤ now)
    && decide (now ≤ c.issued + window))).map
    (fun c => c.base.proposal)

/-- Membership in the pool is exactly being the
    proposal of a carried certificate meeting its
    frozen denominator inside its window. -/
theorem mem_expiringPool
    {now window : Nat} {certs : List ExpiringCert}
    {p : RehabProposal} :
    p ∈ expiringPool now window certs
      ↔ ∃ c ∈ certs, c.base.denom
            < 2 * c.base.proposal.approvers.length
          ∧ c.issued ≤ now
          ∧ now ≤ c.issued + window
          ∧ c.base.proposal = p := by
  simp only [expiringPool, List.mem_map,
    List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc, ⟨hdenom, hfrom⟩, hto⟩, rfl⟩
    exact ⟨c, hc, hdenom, hfrom, hto, rfl⟩
  · rintro ⟨c, hc, hdenom, hfrom, hto, rfl⟩
    exact ⟨c, ⟨hc, ⟨hdenom, hfrom⟩, hto⟩, rfl⟩

/-- One expiring round is one subset round over
    the live pool. -/
def expiringRound (roster : List Nat)
    (now window : Nat) (certs : List ExpiringCert)
    (culprits : List Nat) : List Nat :=
  subsetRound roster (expiringPool now window certs)
    culprits

/-- Exactness of an expiring round: `w` survives
    iff named and no carried live certificate
    pardons `w`. -/
theorem mem_expiringRound_iff
    {roster : List Nat} {now window : Nat}
    {certs : List ExpiringCert}
    {culprits : List Nat} {w : Nat} :
    w ∈ expiringRound roster now window certs
        culprits
      ↔ w ∈ culprits
        ∧ ∀ c ∈ certs,
            expiringPardonCertOk roster culprits now
                window c = true
              → w ≠ c.base.proposal.subject := by
  rw [expiringRound, mem_subsetRound_iff]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨hw, fun c hc hok => ?_⟩
    obtain ⟨hfd, hfrom, hto⟩ :=
      expiringPardonCertOk_iff.mp hok
    exact hno c.base.proposal
      (mem_expiringPool.mpr
        ⟨c, hc,
          (fixedDenomPardonCertOk_iff.mp hfd).2,
          hfrom, hto, rfl⟩)
      (expiring_imp_subset hok)
  · rintro ⟨hw, hno⟩
    refine ⟨hw, fun p hp hok => ?_⟩
    rw [mem_expiringPool] at hp
    obtain ⟨c, hc, hdenom, hfrom, hto, rfl⟩ := hp
    exact hno c hc
      (expiringPardonCertOk_iff.mpr
        ⟨fixedDenomPardonCertOk_iff.mpr
          ⟨hok, hdenom⟩, hfrom, hto⟩)

/-- Expiring closure: Phase 113 closure over the
    live pool at a fixed epoch. -/
def expiringClosure (roster : List Nat)
    (now window : Nat) (certs : List ExpiringCert)
    (culprits : List Nat) : List Nat :=
  subsetClosure roster
    (expiringPool now window certs) culprits

/-- Expiring closure fabricates nobody. -/
theorem expiringClosure_subset_initial
    {roster : List Nat} {now window : Nat}
    {certs : List ExpiringCert}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ expiringClosure roster now window
      certs culprits) :
    w ∈ culprits :=
  subsetClosure_subset_initial hw

/-- Expiring closure is genuinely closed at its
    epoch: one more round names exactly the same
    ids. -/
theorem expiringClosure_fixed
    (roster : List Nat) (now window : Nat)
    (certs : List ExpiringCert)
    (culprits : List Nat) {w : Nat} :
    w ∈ expiringRound roster now window certs
        (expiringClosure roster now window certs
          culprits)
      ↔ w ∈ expiringClosure roster now window certs
        culprits :=
  subsetClosure_fixed roster
    (expiringPool now window certs) culprits

/-- At expiring closure no live pardon remains. -/
theorem expiringClosure_no_live_pardon
    {roster : List Nat} {now window : Nat}
    {certs : List ExpiringCert}
    {culprits : List Nat} {c : ExpiringCert}
    (hc : c ∈ certs)
    (hok : expiringPardonCertOk roster
        (expiringClosure roster now window certs
          culprits) now window c = true) :
    c.base.proposal.subject
      ∉ expiringClosure roster now window certs
        culprits := by
  obtain ⟨hfd, hfrom, hto⟩ :=
    expiringPardonCertOk_iff.mp hok
  exact subsetClosure_no_live_pardon
    (mem_expiringPool.mpr
      ⟨c, hc, (fixedDenomPardonCertOk_iff.mp hfd).2,
        hfrom, hto, rfl⟩)
    (expiring_imp_subset hok)

/-- Headline: at a fixed epoch, expiring closure
    is antitone in certificates. More certificates
    never leave anybody named who fewer cleared —
    expiry does not resurrect within an epoch,
    because freshness reads the certificate and
    the epoch, not the culprit list. -/
theorem expiringClosure_antitone_pardons
    {roster : List Nat} {now window : Nat}
    {certsX certsY : List ExpiringCert}
    {culprits : List Nat}
    (hcerts : ∀ c ∈ certsX, c ∈ certsY)
    {w : Nat}
    (hw : w ∈ expiringClosure roster now window
      certsY culprits) :
    w ∈ expiringClosure roster now window certsX
      culprits := by
  apply subsetClosure_antitone_pardons _ hw
  intro p hp
  rw [mem_expiringPool] at hp ⊢
  obtain ⟨c, hc, hdenom, hfrom, hto, rfl⟩ := hp
  exact ⟨c, hcerts c hc, hdenom, hfrom, hto, rfl⟩

/-- A wider window only admits more: anybody named
    under the wider window was named under the
    narrower one. The freshness dial turns one
    way, like Phase 116's denominator dial. -/
theorem expiringClosure_antitone_window
    {roster : List Nat} {now : Nat}
    {window₁ window₂ : Nat}
    (hwindow : window₁ ≤ window₂)
    {certs : List ExpiringCert}
    {culprits : List Nat} {w : Nat}
    (hw : w ∈ expiringClosure roster now window₂
      certs culprits) :
    w ∈ expiringClosure roster now window₁ certs
      culprits := by
  apply subsetClosure_antitone_pardons _ hw
  intro p hp
  rw [mem_expiringPool] at hp ⊢
  obtain ⟨c, hc, hdenom, hfrom, hto, rfl⟩ := hp
  exact ⟨c, hc, hdenom, hfrom,
    Nat.le_trans hto
      (Nat.add_le_add_left hwindow c.issued), rfl⟩

/-- Phase 115's counterexample is still repaired
    inside the window: Phase 116's certificates
    issued at epoch 10, evaluated at epoch 12 with
    window 5, close to `[3]` without the extra
    pardon and `[]` with it. Checked by `decide`. -/
theorem expiring_repairs_phase115_within_window :
    expiringClosure [1, 2, 3, 4, 5] 12 5
        [⟨⟨⟨2, [4, 5]⟩, 2⟩, 10⟩,
          ⟨⟨⟨1, [2, 4]⟩, 3⟩, 10⟩]
        [1, 2, 3]
      = [3]
    ∧ expiringClosure [1, 2, 3, 4, 5] 12 5
        [⟨⟨⟨2, [4, 5]⟩, 2⟩, 10⟩,
          ⟨⟨⟨1, [2, 4]⟩, 3⟩, 10⟩,
          ⟨⟨⟨3, [4, 5]⟩, 2⟩, 10⟩]
        [1, 2, 3]
      = [] := by
  decide

/-- What expiry buys: Phase 116's stale minority
    pardon — one approver of four at `denom = 1` —
    is live inside its window and refused once the
    window closes. The veto is now as fresh as the
    window, not forever stale. Checked by
    `decide`. -/
theorem expiring_stale_small_refused_after_expiry :
    expiringPardonCertOk [1, 2, 3, 4, 5] [1] 12 5
        ⟨⟨⟨1, [2]⟩, 1⟩, 10⟩ = true
    ∧ expiringPardonCertOk [1, 2, 3, 4, 5] [1] 16 5
        ⟨⟨⟨1, [2]⟩, 1⟩, 10⟩ ≠ true := by
  decide

/-- The price: validity is not persistent across
    epochs. The same certificate, same roster, same
    culprits — live at epoch 12, dead at epoch 16.
    Monotonicity here is per-epoch; time itself
    retires pardons. Checked by `decide`. -/
theorem expiring_validity_not_persistent_time :
    ¬ ∀ (roster culprits : List Nat)
        (window : Nat) (c : ExpiringCert)
        (now₁ now₂ : Nat),
      now₁ ≤ now₂
      → expiringPardonCertOk roster culprits now₁
          window c = true
      → expiringPardonCertOk roster culprits now₂
          window c = true := by
  intro h
  have hdead := h [1, 2, 3, 4, 5] [1] 5
    ⟨⟨⟨1, [2]⟩, 1⟩, 10⟩ 12 16 (by decide)
    (by decide)
  exact (by decide :
    expiringPardonCertOk [1, 2, 3, 4, 5] [1] 16 5
      ⟨⟨⟨1, [2]⟩, 1⟩, 10⟩ ≠ true) hdead

/-- The price in full: once every window has
    closed, the cascade stalls completely — the
    certificates that repaired Phase 115 pardon
    nobody at epoch 16, with or without the extra
    pardon, until somebody re-issues against a
    fresh denominator. Checked by `decide`. -/
theorem expiring_all_expired_stalls :
    expiringClosure [1, 2, 3, 4, 5] 16 5
        [⟨⟨⟨2, [4, 5]⟩, 2⟩, 10⟩,
          ⟨⟨⟨1, [2, 4]⟩, 3⟩, 10⟩]
        [1, 2, 3]
      = [1, 2, 3]
    ∧ expiringClosure [1, 2, 3, 4, 5] 16 5
        [⟨⟨⟨2, [4, 5]⟩, 2⟩, 10⟩,
          ⟨⟨⟨1, [2, 4]⟩, 3⟩, 10⟩,
          ⟨⟨⟨3, [4, 5]⟩, 2⟩, 10⟩]
        [1, 2, 3]
      = [1, 2, 3] := by
  decide
