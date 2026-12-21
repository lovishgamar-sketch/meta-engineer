import GossipGate

/-! Phase 79: Quarantine gate — named culprits cannot
cosign again, and honest quorum survives quarantine.

Phases 77–78 name double-signers from verified evidence
and merge those names across peers by gossip, but left
punishment of named culprits as a deployment item. Phase
79 is the smallest enforceable consequence inside the
certificate rule itself: a *quarantined certificate* is a
Phase 74 quorum certificate (`certOk`) in which no signer
is on the culprit list. Quarantine is not a new trust
decision — it only refuses signers that verified evidence
already named.

What is proved:

* The rule unfolds exactly (`quarantinedCertOk_iff`): a
  quarantined certificate is a valid quorum certificate
  with no culprit among its signers, so a named culprit
  can never cosign again (`culprit_cannot_cosign`), even
  on an otherwise valid certificate
  (`quarantined_rejects_culprit_cert`), and with an empty
  culprit list the rule is exactly Phase 74
  (`quarantined_nil_culprits`).
* Safety is inherited, not weakened: a quarantined
  certificate is a Phase 74 certificate
  (`quarantined_certOk`), so two of them still share an
  honest signer under the Phase 75 condition
  (`quarantined_certs_honest_common`).
* Availability survives while enough witnesses remain:
  if `k + culprits.length ≤ roster.length` a quarantined
  certificate exists with no culprit signer
  (`quarantined_cert_exists`, Phase 76 with the culprit
  list as the excluded set). Conversely quarantine cannot
  be faked past the remaining pool: any quarantined
  certificate forces `k ≤ (activeSigners roster
  culprits).length` (`quarantined_k_le_active`), where
  `activeSigners` is the roster minus culprits.
* Quarantine only tightens as evidence accumulates:
  growing the culprit list never re-admits a certificate
  (`quarantined_mono_culprits`), and after gossip a
  certificate is quarantined against the merged culprit
  list exactly when it is quarantined against each peer's
  list separately (`quarantined_merge_iff`) — merging
  can only exclude more signers, never fewer.
* Evidence has immediate effect: once a conflicting pair
  is accepted by the Phase 77 gate, none of its
  double-signers can appear on a quarantined certificate
  against the resulting culprit list
  (`doubleSigners_quarantined_after_evidence`).

Honest scope: this refuses culprit *ids* on certificates
checked by this rule. That a signer id is bound to a real
witness (signature verification), that every client
actually applies the quarantine rule, that culprits are
removed from the roster or punished beyond exclusion, and
collision resistance of a real digest remain
TCB/deployment items. If too many witnesses are named
(`k` above the active pool) no quarantined certificate
exists — that is proved as a bound, and lowering `k` or
replacing witnesses is a deployment decision, not
something this phase claims to solve.
-/

/-- Witnesses still allowed to cosign: the roster minus
    the named culprits (Phase 76 `honestSigners` with the
    culprit list as the excluded set). -/
def activeSigners (roster culprits : List Nat) : List Nat :=
  honestSigners roster culprits

/-- Membership in `activeSigners` is roster membership
    plus absence from the culprit list. -/
theorem mem_activeSigners {roster culprits : List Nat}
    {w : Nat} :
    w ∈ activeSigners roster culprits
      ↔ w ∈ roster ∧ w ∉ culprits :=
  mem_honestSigners

/-- A quarantined certificate: a valid Phase 74 quorum
    certificate in which no signer is a named culprit. -/
def quarantinedCertOk (roster : List Nat) (k : Nat)
    (culprits signers : List Nat) : Bool :=
  certOk roster k signers
    && signers.all (fun w => !(culprits.contains w))

/-- The quarantine rule unfolds exactly: valid quorum
    certificate, and every signer outside the culprit
    list. -/
theorem quarantinedCertOk_iff {roster culprits signers :
    List Nat} {k : Nat} :
    quarantinedCertOk roster k culprits signers = true
      ↔ certOk roster k signers = true
        ∧ ∀ w ∈ signers, w ∉ culprits := by
  simp only [quarantinedCertOk, Bool.and_eq_true,
    List.all_eq_true, List.contains_eq_mem]
  constructor
  · rintro ⟨hcert, hall⟩
    refine ⟨hcert, fun w hw hwc => ?_⟩
    have h := hall w hw
    simp [hwc] at h
  · rintro ⟨hcert, hnone⟩
    refine ⟨hcert, fun w hw => ?_⟩
    simp [hnone w hw]

/-- A quarantined certificate is a Phase 74 certificate:
    quarantine adds a refusal rule, it does not change
    what counts as a quorum. -/
theorem quarantined_certOk {roster culprits signers :
    List Nat} {k : Nat}
    (h : quarantinedCertOk roster k culprits signers
      = true) :
    certOk roster k signers = true :=
  (quarantinedCertOk_iff.mp h).1

/-- No signer on a quarantined certificate is a culprit. -/
theorem quarantined_no_culprit {roster culprits signers :
    List Nat} {k : Nat}
    (h : quarantinedCertOk roster k culprits signers
      = true) :
    ∀ w ∈ signers, w ∉ culprits :=
  (quarantinedCertOk_iff.mp h).2

/-- A named culprit can never cosign again: any signer
    list containing one is refused, whatever else it
    contains. -/
theorem culprit_cannot_cosign {roster culprits signers :
    List Nat} {k w : Nat}
    (hwc : w ∈ culprits) (hws : w ∈ signers) :
    ¬ quarantinedCertOk roster k culprits signers
      = true :=
  fun h => quarantined_no_culprit h w hws hwc

/-- Even an otherwise valid quorum certificate is refused
    once one of its signers is named. -/
theorem quarantined_rejects_culprit_cert
    {roster culprits signers : List Nat} {k w : Nat}
    (hwc : w ∈ culprits) (hws : w ∈ signers) :
    quarantinedCertOk roster k culprits signers
      = false := by
  cases h : quarantinedCertOk roster k culprits signers with
  | false => rfl
  | true => exact absurd h (culprit_cannot_cosign hwc hws)

/-- With nobody named, quarantine is exactly the Phase 74
    rule: the gate refuses nothing before evidence. -/
theorem quarantined_nil_culprits {roster signers :
    List Nat} {k : Nat} :
    quarantinedCertOk roster k [] signers
      = certOk roster k signers := by
  simp [quarantinedCertOk]

/-- Safety inherited: two quarantined certificates still
    share a signer outside any `bad` list satisfying the
    Phase 75 condition, because they are Phase 74
    certificates. -/
theorem quarantined_certs_honest_common
    {roster culprits a b bad : List Nat} {k : Nat}
    (ha : quarantinedCertOk roster k culprits a = true)
    (hb : quarantinedCertOk roster k culprits b = true)
    (hbad : bad.length + roster.length < 2 * k) :
    ∃ w, w ∈ a ∧ w ∈ b ∧ w ∉ bad :=
  certs_honest_common (quarantined_certOk ha)
    (quarantined_certOk hb) hbad

/-- Every signer of a quarantined certificate is active:
    on the roster and not named. -/
theorem quarantined_signers_active
    {roster culprits signers : List Nat} {k : Nat}
    (h : quarantinedCertOk roster k culprits signers
      = true) :
    ∀ w ∈ signers, w ∈ activeSigners roster culprits :=
  fun w hw => mem_activeSigners.mpr
    ⟨certOk_roster (quarantined_certOk h) w hw,
      quarantined_no_culprit h w hw⟩

/-- Quarantine cannot be faked past the remaining pool:
    a quarantined certificate has at most as many signers
    as there are active witnesses, so the threshold must
    fit inside the active pool. -/
theorem quarantined_k_le_active
    {roster culprits signers : List Nat} {k : Nat}
    (h : quarantinedCertOk roster k culprits signers
      = true) :
    k ≤ (activeSigners roster culprits).length :=
  Nat.le_trans (certOk_length (quarantined_certOk h))
    (nodup_subset_length_le
      (certOk_nodup (quarantined_certOk h))
      (quarantined_signers_active h))

/-- Availability: while the threshold plus the number of
    named culprits fits in the roster, a quarantined
    certificate exists — honest witnesses alone can still
    form a quorum that excludes every culprit. -/
theorem quarantined_cert_exists {roster culprits :
    List Nat} {k : Nat}
    (hroster : roster.Nodup)
    (hk : k + culprits.length ≤ roster.length) :
    ∃ signers,
      quarantinedCertOk roster k culprits signers = true := by
  obtain ⟨signers, hcert, hnone⟩ :=
    honest_cert_exists hroster hk
  exact ⟨signers,
    quarantinedCertOk_iff.mpr ⟨hcert, hnone⟩⟩

/-- Quarantine only tightens: a certificate accepted
    against a larger culprit list was already accepted
    against any smaller one, so accumulating evidence
    never re-admits a signer. -/
theorem quarantined_mono_culprits
    {roster culprits culprits' signers : List Nat}
    {k : Nat}
    (hsub : ∀ w ∈ culprits, w ∈ culprits')
    (h : quarantinedCertOk roster k culprits' signers
      = true) :
    quarantinedCertOk roster k culprits signers
      = true :=
  quarantinedCertOk_iff.mpr
    ⟨quarantined_certOk h,
      fun w hw hwc =>
        quarantined_no_culprit h w hw (hsub w hwc)⟩

/-- After gossip, quarantine against the merged culprit
    list is exactly quarantine against each peer's list:
    merging excludes the union of named signers and
    nobody else. -/
theorem quarantined_merge_iff {x y : AccountabilityState}
    {signers : List Nat} :
    quarantinedCertOk x.roster x.threshold
        (mergeAccountability x y).culprits signers = true
      ↔ quarantinedCertOk x.roster x.threshold
          x.culprits signers = true
        ∧ quarantinedCertOk x.roster x.threshold
          y.culprits signers = true := by
  rw [quarantinedCertOk_iff, quarantinedCertOk_iff,
    quarantinedCertOk_iff]
  constructor
  · rintro ⟨hcert, hnone⟩
    refine ⟨⟨hcert, fun w hw hwc => ?_⟩,
      ⟨hcert, fun w hw hwc => ?_⟩⟩
    · exact hnone w hw (merge_culprits_left hwc)
    · exact hnone w hw (merge_culprits_right hwc)
  · rintro ⟨⟨hcert, hnonex⟩, ⟨-, hnoney⟩⟩
    refine ⟨hcert, fun w hw hwc => ?_⟩
    rcases merge_culprits_sound hwc with h | h
    · exact hnonex w hw h
    · exact hnoney w hw h

/-- Evidence has immediate effect: once the Phase 77 gate
    accepts a conflicting pair, none of its double-signers
    can appear on a quarantined certificate checked
    against the resulting culprit list. -/
theorem doubleSigners_quarantined_after_evidence
    {st : AccountabilityState} {a b : SignedCheckpoint}
    {signers : List Nat}
    (hev : evidenceOk st.roster st.threshold a b = true)
    (h : quarantinedCertOk st.roster st.threshold
      (stepAccountability st (.submit a b)).culprits
      signers = true) :
    ∀ w ∈ doubleSigners a b, w ∉ signers := by
  rw [stepAccountability_of_evidence hev] at h
  intro w hw hws
  exact quarantined_no_culprit h w hws
    (List.mem_append_right _ hw)

/-- Concrete instance: roster `[1, 2, 3, 4]`, threshold 2,
    culprits `[1, 2]` (the Phase 77 fork). The active pool
    is exactly `[3, 4]`, they alone form a quarantined
    certificate, a certificate containing culprit 1 is
    refused even though it meets the threshold, and a
    single active signer is still too few. -/
example :
    activeSigners [1, 2, 3, 4] [1, 2] = [3, 4]
    ∧ quarantinedCertOk [1, 2, 3, 4] 2 [1, 2] [3, 4]
        = true
    ∧ quarantinedCertOk [1, 2, 3, 4] 2 [1, 2] [1, 3]
        = false
    ∧ quarantinedCertOk [1, 2, 3, 4] 2 [1, 2] [3]
        = false := by
  decide
