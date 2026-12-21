import ByzantineThreshold

/-! Phase 77: Accountability gate — conflicting certificates
name their double-signers.

Phases 73–76 detect equivocation and size the quorum so two
certificates must overlap in an honest signer. Phase 77 turns
that overlap into *evidence*: a pair of signed checkpoints
that conflict (same size, different root) and both carry a
valid Phase 74 quorum certificate is accepted as evidence,
and the gate records exactly the witnesses who signed both
(`doubleSigners`, the Phase 75 `commonSigners` of the two
signer lists). Non-conflicting pairs and pairs with an
invalid certificate are inert — an accusation that does not
check out names nobody.

The quantitative core is stronger than "some honest signer
double-signed": under the Phase 75 safety condition
`bad.length + roster.length < 2 * k`, the number of
double-signers *exceeds* the number of compromised
witnesses (`doubleSigners_length_gt_bad`), so at least
`bad.length + 1` culprits are identifiable from the two
certificates alone and at least one of them is outside
`bad` (`exists_honest_double_signer`). Contrapositively, if
no honest witness ever signs both sides of a conflict, two
valid conflicting certificates cannot both exist
(`no_conflicting_certs_of_no_honest_double`) — accountable
safety for the cosign gate: either conflicting checkpoints
never both get certified, or the certificates themselves
identify more culprits than the Byzantine bound allows.

Recorded culprits are never removed (`runAccountability_
culprits_mono`), alarms grow by at most one per submitted
pair, the roster and threshold never change, and streams
compose (`runAccountability_append`).

Honest scope: a signer is still a roster id attached to a
checkpoint; that the id really attested to that checkpoint
(signature verification and binding), that both certificates
reach one gate (gossip), and any punishment of named
culprits are TCB/deployment items, as is collision
resistance of a real digest replacing the structural
`MHash`. What is proved is the evidence rule and the
culprit count it forces.
-/

/-- A checkpoint together with the witnesses claimed to have
    cosigned it. -/
structure SignedCheckpoint where
  head : TreeHead
  signers : List Nat
deriving DecidableEq, Repr

/-- Two checkpoints conflict when they claim the same log
    size but different roots: at most one of them is the
    real history at that size. -/
def Conflicting (a b : SignedCheckpoint) : Prop :=
  a.head.size = b.head.size ∧ a.head.root ≠ b.head.root

instance (a b : SignedCheckpoint) :
    Decidable (Conflicting a b) := by
  unfold Conflicting
  infer_instance

/-- The witnesses who signed both checkpoints, in the first
    certificate's order. -/
def doubleSigners (a b : SignedCheckpoint) : List Nat :=
  commonSigners a.signers b.signers

/-- Evidence checks out when the checkpoints conflict and
    both signer lists are valid quorum certificates. -/
def evidenceOk (roster : List Nat) (k : Nat)
    (a b : SignedCheckpoint) : Bool :=
  decide (Conflicting a b)
    && certOk roster k a.signers
    && certOk roster k b.signers

/-- Gate state: fixed roster and threshold, the culprits
    named by accepted evidence so far, and the alarm
    counter. -/
structure AccountabilityState where
  roster : List Nat
  threshold : Nat
  culprits : List Nat
  alarms : Nat
deriving DecidableEq, Repr

/-- One submitted pair of signed checkpoints, claimed to be
    conflicting evidence. -/
inductive AccountabilityEvent where
  | submit (a b : SignedCheckpoint)
deriving DecidableEq, Repr

/-- The evidence rule, one event: verified conflicting
    certificates append their double-signers to the culprit
    list and alarm once; anything else is inert. -/
def stepAccountability (st : AccountabilityState) :
    AccountabilityEvent -> AccountabilityState
  | .submit a b =>
      if evidenceOk st.roster st.threshold a b = true then
        ⟨st.roster, st.threshold,
          st.culprits ++ doubleSigners a b, st.alarms + 1⟩
      else
        st

/-- Run a stream of submitted evidence pairs. -/
def runAccountability (st : AccountabilityState)
    (evs : List AccountabilityEvent) : AccountabilityState :=
  evs.foldl stepAccountability st

/-- Membership in `doubleSigners` is signing both sides. -/
theorem mem_doubleSigners {a b : SignedCheckpoint}
    {w : Nat} :
    w ∈ doubleSigners a b
      ↔ w ∈ a.signers ∧ w ∈ b.signers :=
  mem_commonSigners

/-- `evidenceOk` unfolds to conflict plus two valid
    certificates. -/
theorem evidenceOk_iff {roster : List Nat} {k : Nat}
    {a b : SignedCheckpoint} :
    evidenceOk roster k a b = true
      ↔ Conflicting a b
        ∧ certOk roster k a.signers = true
        ∧ certOk roster k b.signers = true := by
  simp [evidenceOk, and_assoc]

/-- Double-signers of a valid certificate are
    duplicate-free: nobody is named twice by one pair. -/
theorem doubleSigners_nodup {roster : List Nat} {k : Nat}
    {a b : SignedCheckpoint}
    (ha : certOk roster k a.signers = true) :
    (doubleSigners a b).Nodup :=
  nodup_commonSigners (certOk_nodup ha)

/-- Every double-signer is on the roster. -/
theorem doubleSigners_roster {roster : List Nat} {k : Nat}
    {a b : SignedCheckpoint}
    (ha : certOk roster k a.signers = true) :
    ∀ w ∈ doubleSigners a b, w ∈ roster :=
  fun w hw =>
    certOk_roster ha w (mem_doubleSigners.mp hw).1

/-- Quantitative accountability: under the Phase 75 safety
    condition, conflicting valid certificates identify
    strictly more double-signers than there are compromised
    witnesses — at least `bad.length + 1` culprits, named by
    the certificates themselves. -/
theorem doubleSigners_length_gt_bad {roster bad : List Nat}
    {k : Nat} {a b : SignedCheckpoint}
    (ha : certOk roster k a.signers = true)
    (hb : certOk roster k b.signers = true)
    (hbad : bad.length + roster.length < 2 * k) :
    bad.length < (doubleSigners a b).length := by
  have hbound := certs_common_length ha hb
  have hla := certOk_length ha
  have hlb := certOk_length hb
  unfold doubleSigners
  omega

/-- In particular some double-signer is outside the
    compromised list: the culprit list cannot be explained
    away as "only the Byzantine witnesses did it". -/
theorem exists_honest_double_signer {roster bad : List Nat}
    {k : Nat} {a b : SignedCheckpoint}
    (ha : certOk roster k a.signers = true)
    (hb : certOk roster k b.signers = true)
    (hbad : bad.length + roster.length < 2 * k) :
    ∃ w, w ∈ doubleSigners a b ∧ w ∉ bad := by
  obtain ⟨w, hwa, hwb, hwbad⟩ :=
    certs_honest_common ha hb hbad
  exact ⟨w, mem_doubleSigners.mpr ⟨hwa, hwb⟩, hwbad⟩

/-- Accountable safety, contrapositive form: if no honest
    witness ever signs both sides, two valid conflicting
    certificates cannot both exist under the safety
    condition. Either the conflict is never certified on
    both sides, or somebody honest double-signed. -/
theorem no_conflicting_certs_of_no_honest_double
    {roster bad : List Nat} {k : Nat}
    {a b : SignedCheckpoint}
    (hbad : bad.length + roster.length < 2 * k)
    (hno : ∀ w, w ∉ bad
      → ¬ (w ∈ a.signers ∧ w ∈ b.signers)) :
    ¬ evidenceOk roster k a b = true := by
  intro hev
  obtain ⟨-, ha, hb⟩ := evidenceOk_iff.mp hev
  obtain ⟨w, hw, hwbad⟩ :=
    exists_honest_double_signer ha hb hbad
  exact hno w hwbad (mem_doubleSigners.mp hw)

/-- Verified evidence lands exactly: culprits grow by the
    double-signers, one alarm, roster/threshold untouched. -/
theorem stepAccountability_of_evidence
    {st : AccountabilityState} {a b : SignedCheckpoint}
    (hev : evidenceOk st.roster st.threshold a b = true) :
    stepAccountability st (.submit a b)
      = ⟨st.roster, st.threshold,
          st.culprits ++ doubleSigners a b,
          st.alarms + 1⟩ := by
  simp [stepAccountability, hev]

/-- Unverified evidence is a total no-op: a non-conflicting
    pair, or one with an invalid certificate, names nobody
    and does not alarm. -/
theorem stepAccountability_of_not_evidence
    {st : AccountabilityState} {a b : SignedCheckpoint}
    (hev : ¬ evidenceOk st.roster st.threshold a b = true) :
    stepAccountability st (.submit a b) = st := by
  simp [stepAccountability, hev]

/-- A pair that does not conflict is inert, whatever
    certificates are attached. -/
theorem stepAccountability_not_conflicting
    {st : AccountabilityState} {a b : SignedCheckpoint}
    (hcon : ¬ Conflicting a b) :
    stepAccountability st (.submit a b) = st :=
  stepAccountability_of_not_evidence (fun hev =>
    hcon (evidenceOk_iff.mp hev).1)

/-- Soundness of naming: every newly recorded culprit
    really signed both checkpoints of the submitted pair,
    and every previously recorded culprit stays recorded. -/
theorem stepAccountability_culprits_sound
    {st : AccountabilityState} {a b : SignedCheckpoint}
    {w : Nat}
    (hw : w ∈ (stepAccountability st (.submit a b)).culprits) :
    w ∈ st.culprits
      ∨ (w ∈ a.signers ∧ w ∈ b.signers) := by
  by_cases hev :
      evidenceOk st.roster st.threshold a b = true
  · rw [stepAccountability_of_evidence hev] at hw
    simp only at hw
    rw [List.mem_append] at hw
    rcases hw with h | h
    · exact Or.inl h
    · exact Or.inr (mem_doubleSigners.mp h)
  · rw [stepAccountability_of_not_evidence hev] at hw
    exact Or.inl hw

/-- One step never changes the roster or threshold, alarms
    grow by at most one, and culprits only grow. -/
theorem stepAccountability_roster_threshold
    {st : AccountabilityState} {ev : AccountabilityEvent} :
    (stepAccountability st ev).roster = st.roster
      ∧ (stepAccountability st ev).threshold
        = st.threshold := by
  cases ev with
  | submit a b =>
      by_cases hev :
          evidenceOk st.roster st.threshold a b = true
      · rw [stepAccountability_of_evidence hev]
        exact ⟨rfl, rfl⟩
      · rw [stepAccountability_of_not_evidence hev]
        exact ⟨rfl, rfl⟩

theorem stepAccountability_alarms_bounds
    {st : AccountabilityState} {ev : AccountabilityEvent} :
    st.alarms ≤ (stepAccountability st ev).alarms
      ∧ (stepAccountability st ev).alarms
        ≤ st.alarms + 1 := by
  cases ev with
  | submit a b =>
      by_cases hev :
          evidenceOk st.roster st.threshold a b = true
      · rw [stepAccountability_of_evidence hev]
        simp
      · rw [stepAccountability_of_not_evidence hev]
        simp

theorem stepAccountability_culprits_mono
    {st : AccountabilityState} {ev : AccountabilityEvent}
    {w : Nat} (hw : w ∈ st.culprits) :
    w ∈ (stepAccountability st ev).culprits := by
  cases ev with
  | submit a b =>
      by_cases hev :
          evidenceOk st.roster st.threshold a b = true
      · rw [stepAccountability_of_evidence hev]
        exact List.mem_append_left _ hw
      · rw [stepAccountability_of_not_evidence hev]
        exact hw

/-- Streams compose: evidence submitted in two chunks is
    the same as evidence submitted at once, so culprit
    records survive checkpoint/resume. -/
theorem runAccountability_append
    {st : AccountabilityState}
    {evs₁ evs₂ : List AccountabilityEvent} :
    runAccountability st (evs₁ ++ evs₂)
      = runAccountability (runAccountability st evs₁)
          evs₂ := by
  simp [runAccountability, List.foldl_append]

/-- Over any stream the roster and threshold never change. -/
theorem runAccountability_roster_threshold
    {st : AccountabilityState}
    {evs : List AccountabilityEvent} :
    (runAccountability st evs).roster = st.roster
      ∧ (runAccountability st evs).threshold
        = st.threshold := by
  induction evs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons ev evs ih =>
      have hstep := stepAccountability_roster_threshold
        (st := st) (ev := ev)
      have hrest := ih (st := stepAccountability st ev)
      have hcons : runAccountability st (ev :: evs)
          = runAccountability (stepAccountability st ev)
              evs := rfl
      rw [hcons]
      exact ⟨hrest.1.trans hstep.1,
        hrest.2.trans hstep.2⟩

/-- Over any stream alarms grow by at most one per
    submitted pair. -/
theorem runAccountability_alarms_le
    {st : AccountabilityState}
    {evs : List AccountabilityEvent} :
    (runAccountability st evs).alarms
      ≤ st.alarms + evs.length := by
  induction evs generalizing st with
  | nil => simp [runAccountability]
  | cons ev evs ih =>
      have hstep := stepAccountability_alarms_bounds
        (st := st) (ev := ev)
      have hrest := ih (st := stepAccountability st ev)
      simp only [runAccountability, List.foldl_cons,
        List.length_cons] at hrest ⊢
      omega

/-- Recorded culprits are never removed by later evidence,
    verified or not. -/
theorem runAccountability_culprits_mono
    {st : AccountabilityState}
    {evs : List AccountabilityEvent} {w : Nat}
    (hw : w ∈ st.culprits) :
    w ∈ (runAccountability st evs).culprits := by
  induction evs generalizing st with
  | nil => exact hw
  | cons ev evs ih =>
      have hstep := stepAccountability_culprits_mono
        (st := st) (ev := ev) hw
      have hrest := ih (st := stepAccountability st ev)
        hstep
      simpa [runAccountability, List.foldl_cons]
        using hrest

/-- End-to-end: verified conflicting evidence submitted to
    a gate whose threshold satisfies the safety condition
    names more culprits than the compromised bound, at
    least one of them honest. -/
theorem accountability_names_culprits
    {st : AccountabilityState} {bad : List Nat}
    {a b : SignedCheckpoint}
    (hev : evidenceOk st.roster st.threshold a b = true)
    (hbad : bad.length + st.roster.length
      < 2 * st.threshold) :
    bad.length
        < (((stepAccountability st (.submit a b)).culprits).length
            - st.culprits.length)
      ∧ ∃ w, w ∈ (stepAccountability st (.submit a b)).culprits
            ∧ w ∉ bad := by
  obtain ⟨-, ha, hb⟩ := evidenceOk_iff.mp hev
  rw [stepAccountability_of_evidence hev]
  simp only
  constructor
  · rw [List.length_append]
    have h := doubleSigners_length_gt_bad ha hb hbad
    omega
  · obtain ⟨w, hw, hwbad⟩ :=
      exists_honest_double_signer ha hb hbad
    exact ⟨w, List.mem_append_right _ hw, hwbad⟩

/-- Concrete instance: roster `[1, 2, 3, 4]`, threshold 3,
    one compromised witness. The fork histories `[20, 10]`
    and `[99, 10]` (same size, different root) are certified
    by `[1, 2, 3]` and `[1, 2, 4]`; the evidence verifies
    and names exactly the double-signers `[1, 2]` — two
    culprits, more than the one compromised witness. -/
example :
    evidenceOk [1, 2, 3, 4] 3
        ⟨treeHeadOf [20, 10], [1, 2, 3]⟩
        ⟨treeHeadOf [99, 10], [1, 2, 4]⟩ = true
      ∧ doubleSigners ⟨treeHeadOf [20, 10], [1, 2, 3]⟩
          ⟨treeHeadOf [99, 10], [1, 2, 4]⟩ = [1, 2] := by
  decide

/-- A non-conflicting pair names nobody: the same checkpoint
    certified twice, however valid both certificates, is
    inert evidence. -/
example :
    stepAccountability ⟨[1, 2, 3, 4], 3, [], 0⟩
        (.submit ⟨treeHeadOf [20, 10], [1, 2, 3]⟩
          ⟨treeHeadOf [20, 10], [1, 2, 4]⟩)
      = ⟨[1, 2, 3, 4], 3, [], 0⟩ := by
  decide
