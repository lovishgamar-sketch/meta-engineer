import EquivocationGate

/-! Phase 74: Cosign gate — quorum-cosigned checkpoints.

Phase 73 is one witness's acceptance rule: move forward only
along a proved extension, alarm on a same-size fork. A single
witness can still be fooled about *which* log it is talking
to, and a client that trusts one witness inherits that
witness's split view. Phase 74 is the multi-witness version
(transparency-log cosigning, as in witness cosignatures on a
signed tree head): a new checkpoint is accepted only when
both

* the Phase 73 condition holds — a consistency proof of
  exactly the size difference verifies from the accepted
  checkpoint to the claimed one; and
* a quorum certificate accompanies it: at least `threshold`
  distinct signers, every one of them on the fixed roster
  (`certOk`). A repeated signer makes the certificate
  invalid rather than counting twice
  (`stepCosign_dup_signer_inert`), a signer off the roster
  invalidates it (`stepCosign_off_roster_inert`), and fewer
  than `threshold` signers never move the gate
  (`stepCosign_no_quorum_inert`) — the consistency proof
  alone is not enough, and symmetrically a quorum alone is
  not enough either: with a bad proof the event is inert
  however many witnesses cosigned
  (`stepCosign_quorum_bad_proof_inert`). Acceptance really
  implies a quorum was presented
  (`stepCosign_accepted_quorum`).

Equivocation still alarms and is never adopted, even with a
full quorum attached (`stepCosign_equivocation`): cosigning
cannot override a fork. Rollbacks are inert, re-observing
the accepted checkpoint is a no-op, the roster and threshold
never change (`stepCosign_roster_threshold`), accepted size
never decreases, alarms grow by at most one per event, and
streams compose. Honesty is never refused: a genuine
extension with its genuine proof and a valid certificate is
always accepted (`cosign_accepts_honest`).

Honest scope: a signer is modelled as a roster id attached
to the event; that the id really attested to *this*
checkpoint — signature verification and binding — is a TCB
item, as are gossip delivery and collision resistance of a
real digest replacing the structural `MHash`. No quorum
intersection property is claimed: choosing `threshold` so
that two quorums must overlap (and bounding how many roster
witnesses may be Byzantine) is a deployment decision this
gate does not prove. What is proved is the acceptance rule:
proved extension *and* distinct on-roster quorum, or the
checkpoint does not land.
-/

/-- A quorum certificate is valid when it carries at least
    `k` signers, no signer twice, and every signer is on
    the roster. -/
def certOk (roster : List Nat) (k : Nat)
    (signers : List Nat) : Bool :=
  decide (k ≤ signers.length) && decide signers.Nodup
    && signers.all (fun w => roster.contains w)

/-- Gate state: fixed roster and threshold, the accepted
    checkpoint, and the equivocation alarm counter. -/
structure CosignState where
  roster : List Nat
  threshold : Nat
  head : TreeHead
  alarms : Nat
deriving DecidableEq, Repr

/-- One observed checkpoint, with its claimed consistency
    proof (newer entries, newest-first) and the list of
    witnesses claimed to have cosigned it. -/
inductive CosignEvent where
  | observe (claimed : TreeHead) (extra : List Nat)
      (signers : List Nat)
deriving DecidableEq, Repr

/-- The cosign acceptance rule, one event. -/
def stepCosign (st : CosignState) :
    CosignEvent -> CosignState
  | .observe claimed extra signers =>
      if claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root then
        ⟨st.roster, st.threshold, st.head, st.alarms + 1⟩
      else if st.head.size < claimed.size
          ∧ extra.length = claimed.size - st.head.size
          ∧ verifyConsistency st.head.root claimed.root
              extra = true
          ∧ certOk st.roster st.threshold signers = true then
        ⟨st.roster, st.threshold, claimed, st.alarms⟩
      else
        st

/-- Run a stream of observed checkpoints. -/
def runCosign (st : CosignState)
    (evs : List CosignEvent) : CosignState :=
  evs.foldl stepCosign st

/-- A valid certificate really has at least `k` signers. -/
theorem certOk_length {roster signers : List Nat} {k : Nat}
    (h : certOk roster k signers = true) :
    k ≤ signers.length := by
  simp [certOk] at h
  exact h.1.1

/-- A valid certificate has no repeated signer. -/
theorem certOk_nodup {roster signers : List Nat} {k : Nat}
    (h : certOk roster k signers = true) :
    signers.Nodup := by
  simp [certOk] at h
  exact h.1.2

/-- Every signer on a valid certificate is on the roster. -/
theorem certOk_roster {roster signers : List Nat} {k : Nat}
    (h : certOk roster k signers = true) :
    ∀ w ∈ signers, w ∈ roster := by
  simp [certOk, List.all_eq_true] at h
  intro w hw
  exact h.2 w hw

/-- With a positive threshold the empty certificate is
    never valid: nobody cosigned, nobody moves. -/
theorem certOk_nil_of_pos {roster : List Nat} {k : Nat}
    (hk : 0 < k) : ¬ certOk roster k [] = true := by
  intro h
  simp [certOk] at h
  omega

/-- Equivocation alarms exactly once and is never adopted,
    whatever certificate is attached: a quorum cannot
    override a fork. -/
theorem stepCosign_equivocation {st : CosignState}
    {claimed : TreeHead} {extra signers : List Nat}
    (hsize : claimed.size = st.head.size)
    (hroot : claimed.root ≠ st.head.root) :
    stepCosign st (.observe claimed extra signers)
      = ⟨st.roster, st.threshold, st.head,
          st.alarms + 1⟩ := by
  simp [stepCosign, hsize, hroot]

/-- A proved extension with a valid quorum certificate is
    accepted verbatim, alarms unchanged. -/
theorem stepCosign_extends {st : CosignState}
    {claimed : TreeHead} {extra signers : List Nat}
    (hsize : st.head.size < claimed.size)
    (hlen : extra.length = claimed.size - st.head.size)
    (hverify : verifyConsistency st.head.root claimed.root
      extra = true)
    (hcert : certOk st.roster st.threshold signers
      = true) :
    stepCosign st (.observe claimed extra signers)
      = ⟨st.roster, st.threshold, claimed, st.alarms⟩ := by
  have hnot : ¬ (claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root) := by
    rintro ⟨h, -⟩
    omega
  simp [stepCosign, hnot, hsize, hlen, hverify, hcert]

/-- Re-observing the accepted checkpoint is a no-op,
    whatever proof or certificate is attached. -/
theorem stepCosign_same {st : CosignState}
    {extra signers : List Nat} :
    stepCosign st (.observe st.head extra signers) = st := by
  simp [stepCosign]

/-- A rollback to a smaller checkpoint is inert, whatever
    proof and certificate are attached. -/
theorem stepCosign_rollback_inert {st : CosignState}
    {claimed : TreeHead} {extra signers : List Nat}
    (hsize : claimed.size < st.head.size) :
    stepCosign st (.observe claimed extra signers) = st := by
  have hnot : ¬ (claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root) := by
    rintro ⟨h, -⟩
    omega
  have hnot2 : ¬ (st.head.size < claimed.size
      ∧ extra.length = claimed.size - st.head.size
      ∧ verifyConsistency st.head.root claimed.root
          extra = true
      ∧ certOk st.roster st.threshold signers = true) := by
    rintro ⟨h, -, -, -⟩
    omega
  simp [stepCosign, hnot, hnot2]

/-- Without a valid certificate a larger checkpoint never
    lands (unless it is a same-size fork, which alarms):
    the consistency proof alone is not enough. -/
theorem stepCosign_no_quorum_inert {st : CosignState}
    {claimed : TreeHead} {extra signers : List Nat}
    (hcert : ¬ certOk st.roster st.threshold signers
      = true) :
    stepCosign st (.observe claimed extra signers) = st
      ∨ (claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
          ∧ stepCosign st (.observe claimed extra signers)
            = ⟨st.roster, st.threshold, st.head,
                st.alarms + 1⟩) := by
  by_cases hfork : claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root
  · right
    exact ⟨hfork.1, hfork.2,
      stepCosign_equivocation hfork.1 hfork.2⟩
  · left
    have hnot2 : ¬ (st.head.size < claimed.size
        ∧ extra.length = claimed.size - st.head.size
        ∧ verifyConsistency st.head.root claimed.root
            extra = true
        ∧ certOk st.roster st.threshold signers = true) := by
      rintro ⟨-, -, -, hc⟩
      exact hcert hc
    simp [stepCosign, hfork, hnot2]

/-- Fewer signers than the threshold: no quorum, no move. -/
theorem stepCosign_short_cert_inert {st : CosignState}
    {claimed : TreeHead} {extra signers : List Nat}
    (hshort : signers.length < st.threshold)
    (hsize : st.head.size < claimed.size) :
    stepCosign st (.observe claimed extra signers) = st := by
  have hcert : ¬ certOk st.roster st.threshold signers
      = true := by
    intro h
    have := certOk_length h
    omega
  rcases stepCosign_no_quorum_inert hcert with h | ⟨h1, -, -⟩
  · exact h
  · omega

/-- A repeated signer invalidates the certificate rather
    than counting twice: one witness cannot be a quorum
    by signing twice. -/
theorem stepCosign_dup_signer_inert {st : CosignState}
    {claimed : TreeHead} {extra signers : List Nat}
    (hdup : ¬ signers.Nodup)
    (hsize : st.head.size < claimed.size) :
    stepCosign st (.observe claimed extra signers) = st := by
  have hcert : ¬ certOk st.roster st.threshold signers
      = true := by
    intro h
    exact hdup (certOk_nodup h)
  rcases stepCosign_no_quorum_inert hcert with h | ⟨h1, -, -⟩
  · exact h
  · omega

/-- A signer off the roster invalidates the certificate:
    strangers cannot make a quorum. -/
theorem stepCosign_off_roster_inert {st : CosignState}
    {claimed : TreeHead} {extra signers : List Nat}
    {w : Nat} (hw : w ∈ signers) (hoff : w ∉ st.roster)
    (hsize : st.head.size < claimed.size) :
    stepCosign st (.observe claimed extra signers) = st := by
  have hcert : ¬ certOk st.roster st.threshold signers
      = true := by
    intro h
    exact hoff (certOk_roster h w hw)
  rcases stepCosign_no_quorum_inert hcert with h | ⟨h1, -, -⟩
  · exact h
  · omega

/-- A quorum alone is not enough: with a consistency proof
    that does not verify, the event is inert (or alarms, if
    it is a same-size fork) however valid the certificate. -/
theorem stepCosign_quorum_bad_proof_inert
    {st : CosignState}
    {claimed : TreeHead} {extra signers : List Nat}
    (hverify : verifyConsistency st.head.root claimed.root
      extra = false) :
    stepCosign st (.observe claimed extra signers) = st
      ∨ (claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
          ∧ stepCosign st (.observe claimed extra signers)
            = ⟨st.roster, st.threshold, st.head,
                st.alarms + 1⟩) := by
  by_cases hfork : claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root
  · right
    exact ⟨hfork.1, hfork.2,
      stepCosign_equivocation hfork.1 hfork.2⟩
  · left
    have hnot2 : ¬ (st.head.size < claimed.size
        ∧ extra.length = claimed.size - st.head.size
        ∧ verifyConsistency st.head.root claimed.root
            extra = true
        ∧ certOk st.roster st.threshold signers = true) := by
      rintro ⟨-, -, hv, -⟩
      rw [hverify] at hv
      exact Bool.false_ne_true hv
    simp [stepCosign, hfork, hnot2]

/-- Acceptance really implies a quorum was presented: if a
    strictly larger checkpoint became the accepted head,
    its certificate was valid. -/
theorem stepCosign_accepted_quorum {st : CosignState}
    {claimed : TreeHead} {extra signers : List Nat}
    (hsize : st.head.size < claimed.size)
    (hacc : (stepCosign st
      (.observe claimed extra signers)).head = claimed) :
    certOk st.roster st.threshold signers = true := by
  by_cases hcert :
      certOk st.roster st.threshold signers = true
  · exact hcert
  · exfalso
    rcases stepCosign_no_quorum_inert hcert with
      h | ⟨h1, -, -⟩
    · rw [h] at hacc
      have heq : st.head.size = claimed.size := by
        rw [hacc]
      omega
    · omega

/-- Honesty is never refused: the checkpoint of a genuine
    extension, with the genuine proof and a valid
    certificate, is always accepted. -/
theorem cosign_accepts_honest {roster signers : List Nat}
    {k alarms : Nat} {ys extra : List Nat}
    (hne : extra ≠ [])
    (hcert : certOk roster k signers = true) :
    stepCosign ⟨roster, k, treeHeadOf ys, alarms⟩
        (.observe (treeHeadOf (extra ++ ys)) extra signers)
      = ⟨roster, k, treeHeadOf (extra ++ ys), alarms⟩ := by
  apply stepCosign_extends
  · simp [treeHeadOf]
    have : 0 < extra.length := by
      cases extra with
      | nil => exact absurd rfl hne
      | cons a t => simp
    omega
  · simp [treeHeadOf]
  · simp [treeHeadOf, consistency_complete]
  · exact hcert

/-- A forked checkpoint of a real history alarms and is
    never adopted, even with a valid certificate. -/
theorem cosign_alarms_on_fork {roster signers : List Nat}
    {k alarms : Nat} {xs ys extra : List Nat}
    (hlen : xs.length = ys.length) (hne : xs ≠ ys) :
    stepCosign ⟨roster, k, treeHeadOf xs, alarms⟩
        (.observe (treeHeadOf ys) extra signers)
      = ⟨roster, k, treeHeadOf xs, alarms + 1⟩ := by
  apply stepCosign_equivocation
  · simp [treeHeadOf, hlen]
  · simp only [treeHeadOf]
    exact fun h => fork_root_ne hlen hne h.symm

/-- The roster and threshold never change in one step:
    the quorum rule itself cannot be rewritten by an
    event. -/
theorem stepCosign_roster_threshold (st : CosignState)
    (ev : CosignEvent) :
    (stepCosign st ev).roster = st.roster
      ∧ (stepCosign st ev).threshold = st.threshold := by
  cases ev with
  | observe claimed extra signers =>
      by_cases hfork : claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
      · rw [stepCosign_equivocation hfork.1 hfork.2]
        exact ⟨rfl, rfl⟩
      · by_cases hacc : st.head.size < claimed.size
            ∧ extra.length
              = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
            ∧ certOk st.roster st.threshold signers = true
        · rw [stepCosign_extends hacc.1 hacc.2.1
              hacc.2.2.1 hacc.2.2.2]
          exact ⟨rfl, rfl⟩
        · have : stepCosign st
              (.observe claimed extra signers) = st := by
            simp [stepCosign, hfork, hacc]
          rw [this]
          exact ⟨rfl, rfl⟩

/-- Whatever happens, the accepted size never decreases in
    one step. -/
theorem stepCosign_size_mono (st : CosignState)
    (ev : CosignEvent) :
    st.head.size ≤ (stepCosign st ev).head.size := by
  cases ev with
  | observe claimed extra signers =>
      by_cases hfork : claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
      · rw [stepCosign_equivocation hfork.1 hfork.2]
        exact Nat.le_refl _
      · by_cases hacc : st.head.size < claimed.size
            ∧ extra.length
              = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
            ∧ certOk st.roster st.threshold signers = true
        · rw [stepCosign_extends hacc.1 hacc.2.1
              hacc.2.2.1 hacc.2.2.2]
          exact Nat.le_of_lt hacc.1
        · have : stepCosign st
              (.observe claimed extra signers) = st := by
            simp [stepCosign, hfork, hacc]
          rw [this]
          exact Nat.le_refl _

/-- Alarms never decrease and grow by at most one per
    event. -/
theorem stepCosign_alarms_bounds (st : CosignState)
    (ev : CosignEvent) :
    st.alarms ≤ (stepCosign st ev).alarms
      ∧ (stepCosign st ev).alarms ≤ st.alarms + 1 := by
  cases ev with
  | observe claimed extra signers =>
      by_cases hfork : claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
      · rw [stepCosign_equivocation hfork.1 hfork.2]
        simp
      · by_cases hacc : st.head.size < claimed.size
            ∧ extra.length
              = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
            ∧ certOk st.roster st.threshold signers = true
        · rw [stepCosign_extends hacc.1 hacc.2.1
              hacc.2.2.1 hacc.2.2.2]
          simp
        · have : stepCosign st
              (.observe claimed extra signers) = st := by
            simp [stepCosign, hfork, hacc]
          rw [this]
          simp

/-- Streams compose. -/
theorem runCosign_append (st : CosignState)
    (evs₁ evs₂ : List CosignEvent) :
    runCosign st (evs₁ ++ evs₂)
      = runCosign (runCosign st evs₁) evs₂ := by
  simp [runCosign, List.foldl_append]

/-- Over any stream the accepted size never decreases. -/
theorem runCosign_size_mono (st : CosignState)
    (evs : List CosignEvent) :
    st.head.size ≤ (runCosign st evs).head.size := by
  induction evs generalizing st with
  | nil => simp [runCosign]
  | cons ev rest ih =>
      have h1 := stepCosign_size_mono st ev
      have h2 := ih (st := stepCosign st ev)
      simp only [runCosign, List.foldl_cons] at h2 ⊢
      omega

/-- Over any stream alarms grow by at most one per event. -/
theorem runCosign_alarms_le (st : CosignState)
    (evs : List CosignEvent) :
    (runCosign st evs).alarms
      ≤ st.alarms + evs.length := by
  induction evs generalizing st with
  | nil => simp [runCosign]
  | cons ev rest ih =>
      have h1 := (stepCosign_alarms_bounds st ev).2
      have h2 := ih (st := stepCosign st ev)
      simp only [runCosign, List.foldl_cons,
        List.length_cons] at h2 ⊢
      omega

/-- Over any stream the roster and threshold are exactly
    as they started. -/
theorem runCosign_roster_threshold (st : CosignState)
    (evs : List CosignEvent) :
    (runCosign st evs).roster = st.roster
      ∧ (runCosign st evs).threshold = st.threshold := by
  induction evs generalizing st with
  | nil => simp [runCosign]
  | cons ev rest ih =>
      have h1 := stepCosign_roster_threshold st ev
      have h2 := ih (st := stepCosign st ev)
      simp only [runCosign, List.foldl_cons] at h2 ⊢
      exact ⟨by rw [h2.1, h1.1], by rw [h2.2, h1.2]⟩

/-- Concrete instance: roster `[1, 2, 3]`, threshold 2,
    accepted history `[20, 10]`. The honest extension to
    `[30, 20, 10]` with proof `[30]` and cosigners `[1, 3]`
    is accepted; one cosigner, a doubled cosigner, and an
    off-roster cosigner are all inert; the same-size fork
    `[99, 10]` alarms even with all three cosigning; and a
    quorum with a wrong proof is inert — all checked by
    `decide`. -/
example :
    stepCosign ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 0⟩
        (.observe (treeHeadOf [30, 20, 10]) [30] [1, 3])
      = ⟨[1, 2, 3], 2, treeHeadOf [30, 20, 10], 0⟩ := by
  decide

example :
    stepCosign ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 0⟩
        (.observe (treeHeadOf [30, 20, 10]) [30] [1])
      = ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 0⟩ := by
  decide

example :
    stepCosign ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 0⟩
        (.observe (treeHeadOf [30, 20, 10]) [30] [1, 1])
      = ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 0⟩ := by
  decide

example :
    stepCosign ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 0⟩
        (.observe (treeHeadOf [30, 20, 10]) [30] [1, 9])
      = ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 0⟩ := by
  decide

example :
    stepCosign ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 0⟩
        (.observe (treeHeadOf [99, 10]) [] [1, 2, 3])
      = ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 1⟩ := by
  decide

example :
    stepCosign ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 0⟩
        (.observe (treeHeadOf [40, 30, 20, 10]) [41, 30]
          [1, 2, 3])
      = ⟨[1, 2, 3], 2, treeHeadOf [20, 10], 0⟩ := by
  decide
