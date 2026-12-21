import RosterEpochGate

/-! Phase 86: Roster-fork gate — resolving the same-epoch
roster fork Phase 85 explicitly left open.

Phase 85 lets a lagging peer adopt the *next* roster by
re-judging the recovery proposal, but two peers that both
recover, to *different* rosters, at the same next epoch do
not converge: neither target epoch is next for the other.
"Just take the peer's roster" would fix convergence by
trusting a claim; "first seen wins" never converges,
because each peer saw its own recovery first.

Phase 86 resolves the fork by re-judgement plus a
canonical order. The state remembers the pre-rotation
roster and the adopted proposal. A fork gossip step
presents the peer state (which carries its own adopted
proposal); the fork is genuine only when both peers sit
at the same epoch, rotated from the same previous roster,
each adopted proposal really installs that peer's current
roster/threshold, and *both* proposals still pass the
Phase 82 rule judged against the previous roster with the
*merged* culprit list — so a culprit named by either peer
can neither have approved nor sit on the winning roster,
and a minority threshold can never win. The winner is
then not negotiated: it is the smaller proposal under a
fixed lexicographic order on `(newRoster, newThreshold)`,
the same computation on both peers. The loser switches
roster/threshold/adopted at the *same* epoch and raises
the alarm counter, so the fork stays visible; the winner
keeps its roster and also raises the alarm. A proposal
that fails re-judgement, an epoch mismatch, or a
different previous roster is not a fork at all: the step
is exactly the Phase 81 merge and the roster is untouched.

Headline theorem: `mergeFork_converges` — when both peers
judge the fork genuine, merging in either direction ends
at the same roster, threshold, epoch and adopted
proposal, whichever side the gossip started from. Local
recovery and next-epoch adoption (Phase 85) record the
previous roster and adopted proposal, so a later fork can
always be re-judged; witness/fork steps never move the
epoch, recovery/adoption move it by at most one.

Honest scope: approver/roster ids are modelled ids, as in
Phases 82/85 — signature binding of approvals to this
exact proposal, Sybil resistance of new roster ids,
gossip delivery and collision resistance of a real digest
remain TCB/deployment items. Convergence is proved for a
pair of peers that both judge the fork genuine (both
proposals valid against each side's merged culprit list);
a peer that never receives the fork gossip keeps its
roster, and three-way forks converge pairwise, not by a
single proved round. Certificate existence is not
liveness.
-/

/-- Lexicographic order on rosters, as a boolean: the
    canonical tie-break both peers compute identically. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then true
      else if b < a then false
      else lexLt as bs

/-- No roster is lexicographically below itself. -/
theorem lexLt_irrefl (l : List Nat) : lexLt l l = false := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp [lexLt, ih]

/-- The order is antisymmetric: two rosters cannot each
    be below the other. -/
theorem lexLt_not_both {l₁ l₂ : List Nat}
    (h : lexLt l₁ l₂ = true) : lexLt l₂ l₁ = false := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => simp [lexLt] at h
      | cons b bs => rfl
  | cons a as ih =>
      cases l₂ with
      | nil => simp [lexLt] at h
      | cons b bs =>
          by_cases hab : a < b
          · simp [lexLt, hab, Nat.not_lt.mpr (Nat.le_of_lt hab)]
          · by_cases hba : b < a
            · simp [lexLt, hab, hba] at h
            · have heq : a = b := by omega
              subst heq
              simp only [lexLt, hab, hba, ite_false] at h ⊢
              exact ih h

/-- Trichotomy: any two rosters are ordered one way, the
    other way, or equal. -/
theorem lexLt_trichotomy (l₁ l₂ : List Nat) :
    lexLt l₁ l₂ = true ∨ l₁ = l₂ ∨ lexLt l₂ l₁ = true := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => exact Or.inr (Or.inl rfl)
      | cons b bs => exact Or.inl rfl
  | cons a as ih =>
      cases l₂ with
      | nil => exact Or.inr (Or.inr rfl)
      | cons b bs =>
          by_cases hab : a < b
          · exact Or.inl (by simp [lexLt, hab])
          · by_cases hba : b < a
            · exact Or.inr (Or.inr (by
                simp [lexLt, hba]))
            · have heq : a = b := by omega
              subst heq
              rcases ih bs with h | h | h
              · exact Or.inl (by
                  simp [lexLt, hab, h])
              · exact Or.inr (Or.inl (by rw [h]))
              · exact Or.inr (Or.inr (by
                  simp [lexLt, hab, h]))

/-- Canonical proposal order: smaller roster wins, then
    smaller threshold. Fixed and public — no negotiation,
    no first-seen advantage. -/
def keyLt (p q : RecoveryProposal) : Bool :=
  lexLt p.newRoster q.newRoster
    || (decide (p.newRoster = q.newRoster)
        && decide (p.newThreshold < q.newThreshold))

/-- No proposal is canonically below itself. -/
theorem keyLt_irrefl (p : RecoveryProposal) :
    keyLt p p = false := by
  simp [keyLt, lexLt_irrefl]

/-- Two proposals cannot each be canonically below the
    other: the winner, if any, is unique. -/
theorem keyLt_not_both {p q : RecoveryProposal}
    (h : keyLt p q = true) : keyLt q p = false := by
  cases h2 : keyLt q p with
  | false => rfl
  | true =>
      exfalso
      simp only [keyLt, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h h2
      rcases h with h | ⟨hr, ht⟩ <;>
        rcases h2 with h2 | ⟨hr2, ht2⟩
      · rw [lexLt_not_both h] at h2
        exact Bool.noConfusion h2
      · rw [hr2] at h
        rw [lexLt_irrefl] at h
        exact Bool.noConfusion h
      · rw [hr] at h2
        rw [lexLt_irrefl] at h2
        exact Bool.noConfusion h2
      · omega

/-- Any two proposals are ordered one way, the other way,
    or install the same roster and threshold. -/
theorem keyLt_trichotomy (p q : RecoveryProposal) :
    keyLt p q = true
      ∨ (p.newRoster = q.newRoster
          ∧ p.newThreshold = q.newThreshold)
      ∨ keyLt q p = true := by
  rcases lexLt_trichotomy p.newRoster q.newRoster with
    h | h | h
  · exact Or.inl (by simp [keyLt, h])
  · rcases Nat.lt_trichotomy p.newThreshold
        q.newThreshold with ht | ht | ht
    · exact Or.inl (by simp [keyLt, h, ht])
    · exact Or.inr (Or.inl ⟨h, ht⟩)
    · exact Or.inr (Or.inr (by simp [keyLt, h.symm, ht]))
  · exact Or.inr (Or.inr (by simp [keyLt, h]))

/-- A roster-epoch state plus what fork re-judgement
    needs: the roster rotated away from, and the proposal
    that was adopted to get here (`none` before any
    recovery). -/
structure RosterForkState where
  base : UnifiedWitnessState
  epoch : Nat
  prevRoster : List Nat
  adopted : Option RecoveryProposal
deriving DecidableEq, Repr

/-- The base both fork proposals are re-judged against:
    the shared previous roster, with culprits merged from
    both peers first (Phase 81 ordering). Only roster and
    culprits matter to `recoveryOk`. -/
def forkBase (x y : RosterForkState) :
    UnifiedWitnessState :=
  ⟨x.prevRoster, 0, x.base.head,
    unionCulprits x.base.culprits y.base.culprits,
    max x.base.alarms y.base.alarms⟩

/-- When is a same-epoch roster difference a genuine,
    resolvable fork? Same epoch, same previous roster,
    each proposal really installs its peer's current
    roster/threshold, both proposals pass the Phase 82
    rule against the merged-culprit previous base, and
    they really install different rosters/thresholds. -/
def forkConditions (x y : RosterForkState)
    (p q : RecoveryProposal) : Bool :=
  decide (y.epoch = x.epoch)
    && decide (x.prevRoster = y.prevRoster)
    && decide (p.newRoster = x.base.roster)
    && decide (p.newThreshold = x.base.threshold)
    && decide (q.newRoster = y.base.roster)
    && decide (q.newThreshold = y.base.threshold)
    && recoveryOk (forkBase x y) p
    && recoveryOk (forkBase x y) q
    && decide (¬ (p.newRoster = q.newRoster
        ∧ p.newThreshold = q.newThreshold))

/-- The fork conditions unfold exactly. -/
theorem forkConditions_iff {x y : RosterForkState}
    {p q : RecoveryProposal} :
    forkConditions x y p q = true
      ↔ y.epoch = x.epoch
        ∧ x.prevRoster = y.prevRoster
        ∧ p.newRoster = x.base.roster
        ∧ p.newThreshold = x.base.threshold
        ∧ q.newRoster = y.base.roster
        ∧ q.newThreshold = y.base.threshold
        ∧ recoveryOk (forkBase x y) p = true
        ∧ recoveryOk (forkBase x y) q = true
        ∧ ¬ (p.newRoster = q.newRoster
            ∧ p.newThreshold = q.newThreshold) := by
  simp only [forkConditions, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩, j⟩ := h
    exact ⟨a, b, c, d, e, f, g, i, j⟩
  · rintro ⟨a, b, c, d, e, f, g, i, j⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩, j⟩

/-- Merge a peer that may carry a competing same-epoch
    roster. A genuine fork resolves to the canonical
    winner at the same epoch, alarm raised either way;
    anything else is exactly the Phase 81 merge with
    epoch, previous roster and adopted proposal kept. The
    peer head is offered as an ordinary observation under
    the surviving roster in every branch. -/
def mergeFork (x y : RosterForkState)
    (extra signers : List Nat) : RosterForkState :=
  match x.adopted, y.adopted with
  | some p, some q =>
      if forkConditions x y p q = true then
        if keyLt q p = true then
          ⟨stepUnified
              ⟨q.newRoster, q.newThreshold, x.base.head,
                unionCulprits x.base.culprits
                  y.base.culprits,
                max x.base.alarms y.base.alarms + 1⟩
              (.observe y.base.head extra signers),
            x.epoch, x.prevRoster, some q⟩
        else
          ⟨stepUnified
              ⟨x.base.roster, x.base.threshold, x.base.head,
                unionCulprits x.base.culprits
                  y.base.culprits,
                max x.base.alarms y.base.alarms + 1⟩
              (.observe y.base.head extra signers),
            x.epoch, x.prevRoster, some p⟩
      else
        ⟨mergeUnified x.base y.base extra signers,
          x.epoch, x.prevRoster, x.adopted⟩
  | _, _ =>
      ⟨mergeUnified x.base y.base extra signers,
        x.epoch, x.prevRoster, x.adopted⟩

/-- Losing a genuine fork installs the winner's roster,
    threshold and proposal at the same epoch. -/
theorem mergeFork_switch {x y : RosterForkState}
    {p q : RecoveryProposal} {extra signers : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hcond : forkConditions x y p q = true)
    (hkey : keyLt q p = true) :
    mergeFork x y extra signers
      = ⟨stepUnified
            ⟨q.newRoster, q.newThreshold, x.base.head,
              unionCulprits x.base.culprits
                y.base.culprits,
              max x.base.alarms y.base.alarms + 1⟩
            (.observe y.base.head extra signers),
          x.epoch, x.prevRoster, some q⟩ := by
  simp [mergeFork, hx, hy, hcond, hkey]

/-- Winning a genuine fork keeps the local roster,
    threshold and proposal at the same epoch. -/
theorem mergeFork_keep {x y : RosterForkState}
    {p q : RecoveryProposal} {extra signers : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hcond : forkConditions x y p q = true)
    (hkey : keyLt q p = false) :
    mergeFork x y extra signers
      = ⟨stepUnified
            ⟨x.base.roster, x.base.threshold, x.base.head,
              unionCulprits x.base.culprits
                y.base.culprits,
              max x.base.alarms y.base.alarms + 1⟩
            (.observe y.base.head extra signers),
          x.epoch, x.prevRoster, some p⟩ := by
  simp [mergeFork, hx, hy, hcond, hkey]

/-- Not a genuine fork: exactly the Phase 81 merge, with
    epoch, previous roster and adopted proposal kept. -/
theorem mergeFork_of_not_fork {x y : RosterForkState}
    {p q : RecoveryProposal} {extra signers : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hcond : ¬ forkConditions x y p q = true) :
    mergeFork x y extra signers
      = ⟨mergeUnified x.base y.base extra signers,
          x.epoch, x.prevRoster, x.adopted⟩ := by
  simp [mergeFork, hx, hy, hcond]

/-- Without an adopted proposal on either side there is
    no fork to resolve: exactly the Phase 81 merge. -/
theorem mergeFork_of_no_adopted {x y : RosterForkState}
    {extra signers : List Nat}
    (h : x.adopted = none ∨ y.adopted = none) :
    mergeFork x y extra signers
      = ⟨mergeUnified x.base y.base extra signers,
          x.epoch, x.prevRoster, x.adopted⟩ := by
  rcases h with h | h <;> simp [mergeFork, h]

/-- A non-fork merge never touches roster, threshold or
    epoch. -/
theorem mergeFork_roster_of_not_fork
    {x y : RosterForkState} {p q : RecoveryProposal}
    {extra signers : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hcond : ¬ forkConditions x y p q = true) :
    (mergeFork x y extra signers).base.roster
        = x.base.roster
      ∧ (mergeFork x y extra signers).base.threshold
          = x.base.threshold
      ∧ (mergeFork x y extra signers).epoch = x.epoch := by
  rw [mergeFork_of_not_fork hx hy hcond]
  obtain ⟨hr, ht⟩ :=
    mergeUnified_roster_threshold x.base y.base
      extra signers
  exact ⟨hr, ht, rfl⟩

/-- An epoch mismatch is not a fork: the roster stays.
    (Next-epoch adoption is Phase 85, not this step.) -/
theorem mergeFork_epoch_mismatch_inert
    {x y : RosterForkState} {p q : RecoveryProposal}
    {extra signers : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (h : y.epoch ≠ x.epoch) :
    (mergeFork x y extra signers).base.roster
        = x.base.roster
      ∧ (mergeFork x y extra signers).epoch = x.epoch :=
  let r := mergeFork_roster_of_not_fork hx hy (fun hc =>
    h (forkConditions_iff.mp hc).1)
  ⟨r.1, r.2.2⟩

/-- A culprit named by either peer cannot have approved
    the peer proposal, so that fork never switches the
    roster. -/
theorem mergeFork_culprit_approver_inert
    {x y : RosterForkState} {p q : RecoveryProposal}
    {extra signers : List Nat} {w : Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hw : w ∈ x.base.culprits ∨ w ∈ y.base.culprits)
    (hwa : w ∈ q.approvers) :
    (mergeFork x y extra signers).base.roster
        = x.base.roster
      ∧ (mergeFork x y extra signers).epoch = x.epoch := by
  have r := mergeFork_roster_of_not_fork (extra := extra)
    (signers := signers) hx hy (fun hc => by
    have hrec := (forkConditions_iff.mp hc).2.2.2.2.2.2.2.1
    have hactive := (recoveryOk_iff.mp hrec).2.1 w hwa
    exact (mem_activeSigners.mp hactive).2
      (mem_unionCulprits.mpr hw))
  exact ⟨r.1, r.2.2⟩

/-- A culprit named by either peer cannot be rotated
    back in by winning a fork. -/
theorem mergeFork_culprit_roster_inert
    {x y : RosterForkState} {p q : RecoveryProposal}
    {extra signers : List Nat} {w : Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hw : w ∈ x.base.culprits ∨ w ∈ y.base.culprits)
    (hwr : w ∈ q.newRoster) :
    (mergeFork x y extra signers).base.roster
        = x.base.roster
      ∧ (mergeFork x y extra signers).epoch = x.epoch := by
  have r := mergeFork_roster_of_not_fork (extra := extra)
    (signers := signers) hx hy (fun hc => by
    have hrec := (forkConditions_iff.mp hc).2.2.2.2.2.2.2.1
    have hfree :=
      (recoveryOk_iff.mp hrec).2.2.2.2.2.1 w hwr
    exact hfree (mem_unionCulprits.mpr hw))
  exact ⟨r.1, r.2.2⟩

/-- A minority-threshold peer proposal can never win a
    fork: the quorum rule cannot be weakened by losing
    a roster race on purpose. -/
theorem mergeFork_minority_inert
    {x y : RosterForkState} {p q : RecoveryProposal}
    {extra signers : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hmin : ¬ q.newRoster.length < 2 * q.newThreshold) :
    (mergeFork x y extra signers).base.roster
        = x.base.roster
      ∧ (mergeFork x y extra signers).epoch = x.epoch := by
  have r := mergeFork_roster_of_not_fork (extra := extra)
    (signers := signers) hx hy (fun hc => by
    have hrec := (forkConditions_iff.mp hc).2.2.2.2.2.2.2.1
    exact hmin (recoveryOk_iff.mp hrec).2.2.2.2.2.2.1)
  exact ⟨r.1, r.2.2⟩

/-- Switching installs exactly the winner's roster and
    threshold, at the same epoch, with the winner as the
    adopted proposal. -/
theorem mergeFork_switch_installs
    {x y : RosterForkState} {p q : RecoveryProposal}
    {extra signers : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hcond : forkConditions x y p q = true)
    (hkey : keyLt q p = true) :
    (mergeFork x y extra signers).base.roster
        = q.newRoster
      ∧ (mergeFork x y extra signers).base.threshold
          = q.newThreshold
      ∧ (mergeFork x y extra signers).epoch = x.epoch
      ∧ (mergeFork x y extra signers).adopted = some q := by
  rw [mergeFork_switch hx hy hcond hkey]
  obtain ⟨hr, ht⟩ := stepUnified_roster_threshold
    ⟨q.newRoster, q.newThreshold, x.base.head,
      unionCulprits x.base.culprits y.base.culprits,
      max x.base.alarms y.base.alarms + 1⟩
    (.observe y.base.head extra signers)
  exact ⟨hr, ht, rfl, rfl⟩

/-- Keeping installs nothing new: roster, threshold,
    epoch and adopted proposal are the local ones. -/
theorem mergeFork_keep_installs
    {x y : RosterForkState} {p q : RecoveryProposal}
    {extra signers : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hcond : forkConditions x y p q = true)
    (hkey : keyLt q p = false) :
    (mergeFork x y extra signers).base.roster
        = x.base.roster
      ∧ (mergeFork x y extra signers).base.threshold
          = x.base.threshold
      ∧ (mergeFork x y extra signers).epoch = x.epoch
      ∧ (mergeFork x y extra signers).adopted = some p := by
  rw [mergeFork_keep hx hy hcond hkey]
  obtain ⟨hr, ht⟩ := stepUnified_roster_threshold
    ⟨x.base.roster, x.base.threshold, x.base.head,
      unionCulprits x.base.culprits y.base.culprits,
      max x.base.alarms y.base.alarms + 1⟩
    (.observe y.base.head extra signers)
  exact ⟨hr, ht, rfl, rfl⟩

/-- Convergence: when both peers judge the fork genuine,
    merging in either direction ends at the same roster,
    threshold, epoch and adopted proposal. The canonical
    order, not arrival order, decides. -/
theorem mergeFork_converges {x y : RosterForkState}
    {p q : RecoveryProposal}
    {extra signers extra' signers' : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hxy : forkConditions x y p q = true)
    (hyx : forkConditions y x q p = true) :
    (mergeFork x y extra signers).base.roster
        = (mergeFork y x extra' signers').base.roster
      ∧ (mergeFork x y extra signers).base.threshold
          = (mergeFork y x extra' signers').base.threshold
      ∧ (mergeFork x y extra signers).epoch
          = (mergeFork y x extra' signers').epoch
      ∧ (mergeFork x y extra signers).adopted
          = (mergeFork y x extra' signers').adopted := by
  obtain ⟨hepoch, -, hproster, hpthr, hqroster, hqthr,
    -, -, hdiff⟩ := forkConditions_iff.mp hxy
  by_cases hkey : keyLt q p = true
  · have hkey' : keyLt p q = false := keyLt_not_both hkey
    obtain ⟨hr1, ht1, he1, ha1⟩ :=
      mergeFork_switch_installs hx hy hxy hkey
    obtain ⟨hr2, ht2, he2, ha2⟩ :=
      mergeFork_keep_installs hy hx hyx hkey'
    rw [hr1, hr2, ht1, ht2, he1, he2, ha1, ha2, hqroster,
      hqthr, hepoch]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hkeyf : keyLt q p = false := by
      cases h : keyLt q p with
      | false => rfl
      | true => exact absurd h hkey
    have hkeyp : keyLt p q = true := by
      rcases keyLt_trichotomy p q with h | h | h
      · exact h
      · exact absurd h hdiff
      · rw [h] at hkeyf
        exact Bool.noConfusion hkeyf
    obtain ⟨hr1, ht1, he1, ha1⟩ :=
      mergeFork_keep_installs hx hy hxy hkeyf
    obtain ⟨hr2, ht2, he2, ha2⟩ :=
      mergeFork_switch_installs hy hx hyx hkeyp
    rw [hr1, hr2, ht1, ht2, he1, he2, ha1, ha2, hproster,
      hpthr, hepoch]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Culprits merge exactly as in Phase 81 in every
    branch: nobody lost, nobody fabricated. -/
theorem mergeFork_culprits (x y : RosterForkState)
    (extra signers : List Nat) :
    (mergeFork x y extra signers).base.culprits
      = unionCulprits x.base.culprits y.base.culprits := by
  cases hx : x.adopted with
  | none =>
      rw [mergeFork_of_no_adopted (Or.inl hx),
        mergeUnified_culprits]
  | some p =>
      cases hy : y.adopted with
      | none =>
          rw [mergeFork_of_no_adopted (Or.inr hy),
            mergeUnified_culprits]
      | some q =>
          by_cases hcond : forkConditions x y p q = true
          · by_cases hkey : keyLt q p = true
            · rw [mergeFork_switch hx hy hcond hkey,
                stepUnified_observe_culprits]
            · have hkeyf : keyLt q p = false := by
                cases h : keyLt q p with
                | false => rfl
                | true => exact absurd h hkey
              rw [mergeFork_keep hx hy hcond hkeyf,
                stepUnified_observe_culprits]
          · rw [mergeFork_of_not_fork hx hy hcond,
              mergeUnified_culprits]

/-- The merged head never rolls back below the local
    head, fork resolution included. -/
theorem mergeFork_size_ge (x y : RosterForkState)
    (extra signers : List Nat) :
    x.base.head.size
      ≤ (mergeFork x y extra signers).base.head.size := by
  cases hx : x.adopted with
  | none =>
      rw [mergeFork_of_no_adopted (Or.inl hx)]
      exact mergeUnified_size_ge x.base y.base
        extra signers
  | some p =>
      cases hy : y.adopted with
      | none =>
          rw [mergeFork_of_no_adopted (Or.inr hy)]
          exact mergeUnified_size_ge x.base y.base
            extra signers
      | some q =>
          by_cases hcond : forkConditions x y p q = true
          · by_cases hkey : keyLt q p = true
            · rw [mergeFork_switch hx hy hcond hkey]
              exact stepUnified_size_mono
                ⟨q.newRoster, q.newThreshold, x.base.head,
                  unionCulprits x.base.culprits
                    y.base.culprits,
                  max x.base.alarms y.base.alarms + 1⟩
                (.observe y.base.head extra signers)
            · have hkeyf : keyLt q p = false := by
                cases h : keyLt q p with
                | false => rfl
                | true => exact absurd h hkey
              rw [mergeFork_keep hx hy hcond hkeyf]
              exact stepUnified_size_mono
                ⟨x.base.roster, x.base.threshold, x.base.head,
                  unionCulprits x.base.culprits
                    y.base.culprits,
                  max x.base.alarms y.base.alarms + 1⟩
                (.observe y.base.head extra signers)
          · rw [mergeFork_of_not_fork hx hy hcond]
            exact mergeUnified_size_ge x.base y.base
              extra signers

/-- A feasible strict-majority threshold stays feasible
    strict-majority across fork resolution: the winner
    passed the Phase 82 rule, the keeper already had it. -/
theorem mergeFork_majority_preserved
    {x y : RosterForkState} {extra signers : List Nat}
    (hmaj : x.base.roster.length < 2 * x.base.threshold)
    (hle : x.base.threshold ≤ x.base.roster.length) :
    (mergeFork x y extra signers).base.roster.length
        < 2 * (mergeFork x y extra signers).base.threshold
      ∧ (mergeFork x y extra signers).base.threshold
          ≤ (mergeFork x y extra signers).base.roster.length := by
  cases hx : x.adopted with
  | none =>
      rw [mergeFork_of_no_adopted (Or.inl hx)]
      obtain ⟨hr, ht⟩ := mergeUnified_roster_threshold
        x.base y.base extra signers
      rw [hr, ht]
      exact ⟨hmaj, hle⟩
  | some p =>
      cases hy : y.adopted with
      | none =>
          rw [mergeFork_of_no_adopted (Or.inr hy)]
          obtain ⟨hr, ht⟩ := mergeUnified_roster_threshold
            x.base y.base extra signers
          rw [hr, ht]
          exact ⟨hmaj, hle⟩
      | some q =>
          by_cases hcond : forkConditions x y p q = true
          · by_cases hkey : keyLt q p = true
            · obtain ⟨hr, ht, -, -⟩ :=
                mergeFork_switch_installs hx hy hcond hkey
              rw [hr, ht]
              have hrec :=
                (forkConditions_iff.mp hcond).2.2.2.2.2.2.2.1
              exact ⟨(recoveryOk_iff.mp hrec).2.2.2.2.2.2.1,
                (recoveryOk_iff.mp hrec).2.2.2.2.2.2.2⟩
            · have hkeyf : keyLt q p = false := by
                cases h : keyLt q p with
                | false => rfl
                | true => exact absurd h hkey
              obtain ⟨hr, ht, -, -⟩ :=
                mergeFork_keep_installs hx hy hcond hkeyf
              rw [hr, ht]
              exact ⟨hmaj, hle⟩
          · obtain ⟨hr, ht, -⟩ :=
              mergeFork_roster_of_not_fork hx hy hcond
            rw [hr, ht]
            exact ⟨hmaj, hle⟩

/-- One input to the roster-fork gate: a Phase 80 witness
    event, a local recovery, next-epoch adoption gossip
    (Phase 85), or same-epoch fork gossip. -/
inductive RosterForkEvent where
  | witness (ev : UnifiedWitnessEvent)
  | recover (p : RecoveryProposal)
  | adopt (peer : RosterForkState) (p : RecoveryProposal)
      (extra signers : List Nat)
  | fork (peer : RosterForkState) (extra signers : List Nat)
deriving DecidableEq, Repr

/-- The roster-fork rule, one event. Recovery and
    adoption record the previous roster and adopted
    proposal, so any later fork can be re-judged. -/
def stepRosterFork (st : RosterForkState) :
    RosterForkEvent → RosterForkState
  | .witness ev =>
      ⟨stepUnified st.base ev, st.epoch, st.prevRoster,
        st.adopted⟩
  | .recover p =>
      if recoveryOk st.base p = true then
        ⟨stepRecovery st.base p, st.epoch + 1,
          st.base.roster, some p⟩
      else
        st
  | .adopt peer p extra signers =>
      if rosterAdoptOk ⟨st.base, st.epoch⟩
            ⟨peer.base, peer.epoch⟩ (st.epoch + 1) p
          = true then
        ⟨(mergeRosterEpoch ⟨st.base, st.epoch⟩
            ⟨peer.base, peer.epoch⟩ (st.epoch + 1) p
            extra signers).base,
          st.epoch + 1, st.base.roster, some p⟩
      else
        ⟨mergeUnified st.base peer.base extra signers,
          st.epoch, st.prevRoster, st.adopted⟩
  | .fork peer extra signers =>
      mergeFork st peer extra signers

/-- Run a mixed stream of witness, recovery, adoption
    and fork events. -/
def runRosterFork (st : RosterForkState)
    (evs : List RosterForkEvent) : RosterForkState :=
  evs.foldl stepRosterFork st

/-- One step moves the epoch by zero or exactly one —
    fork resolution in particular never moves it, so a
    resolved fork cannot masquerade as a new rotation. -/
theorem stepRosterFork_epoch_cases (st : RosterForkState)
    (ev : RosterForkEvent) :
    (stepRosterFork st ev).epoch = st.epoch
      ∨ (stepRosterFork st ev).epoch = st.epoch + 1 := by
  cases ev with
  | witness ev => exact Or.inl rfl
  | recover p =>
      by_cases h : recoveryOk st.base p = true
      · exact Or.inr (by simp [stepRosterFork, h])
      · exact Or.inl (by simp [stepRosterFork, h])
  | adopt peer p extra signers =>
      by_cases h : rosterAdoptOk ⟨st.base, st.epoch⟩
          ⟨peer.base, peer.epoch⟩ (st.epoch + 1) p
          = true
      · exact Or.inr (by simp [stepRosterFork, h])
      · exact Or.inl (by simp [stepRosterFork, h])
  | fork peer extra signers =>
      left
      cases hx : st.adopted with
      | none =>
          rw [show stepRosterFork st (.fork peer extra signers)
              = mergeFork st peer extra signers from rfl,
            mergeFork_of_no_adopted (Or.inl hx)]
      | some p =>
          cases hy : peer.adopted with
          | none =>
              rw [show stepRosterFork st
                    (.fork peer extra signers)
                  = mergeFork st peer extra signers from rfl,
                mergeFork_of_no_adopted (Or.inr hy)]
          | some q =>
              by_cases hcond :
                  forkConditions st peer p q = true
              · by_cases hkey : keyLt q p = true
                · rw [show stepRosterFork st
                        (.fork peer extra signers)
                      = mergeFork st peer extra signers
                      from rfl,
                    mergeFork_switch hx hy hcond hkey]
                · have hkeyf : keyLt q p = false := by
                    cases h : keyLt q p with
                    | false => rfl
                    | true => exact absurd h hkey
                  rw [show stepRosterFork st
                        (.fork peer extra signers)
                      = mergeFork st peer extra signers
                      from rfl,
                    mergeFork_keep hx hy hcond hkeyf]
              · rw [show stepRosterFork st
                      (.fork peer extra signers)
                    = mergeFork st peer extra signers from rfl]
                exact (mergeFork_roster_of_not_fork hx hy
                  hcond).2.2

/-- One step never rolls the accepted head back. -/
theorem stepRosterFork_size_mono (st : RosterForkState)
    (ev : RosterForkEvent) :
    st.base.head.size
      ≤ (stepRosterFork st ev).base.head.size := by
  cases ev with
  | witness ev => exact stepUnified_size_mono st.base ev
  | recover p =>
      by_cases h : recoveryOk st.base p = true
      · simp only [stepRosterFork]
        rw [if_pos h, (stepRecovery_preserves st.base p).1]
        exact Nat.le_refl _
      · simp [stepRosterFork, h]
  | adopt peer p extra signers =>
      by_cases h : rosterAdoptOk ⟨st.base, st.epoch⟩
          ⟨peer.base, peer.epoch⟩ (st.epoch + 1) p
          = true
      · simp only [stepRosterFork, h, ite_true]
        exact mergeRosterEpoch_size_ge ⟨st.base, st.epoch⟩
          ⟨peer.base, peer.epoch⟩ (st.epoch + 1) p
          extra signers
      · simp only [stepRosterFork, h, ite_false]
        exact mergeUnified_size_ge st.base peer.base
          extra signers
  | fork peer extra signers =>
      exact mergeFork_size_ge st peer extra signers

/-- One step never un-names a culprit. -/
theorem stepRosterFork_culprits_mono (st : RosterForkState)
    (ev : RosterForkEvent) :
    ∀ w ∈ st.base.culprits,
      w ∈ (stepRosterFork st ev).base.culprits := by
  cases ev with
  | witness ev =>
      exact stepUnified_culprits_mono st.base ev
  | recover p =>
      by_cases h : recoveryOk st.base p = true
      · simp only [stepRosterFork, h, ite_true]
        rw [(stepRecovery_preserves st.base p).2.1]
        exact fun w hw => hw
      · simp [stepRosterFork, h]
  | adopt peer p extra signers =>
      by_cases h : rosterAdoptOk ⟨st.base, st.epoch⟩
          ⟨peer.base, peer.epoch⟩ (st.epoch + 1) p
          = true
      · simp only [stepRosterFork, h, ite_true]
        intro w hw
        rw [mergeRosterEpoch_culprits]
        exact mem_unionCulprits.mpr (Or.inl hw)
      · simp only [stepRosterFork]
        rw [if_neg h]
        intro w hw
        rw [mergeUnified_culprits]
        exact mem_unionCulprits.mpr (Or.inl hw)
  | fork peer extra signers =>
      intro w hw
      rw [show (stepRosterFork st (.fork peer extra signers))
          = mergeFork st peer extra signers from rfl,
        mergeFork_culprits]
      exact mem_unionCulprits.mpr (Or.inl hw)

/-- One step preserves a feasible strict-majority
    threshold. -/
theorem stepRosterFork_majority_preserved
    {st : RosterForkState} (ev : RosterForkEvent)
    (hmaj : st.base.roster.length < 2 * st.base.threshold)
    (hle : st.base.threshold ≤ st.base.roster.length) :
    (stepRosterFork st ev).base.roster.length
        < 2 * (stepRosterFork st ev).base.threshold
      ∧ (stepRosterFork st ev).base.threshold
          ≤ (stepRosterFork st ev).base.roster.length := by
  cases ev with
  | witness ev =>
      obtain ⟨hr, ht⟩ :=
        stepUnified_roster_threshold st.base ev
      simp only [stepRosterFork, hr, ht]
      exact ⟨hmaj, hle⟩
  | recover p =>
      by_cases h : recoveryOk st.base p = true
      · simp only [stepRosterFork, h, if_true,
          stepRecovery_of_ok h]
        exact ⟨(recoveryOk_iff.mp h).2.2.2.2.2.2.1,
          (recoveryOk_iff.mp h).2.2.2.2.2.2.2⟩
      · simp [stepRosterFork, h]
        exact ⟨hmaj, hle⟩
  | adopt peer p extra signers =>
      by_cases h : rosterAdoptOk ⟨st.base, st.epoch⟩
          ⟨peer.base, peer.epoch⟩ (st.epoch + 1) p
          = true
      · simp only [stepRosterFork, h, ite_true]
        obtain ⟨hr, ht, -, -⟩ :=
          mergeRosterEpoch_adopts_roster h
        rw [hr, ht]
        have hrec := (rosterAdoptOk_iff.mp h).2
        exact ⟨(recoveryOk_iff.mp hrec).2.2.2.2.2.2.1,
          (recoveryOk_iff.mp hrec).2.2.2.2.2.2.2⟩
      · simp only [stepRosterFork]
        rw [if_neg h]
        obtain ⟨hr, ht⟩ := mergeUnified_roster_threshold
          st.base peer.base extra signers
        rw [hr, ht]
        exact ⟨hmaj, hle⟩
  | fork peer extra signers =>
      exact mergeFork_majority_preserved hmaj hle

/-- Mixed streams compose. -/
theorem runRosterFork_append (st : RosterForkState)
    (evs₁ evs₂ : List RosterForkEvent) :
    runRosterFork st (evs₁ ++ evs₂)
      = runRosterFork (runRosterFork st evs₁) evs₂ := by
  simp [runRosterFork, List.foldl_append]

/-- Over any interleaving the epoch never decreases and
    rises by at most one per event. -/
theorem runRosterFork_epoch_bounds (st : RosterForkState)
    (evs : List RosterForkEvent) :
    st.epoch ≤ (runRosterFork st evs).epoch
      ∧ (runRosterFork st evs).epoch
          ≤ st.epoch + evs.length := by
  induction evs generalizing st with
  | nil => simp [runRosterFork]
  | cons ev rest ih =>
      have h1 := stepRosterFork_epoch_cases st ev
      have h2 := ih (st := stepRosterFork st ev)
      simp only [runRosterFork, List.foldl_cons,
        List.length_cons] at h2 ⊢
      rcases h1 with h1 | h1 <;> omega

/-- Over any interleaving the accepted size never
    decreases and culprits are never un-named. -/
theorem runRosterFork_mono (st : RosterForkState)
    (evs : List RosterForkEvent) :
    st.base.head.size
        ≤ (runRosterFork st evs).base.head.size
      ∧ ∀ w ∈ st.base.culprits,
          w ∈ (runRosterFork st evs).base.culprits := by
  induction evs generalizing st with
  | nil => simp [runRosterFork]
  | cons ev rest ih =>
      have h1 := stepRosterFork_size_mono st ev
      have hc := stepRosterFork_culprits_mono st ev
      have h2 := ih (st := stepRosterFork st ev)
      simp only [runRosterFork, List.foldl_cons] at h2 ⊢
      exact ⟨by omega, fun w hw => h2.2 w (hc w hw)⟩

/-- No interleaving of witness, recovery, adoption and
    fork events can weaken a strict-majority quorum rule
    to a minority threshold. -/
theorem runRosterFork_majority_preserved
    {st : RosterForkState} (evs : List RosterForkEvent)
    (hmaj : st.base.roster.length < 2 * st.base.threshold)
    (hle : st.base.threshold ≤ st.base.roster.length) :
    (runRosterFork st evs).base.roster.length
        < 2 * (runRosterFork st evs).base.threshold
      ∧ (runRosterFork st evs).base.threshold
          ≤ (runRosterFork st evs).base.roster.length := by
  induction evs generalizing st with
  | nil => exact ⟨hmaj, hle⟩
  | cons ev rest ih =>
      obtain ⟨hmaj', hle'⟩ :=
        stepRosterFork_majority_preserved ev hmaj hle
      have h := ih (st := stepRosterFork st ev) hmaj' hle'
      simpa only [runRosterFork, List.foldl_cons] using h

/-- Concrete instance: both peers rotated from
    `[1, 2, 3, 4]` (culprits `[1, 2]`, approvers `[3, 4]`)
    at epoch 1 — one to `[3, 4, 5, 6]`, the other to
    `[3, 4, 5, 7]`, both threshold 3. `[3, 4, 5, 6]` is
    canonically smaller, so the `[3, 4, 5, 7]` peer
    switches and the `[3, 4, 5, 6]` peer keeps: both end
    on `[3, 4, 5, 6]` at epoch 1, alarm raised. A peer
    proposal approved by culprit 1 is not a fork and
    changes no roster. Checked by `decide`. -/
example :
    mergeFork
        ⟨⟨[3, 4, 5, 7], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 7], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        [] []
      = ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 3⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
    ∧ mergeFork
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 7], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 7], 3, [3, 4]⟩⟩
        [] []
      = ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 3⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
    ∧ mergeFork
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 7], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 7], 3, [1, 3, 4]⟩⟩
        [] []
      = ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩ := by
  decide
