import EpochCatchUpGate

/-! Phase 101: Rehabilitation gate — the one gated way
back for a named culprit.

Phases 77-100 name culprits, quarantine them, gossip
the names, recover around them, and carry the names
verbatim across arbitrarily many epoch boundaries and
catch-ups. Every one of those phases states the same
honest-scope gap: there is no rehabilitation path, so
a culprit named once is named forever — by waiting
(Phase 99), by epoch rollover (Phase 98), and by
healing skew (Phase 100) alike. Forever is safe but
not governable: a deployment that can never forgive
also cannot correct a naming it later agrees was
wrong, except by abandoning the state.

This phase adds exactly one way back, deliberately as
hard to use as Phase 82 recovery: a rehabilitation
proposal names one subject and its approvers, and it
lands only when (`rehabOk_iff`)

* the subject really is a named culprit — rehabilitating
  an innocent is inert (`stepRehab_of_not_culprit`), so
  the gate cannot be used to launder a fake pardon into
  the record;
* the approvers are exactly the nonempty active set
  (roster minus culprits), unanimous as in Phase 82:
  every active witness can veto, a missing approval is
  inert (`stepRehab_missing_active_inert`), and no
  culprit can approve (`rehab_approver_not_culprit`) —
  in particular the subject can never approve their
  own rehabilitation (`rehab_subject_not_approver`),
  because a culprit is by construction outside the
  active set.

What is proved:

* An accepted rehabilitation removes exactly the
  subject from the culprit list — every occurrence,
  and nobody else (`rehab_removes_exactly_subject`) —
  and touches nothing else: roster, threshold, head
  and alarms are preserved by every proposal, accepted
  or not (`stepRehab_preserves`). An invalid proposal
  is a total no-op (`stepRehab_of_not_ok`).
* Before rehabilitation the subject cannot be seated
  by any Phase 82 recovery proposal
  (`rehab_subject_unseatable_before`); after it, a
  recovery proposal seating them passes the recovery
  rule (`rehab_subject_seatable_after`, given a
  duplicate-free roster). Forgiveness is therefore
  exactly the boundary between unseatable and
  seatable — no more, no less: rehabilitation alone
  seats nobody, it only re-opens eligibility.
* Streams compose safely: any stream of rehabilitation
  proposals preserves roster/threshold/head/alarms and
  its culprit list is a subset of the initial one
  (`runRehab_preserves`, `runRehab_culprits_subset`) —
  rehabilitation can only ever un-name, never name.
* Rehabilitation is local until propagated, and that
  is proved, not hidden: merging (Phase 78 union) with
  a peer that still names the subject puts the subject
  back in the merged culprit list
  (`rehab_undone_by_stale_peer`). A pardon that has not
  reached every peer does not survive gossip with a
  stale one; deployment must propagate it like any
  other culprit-list change.

Honest scope: approver ids are modelled ids, as in
Phases 82/85-100 — signature binding, Sybil resistance
and gossip delivery remain TCB/deployment items.
Unanimity protects rehabilitation only while at least
one active witness is honest and withholds approval
from an undeserved pardon; if the active set is empty,
rehabilitation is deliberately impossible here, for
the same reason recovery is (Phase 82): resurrecting
governance with no active witness left is an external
decision. Whether a pardon is *deserved* is a
governance judgement this gate does not make; it only
proves who must agree and exactly what changes.
Certificate existence is not liveness.
-/

/-- A rehabilitation proposal: the culprit to forgive,
    and the witnesses approving the pardon. -/
structure RehabProposal where
  subject : Nat
  approvers : List Nat
deriving DecidableEq, Repr

/-- The rehabilitation rule as a boolean check: the
    subject is a named culprit, and the approvers are
    exactly the nonempty active set (unanimous, as in
    Phase 82 recovery). -/
def rehabOk (st : UnifiedWitnessState)
    (p : RehabProposal) : Bool :=
  decide (p.subject ∈ st.culprits)
    && decide p.approvers.Nodup
    && p.approvers.all (fun w =>
        (activeSigners st.roster st.culprits).contains w)
    && (activeSigners st.roster st.culprits).all (fun w =>
        p.approvers.contains w)
    && decide (0 < (activeSigners st.roster
        st.culprits).length)

/-- Apply a rehabilitation proposal: an accepted
    proposal removes every occurrence of the subject
    from the culprit list and changes nothing else;
    anything else is inert. -/
def stepRehab (st : UnifiedWitnessState)
    (p : RehabProposal) : UnifiedWitnessState :=
  if rehabOk st p = true then
    ⟨st.roster, st.threshold, st.head,
      st.culprits.filter (fun w => w != p.subject),
      st.alarms⟩
  else
    st

/-- Run a stream of rehabilitation proposals. -/
def runRehab (st : UnifiedWitnessState)
    (ps : List RehabProposal) : UnifiedWitnessState :=
  ps.foldl stepRehab st

/-- The rehabilitation rule unfolds exactly: subject
    named, approvers exactly the nonempty active set. -/
theorem rehabOk_iff {st : UnifiedWitnessState}
    {p : RehabProposal} :
    rehabOk st p = true
      ↔ p.subject ∈ st.culprits
        ∧ p.approvers.Nodup
        ∧ (∀ w ∈ p.approvers,
            w ∈ activeSigners st.roster st.culprits)
        ∧ (∀ w ∈ activeSigners st.roster st.culprits,
            w ∈ p.approvers)
        ∧ 0 < (activeSigners st.roster
            st.culprits).length := by
  simp only [rehabOk, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_eq_mem]
  constructor
  · intro h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩,
      h.2.2.2.2⟩

/-- An accepted rehabilitation: culprits lose exactly
    the subject, every other field verbatim. -/
theorem stepRehab_of_ok {st : UnifiedWitnessState}
    {p : RehabProposal} (h : rehabOk st p = true) :
    stepRehab st p
      = ⟨st.roster, st.threshold, st.head,
          st.culprits.filter (fun w => w != p.subject),
          st.alarms⟩ := by
  simp [stepRehab, h]

/-- An invalid rehabilitation proposal is a total
    no-op. -/
theorem stepRehab_of_not_ok {st : UnifiedWitnessState}
    {p : RehabProposal} (h : rehabOk st p ≠ true) :
    stepRehab st p = st := by
  simp [stepRehab, h]

/-- Every rehabilitation proposal, accepted or not,
    preserves roster, threshold, head and alarms.
    Rehabilitation cannot rotate the roster, weaken
    the threshold, roll back the head, or silence
    alarms. -/
theorem stepRehab_preserves (st : UnifiedWitnessState)
    (p : RehabProposal) :
    (stepRehab st p).roster = st.roster
    ∧ (stepRehab st p).threshold = st.threshold
    ∧ (stepRehab st p).head = st.head
    ∧ (stepRehab st p).alarms = st.alarms := by
  by_cases h : rehabOk st p = true
  · rw [stepRehab_of_ok h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [stepRehab_of_not_ok h]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- No culprit can approve a rehabilitation: approvers
    come from the active set, which excludes culprits
    by construction. -/
theorem rehab_approver_not_culprit
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true)
    {w : Nat} (hw : w ∈ p.approvers) :
    w ∉ st.culprits :=
  (mem_activeSigners.mp
    ((rehabOk_iff.mp h).2.2.1 w hw)).2

/-- No self-pardon: the subject, being a culprit, can
    never be among their own approvers. -/
theorem rehab_subject_not_approver
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true) :
    p.subject ∉ p.approvers := fun hw =>
  rehab_approver_not_culprit h hw
    (rehabOk_iff.mp h).1

/-- Rehabilitating an innocent is inert: the gate
    cannot mint a pardon for somebody never named. -/
theorem stepRehab_of_not_culprit
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : p.subject ∉ st.culprits) :
    stepRehab st p = st :=
  stepRehab_of_not_ok (fun hok =>
    h (rehabOk_iff.mp hok).1)

/-- A missing active approval makes the proposal
    inert: every active witness holds a veto. -/
theorem stepRehab_missing_active_inert
    {st : UnifiedWitnessState} {p : RehabProposal}
    {w : Nat}
    (hw : w ∈ activeSigners st.roster st.culprits)
    (hmiss : w ∉ p.approvers) :
    stepRehab st p = st :=
  stepRehab_of_not_ok (fun hok =>
    hmiss ((rehabOk_iff.mp hok).2.2.2.1 w hw))

/-- Headline exactness: after an accepted
    rehabilitation, membership in the culprit list is
    exactly membership before, minus the subject.
    Every occurrence of the subject goes; nobody else
    is un-named, and nobody new is named. -/
theorem rehab_removes_exactly_subject
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true) (a : Nat) :
    a ∈ (stepRehab st p).culprits
      ↔ a ∈ st.culprits ∧ a ≠ p.subject := by
  rw [stepRehab_of_ok h]
  simp only [List.mem_filter, bne_iff_ne]

/-- The subject really is un-named afterwards. -/
theorem rehab_subject_removed
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true) :
    p.subject ∉ (stepRehab st p).culprits := by
  rw [rehab_removes_exactly_subject h]
  rintro ⟨-, hne⟩; exact hne rfl

/-- Rehabilitation only ever un-names: the resulting
    culprit list is a subset of the previous one,
    accepted or not. -/
theorem stepRehab_culprits_subset
    (st : UnifiedWitnessState) (p : RehabProposal) :
    ∀ a ∈ (stepRehab st p).culprits,
      a ∈ st.culprits := by
  by_cases h : rehabOk st p = true
  · intro a ha
    exact ((rehab_removes_exactly_subject h a).mp ha).1
  · rw [stepRehab_of_not_ok h]
    exact fun _ ha => ha

/-- Before rehabilitation, no Phase 82 recovery
    proposal can seat the subject: the culprit-free
    roster rule refuses them. -/
theorem rehab_subject_unseatable_before
    {st : UnifiedWitnessState} {p : RehabProposal}
    (hsub : p.subject ∈ st.culprits)
    {q : RecoveryProposal}
    (hq : p.subject ∈ q.newRoster) :
    recoveryOk st q ≠ true := fun hok =>
  (recoveryOk_iff.mp hok).2.2.2.2.2.1 p.subject hq hsub

/-- After rehabilitation, eligibility is exactly
    restored: some recovery proposal seating the
    subject passes the Phase 82 rule (a singleton
    roster at threshold 1, approved by the whole
    post-rehabilitation active set, which still
    contains the previously active witnesses).
    Rehabilitation seats nobody by itself; it only
    re-opens the door recovery then walks through. -/
theorem rehab_subject_seatable_after
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true)
    (hroster : st.roster.Nodup) :
    ∃ q : RecoveryProposal,
      p.subject ∈ q.newRoster
      ∧ recoveryOk (stepRehab st p) q = true := by
  obtain ⟨-, -, -, hall, hpos⟩ := rehabOk_iff.mp h
  refine ⟨⟨[p.subject], 1,
    activeSigners st.roster
      (st.culprits.filter (fun w => w != p.subject))⟩,
    by simp, ?_⟩
  rw [stepRehab_of_ok h, recoveryOk_iff]
  refine ⟨?_, fun w hw => hw, fun w hw => hw, ?_,
    by simp, ?_, by simp, by simp⟩
  · -- approvers duplicate-free: a filter of the roster
    exact List.filter_sublist.nodup hroster
  · -- active set still nonempty: it only grew
    obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hpos
    apply List.length_pos_of_mem
    rw [mem_activeSigners] at hw ⊢
    exact ⟨hw.1, fun hwc =>
      hw.2 (List.mem_filter.mp hwc).1⟩
  · intro w hw
    rw [List.mem_singleton] at hw
    rw [hw]
    simp only [List.mem_filter, bne_iff_ne]
    rintro ⟨-, hne⟩; exact hne rfl

/-- Any stream of rehabilitation proposals preserves
    roster, threshold, head and alarms. -/
theorem runRehab_preserves (st : UnifiedWitnessState)
    (ps : List RehabProposal) :
    (runRehab st ps).roster = st.roster
    ∧ (runRehab st ps).threshold = st.threshold
    ∧ (runRehab st ps).head = st.head
    ∧ (runRehab st ps).alarms = st.alarms := by
  induction ps generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons p ps ih =>
    have hstep := stepRehab_preserves st p
    have hrest := ih (st := stepRehab st p)
    show (runRehab (stepRehab st p) ps).roster = _
      ∧ _ ∧ _ ∧ _
    exact ⟨hrest.1.trans hstep.1,
      hrest.2.1.trans hstep.2.1,
      hrest.2.2.1.trans hstep.2.2.1,
      hrest.2.2.2.trans hstep.2.2.2⟩

/-- Any stream of rehabilitation proposals only
    un-names: final culprits are a subset of the
    initial culprits. Rehabilitation can never be
    used to name somebody new. -/
theorem runRehab_culprits_subset
    (st : UnifiedWitnessState)
    (ps : List RehabProposal) :
    ∀ a ∈ (runRehab st ps).culprits,
      a ∈ st.culprits := by
  induction ps generalizing st with
  | nil => exact fun _ ha => ha
  | cons p ps ih =>
    intro a ha
    exact stepRehab_culprits_subset st p a
      (ih (st := stepRehab st p) a ha)

/-- Rehabilitation is local until propagated: merging
    the rehabilitated culprit list with a stale peer
    that still names the subject (Phase 78 union)
    puts the subject back. A pardon must reach every
    peer before it survives gossip. -/
theorem rehab_undone_by_stale_peer
    {st : UnifiedWitnessState} {p : RehabProposal}
    (_h : rehabOk st p = true)
    {peerCulprits : List Nat}
    (hpeer : p.subject ∈ peerCulprits) :
    p.subject ∈ unionCulprits
      (stepRehab st p).culprits peerCulprits :=
  mem_unionCulprits.mpr (Or.inr hpeer)

/-- Concrete instance: roster `[4, 5, 6, 7]`, culprits
    `[1, 2, 3]` (Phase 97's converged deployment
    shape). Active set is the whole roster, so a
    unanimous pardon of culprit 1 lands and removes
    exactly 1; the same pardon missing approver 7 is
    inert; culprit 2 approving is inert; pardoning
    innocent 4 is inert; and after the pardon a
    recovery proposal can seat 1 again. Checked by
    `decide`. -/
example :
    let st : UnifiedWitnessState :=
      ⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10], [1, 2, 3], 0⟩
    (stepRehab st ⟨1, [4, 5, 6, 7]⟩).culprits = [2, 3]
    ∧ (stepRehab st ⟨1, [4, 5, 6]⟩).culprits = [1, 2, 3]
    ∧ (stepRehab st ⟨1, [2, 4, 5, 6, 7]⟩).culprits
      = [1, 2, 3]
    ∧ (stepRehab st ⟨4, [4, 5, 6, 7]⟩).culprits
      = [1, 2, 3]
    ∧ recoveryOk (stepRehab st ⟨1, [4, 5, 6, 7]⟩)
        ⟨[1, 4, 5, 6], 3, [4, 5, 6, 7]⟩ = true
    ∧ recoveryOk st ⟨[1, 4, 5, 6], 3, [4, 5, 6, 7]⟩
        = false := by
  decide
