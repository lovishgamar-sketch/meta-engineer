import RehabilitationGate

/-! Phase 102: Pardon propagation — a rehabilitation
that survives gossip with a stale peer.

Phase 101 added the one gated way back for a named
culprit, and proved its own limitation in the same
breath: rehabilitation is local, so merging (Phase 78
union) with a peer that still names the subject puts
the subject straight back (`rehab_undone_by_stale_peer`).
A pardon that has not reached every peer does not
survive contact with one that missed it — which, in a
gossip deployment, is most pardons most of the time.

This phase makes the pardon itself gossipable. A
`PardonState` carries, beside the unified witness
state, the list of rehabilitation proposals that were
accepted (`stepPardon` records exactly the proposals
Phase 101 accepted, and is inert otherwise). The merge
rule `mergePardon` then works in the only safe order:

* first form the Phase 78 culprit union of both sides,
  so nobody either side named is lost;
* then re-validate every pardon certificate either
  side carries *against that union* (`pardonCertOk`:
  subject really named in the union, approvers exactly
  the nonempty active set of the union) and remove
  exactly the subjects of the certificates that still
  validate.

Re-validation at merge time is the point. A certificate
is not a trusted tombstone: a forged or incomplete
pardon (missing approver, culprit approver, subject
never named) validates against no union and removes
nobody (`mergePardon_keeps_unpardoned`), so carrying a
fake pardon in gossip gains an attacker nothing. But a
genuine unanimous pardon re-validates against the
stale peer's own culprit list — the union restores
exactly the pre-pardon culprit set the approvers were
judged against — so the subject stays un-named after
the merge (`pardon_then_stale_merge`), while every
other culprit either side named stays named. That is
the exact negation of Phase 101's limitation, under
the same unanimity rule, with no new trust.

What is proved:

* Exactness of the merge: membership in the merged
  culprit list is membership on either side, minus
  subjects of certificates valid against the union
  (`mem_mergePardon_culprits`). Nobody is fabricated
  (`mergePardon_no_fabrication`), and a subject with
  no valid certificate is never removed.
* A valid certificate on either side keeps its subject
  out of the merged list even if the other side still
  names them (`pardon_survives_merge`); certificates
  accumulate across merges, so a pardon keeps
  propagating (`mergePardon_pardons`).
* End to end: a Phase 101 unanimous pardon, then a
  merge with a completely stale peer holding the
  pre-pardon state, leaves the subject un-named and
  every other culprit named (`pardon_then_stale_merge`).
* Merge is commutative on culprit membership when
  both sides share a roster (`mergePardon_comm_mem`):
  who is named after gossip does not depend on who
  initiated it. Roster, threshold and head come from
  the left state and alarms take the maximum, as in
  Phase 81's merged base; head adoption itself remains
  Phase 81's rule and is not redone here.

Proved limitation, not hidden: re-validation judges
the certificate against today's union, so if one of
the approvers has since been named a culprit
themselves, the certificate no longer validates
(`pardonCertOk_invalid_of_approver_named`) and the
subject can return on merge. A pardon approved by a
witness later proved dishonest is exactly the pardon
a deployment should re-examine, so this fails closed;
but it does mean pardons are not unconditional
tombstones, and no such claim is made.

Honest scope: modelled ids as in Phases 82/85-101 —
signature binding of approver ids, Sybil resistance
and gossip delivery remain TCB/deployment items; a
certificate proves the approver *set* was unanimous,
not that those witnesses really signed, which is the
same modelled-id assumption every phase since 74 has
carried. Left roster/threshold/head are authoritative,
as in Phase 81, so peers with different rosters are
outside the claim. Whether a pardon is deserved
remains a governance judgement (Phase 101).
Certificate existence is not liveness.
-/

/-- A unified witness state plus the rehabilitation
    certificates accepted so far, carried so the
    pardon can propagate by gossip. -/
structure PardonState where
  base : UnifiedWitnessState
  pardons : List RehabProposal
deriving DecidableEq, Repr

/-- Re-validate a pardon certificate against a roster
    and a culprit list: the subject is really named,
    and the approvers are exactly the nonempty active
    set. This is Phase 101's rule, stated over the
    two fields it actually reads, so it can be judged
    against a merged culprit union at gossip time. -/
def pardonCertOk (roster culprits : List Nat)
    (p : RehabProposal) : Bool :=
  decide (p.subject ∈ culprits)
    && decide p.approvers.Nodup
    && p.approvers.all (fun w =>
        (activeSigners roster culprits).contains w)
    && (activeSigners roster culprits).all (fun w =>
        p.approvers.contains w)
    && decide (0 < (activeSigners roster
        culprits).length)

/-- The certificate rule unfolds exactly: subject
    named, approvers exactly the nonempty active set. -/
theorem pardonCertOk_iff {roster culprits : List Nat}
    {p : RehabProposal} :
    pardonCertOk roster culprits p = true
      ↔ p.subject ∈ culprits
        ∧ p.approvers.Nodup
        ∧ (∀ w ∈ p.approvers,
            w ∈ activeSigners roster culprits)
        ∧ (∀ w ∈ activeSigners roster culprits,
            w ∈ p.approvers)
        ∧ 0 < (activeSigners roster culprits).length := by
  simp only [pardonCertOk, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem]
  constructor
  · intro h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩,
      h.2.2.2.2⟩

/-- Phase 101's rule is certificate validation against
    the state's own roster and culprits: a pardon
    accepted there is a certificate that validates
    here, with no translation gap. -/
theorem rehabOk_eq_pardonCertOk
    (st : UnifiedWitnessState) (p : RehabProposal) :
    rehabOk st p
      = pardonCertOk st.roster st.culprits p :=
  rfl

/-- Certificate validation sees culprits only as a set:
    same roster and same culprit membership give the
    same verdict, whatever the order or duplicates a
    merge produced. This is what lets a certificate
    judged pre-pardon re-validate against a union. -/
theorem pardonCertOk_eq_of_culprits_mem_eq
    {roster c1 c2 : List Nat} {p : RehabProposal}
    (h : ∀ w, w ∈ c1 ↔ w ∈ c2) :
    pardonCertOk roster c1 p
      = pardonCertOk roster c2 p := by
  have hdec : decide (p.subject ∈ c1)
      = decide (p.subject ∈ c2) := by
    simp [h p.subject]
  unfold pardonCertOk
  rw [hdec, activeSigners_eq_of_culprits_mem_eq h]

/-- Accept a rehabilitation proposal and record its
    certificate for gossip; anything Phase 101 refuses
    is inert and records nothing. -/
def stepPardon (s : PardonState)
    (p : RehabProposal) : PardonState :=
  if rehabOk s.base p = true then
    ⟨stepRehab s.base p, p :: s.pardons⟩
  else
    s

/-- An accepted pardon: subject un-named by Phase 101's
    rule, certificate recorded at the head of the list. -/
theorem stepPardon_of_ok {s : PardonState}
    {p : RehabProposal} (h : rehabOk s.base p = true) :
    stepPardon s p
      = ⟨stepRehab s.base p, p :: s.pardons⟩ := by
  simp [stepPardon, h]

/-- A refused pardon is a total no-op: no un-naming,
    and no certificate minted to gossip later. -/
theorem stepPardon_of_not_ok {s : PardonState}
    {p : RehabProposal} (h : rehabOk s.base p ≠ true) :
    stepPardon s p = s := by
  simp [stepPardon, h]

/-- The subjects of the certificates that validate
    against this roster and culprit list. -/
def validPardonSubjects (roster culprits : List Nat)
    (ps : List RehabProposal) : List Nat :=
  (ps.filter (fun p =>
    pardonCertOk roster culprits p)).map
    RehabProposal.subject

/-- The merged culprit list: the Phase 78 union of
    both sides, minus exactly the subjects of the
    certificates (from either side) that re-validate
    against that union. Union first, pardon second —
    the stale peer's naming is what lets the genuine
    certificate re-validate. -/
def mergedPardonCulprits (x y : PardonState) :
    List Nat :=
  (unionCulprits x.base.culprits
      y.base.culprits).filter (fun w =>
    !(validPardonSubjects x.base.roster
        (unionCulprits x.base.culprits y.base.culprits)
        (x.pardons ++ y.pardons)).contains w)

/-- Merge two pardon states: left roster, threshold
    and head (Phase 81's merged-base convention; head
    adoption stays Phase 81's rule), merged culprits
    as above, larger alarm counter, and every
    certificate from both sides kept for further
    propagation. -/
def mergePardon (x y : PardonState) : PardonState :=
  ⟨⟨x.base.roster, x.base.threshold, x.base.head,
      mergedPardonCulprits x y,
      max x.base.alarms y.base.alarms⟩,
    x.pardons ++ y.pardons⟩

/-- Headline exactness: merged culprit membership is
    membership on either side, minus subjects of
    certificates valid against the union. Nobody is
    lost except by a valid pardon; nobody is invented. -/
theorem mem_mergePardon_culprits
    {x y : PardonState} {w : Nat} :
    w ∈ (mergePardon x y).base.culprits
      ↔ (w ∈ x.base.culprits ∨ w ∈ y.base.culprits)
        ∧ ∀ p ∈ x.pardons ++ y.pardons,
            pardonCertOk x.base.roster
              (unionCulprits x.base.culprits
                y.base.culprits) p = true
            → w ≠ p.subject := by
  show w ∈ mergedPardonCulprits x y ↔ _
  rw [mergedPardonCulprits, List.mem_filter]
  constructor
  · rintro ⟨hu, hnot⟩
    have hnotmem : w ∉ validPardonSubjects x.base.roster
        (unionCulprits x.base.culprits y.base.culprits)
        (x.pardons ++ y.pardons) := by
      simpa [List.contains_eq_mem] using hnot
    refine ⟨mem_unionCulprits.mp hu, ?_⟩
    intro p hp hok hweq
    apply hnotmem
    rw [validPardonSubjects, List.mem_map]
    exact ⟨p, List.mem_filter.mpr ⟨hp, hok⟩, hweq.symm⟩
  · rintro ⟨hu, hno⟩
    refine ⟨mem_unionCulprits.mpr hu, ?_⟩
    have hnotmem : w ∉ validPardonSubjects x.base.roster
        (unionCulprits x.base.culprits y.base.culprits)
        (x.pardons ++ y.pardons) := by
      intro hm
      rw [validPardonSubjects, List.mem_map] at hm
      obtain ⟨p, hp, hpsubj⟩ := hm
      obtain ⟨hp_in, hp_ok⟩ := List.mem_filter.mp hp
      exact hno p hp_in hp_ok hpsubj.symm
    simp [List.contains_eq_mem, hnotmem]

/-- Nobody is fabricated by a pardon merge: every
    merged culprit was named by one of the sides. -/
theorem mergePardon_no_fabrication
    {x y : PardonState} {w : Nat}
    (hw : w ∈ (mergePardon x y).base.culprits) :
    w ∈ x.base.culprits ∨ w ∈ y.base.culprits :=
  (mem_mergePardon_culprits.mp hw).1

/-- A certificate valid against the union keeps its
    subject out of the merged list, whichever side
    carried the certificate and whichever side still
    names the subject. This is the stale-peer case. -/
theorem pardon_survives_merge
    {x y : PardonState} {p : RehabProposal}
    (hp : p ∈ x.pardons ++ y.pardons)
    (hok : pardonCertOk x.base.roster
      (unionCulprits x.base.culprits
        y.base.culprits) p = true) :
    p.subject ∉ (mergePardon x y).base.culprits :=
  fun hw =>
    (mem_mergePardon_culprits.mp hw).2 p hp hok rfl

/-- No valid certificate, no removal: anyone named by
    either side who is not the subject of a certificate
    valid against the union stays named. A forged or
    incomplete pardon therefore removes nobody. -/
theorem mergePardon_keeps_unpardoned
    {x y : PardonState} {w : Nat}
    (hw : w ∈ x.base.culprits ∨ w ∈ y.base.culprits)
    (hno : ∀ p ∈ x.pardons ++ y.pardons,
      pardonCertOk x.base.roster
        (unionCulprits x.base.culprits
          y.base.culprits) p = true
      → w ≠ p.subject) :
    w ∈ (mergePardon x y).base.culprits :=
  mem_mergePardon_culprits.mpr ⟨hw, hno⟩

/-- Certificates accumulate across a merge: every
    certificate either side carried is still carried,
    so a pardon keeps propagating to further peers. -/
theorem mergePardon_pardons (x y : PardonState) :
    (mergePardon x y).pardons
      = x.pardons ++ y.pardons :=
  rfl

/-- A pardon merge keeps the left roster, threshold
    and head verbatim and takes the larger alarm
    counter: gossiping a pardon cannot rotate the
    roster, weaken the threshold, move the head, or
    silence alarms. -/
theorem mergePardon_preserves (x y : PardonState) :
    (mergePardon x y).base.roster = x.base.roster
    ∧ (mergePardon x y).base.threshold
        = x.base.threshold
    ∧ (mergePardon x y).base.head = x.base.head
    ∧ (mergePardon x y).base.alarms
        = max x.base.alarms y.base.alarms :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Merge is commutative on culprit membership when
    both sides share a roster: who is named after
    gossip does not depend on who initiated it, even
    though the left head/roster convention is
    directional. -/
theorem mergePardon_comm_mem
    {x y : PardonState} {w : Nat}
    (hroster : x.base.roster = y.base.roster) :
    w ∈ (mergePardon x y).base.culprits
      ↔ w ∈ (mergePardon y x).base.culprits := by
  rw [mem_mergePardon_culprits, mem_mergePardon_culprits]
  constructor
  · rintro ⟨hw, hno⟩
    refine ⟨hw.symm, ?_⟩
    intro p hp hok
    apply hno p
    · rw [List.mem_append] at hp ⊢
      exact hp.symm
    · rw [← hroster] at hok
      rwa [pardonCertOk_eq_of_culprits_mem_eq
        (c1 := unionCulprits y.base.culprits
          x.base.culprits)
        (c2 := unionCulprits x.base.culprits
          y.base.culprits)
        (fun a => by
          rw [mem_unionCulprits, mem_unionCulprits]
          exact or_comm)] at hok
  · rintro ⟨hw, hno⟩
    refine ⟨hw.symm, ?_⟩
    intro p hp hok
    apply hno p
    · rw [List.mem_append] at hp ⊢
      exact hp.symm
    · rw [hroster] at hok
      rwa [pardonCertOk_eq_of_culprits_mem_eq
        (c1 := unionCulprits x.base.culprits
          y.base.culprits)
        (c2 := unionCulprits y.base.culprits
          x.base.culprits)
        (fun a => by
          rw [mem_unionCulprits, mem_unionCulprits]
          exact or_comm)] at hok

/-- End to end, the negation of Phase 101's
    limitation: a unanimous pardon is accepted and
    recorded, then merged with a completely stale peer
    still holding the pre-pardon state. The subject
    stays un-named — the union restores the culprit
    set the certificate was judged against, so it
    re-validates — and every other culprit stays
    named. The pardon survives gossip. -/
theorem pardon_then_stale_merge
    {st : UnifiedWitnessState} {p : RehabProposal}
    (h : rehabOk st p = true) :
    p.subject ∉ (mergePardon
        (stepPardon ⟨st, []⟩ p) ⟨st, []⟩).base.culprits
    ∧ ∀ a ∈ st.culprits, a ≠ p.subject →
        a ∈ (mergePardon
          (stepPardon ⟨st, []⟩ p) ⟨st, []⟩).base.culprits := by
  rw [stepPardon_of_ok h]
  -- The union with the stale peer has exactly the
  -- pre-pardon culprit membership.
  have hunion : ∀ w,
      w ∈ unionCulprits (stepRehab st p).culprits
          st.culprits
        ↔ w ∈ st.culprits := by
    intro w
    rw [mem_unionCulprits]
    constructor
    · rintro (hw | hw)
      · exact stepRehab_culprits_subset st p w hw
      · exact hw
    · exact Or.inr
  -- So the certificate re-validates against the union.
  have hcert : pardonCertOk (stepRehab st p).roster
      (unionCulprits (stepRehab st p).culprits
        st.culprits) p = true := by
    rw [(stepRehab_preserves st p).1,
      pardonCertOk_eq_of_culprits_mem_eq hunion,
      ← rehabOk_eq_pardonCertOk]
    exact h
  constructor
  · exact pardon_survives_merge (by simp) hcert
  · intro a ha hane
    apply mergePardon_keeps_unpardoned (Or.inr ha)
    intro q hq _hcertq
    simp at hq
    rw [hq]
    exact hane

/-- Proved limitation: if an approver has since been
    named a culprit, the certificate no longer
    re-validates — approvers must be active, and a
    named approver is not. Pardons fail closed when
    their approvers fall; they are not unconditional
    tombstones. -/
theorem pardonCertOk_invalid_of_approver_named
    {roster culprits : List Nat} {p : RehabProposal}
    {w : Nat} (hw : w ∈ p.approvers)
    (hnamed : w ∈ culprits) :
    pardonCertOk roster culprits p ≠ true :=
  fun hok =>
    (mem_activeSigners.mp
      ((pardonCertOk_iff.mp hok).2.2.1 w hw)).2 hnamed

/-- Concrete instance: roster `[4, 5, 6, 7]`, culprits
    `[1, 2, 3]` (Phase 101's shape). A unanimous
    pardon of 1 is accepted and recorded; merging
    with the stale pre-pardon peer keeps culprits at
    `[2, 3]` — 1 does not resurrect. A forged
    certificate missing approver 7 removes nobody.
    And if approver 4 has since been named, the
    genuine certificate stops re-validating and 1
    returns: the proved limitation, checked by
    `decide`. -/
example :
    let st : UnifiedWitnessState :=
      ⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10], [1, 2, 3], 0⟩
    let carrier : PardonState :=
      stepPardon ⟨st, []⟩ ⟨1, [4, 5, 6, 7]⟩
    carrier.base.culprits = [2, 3]
    ∧ carrier.pardons = [⟨1, [4, 5, 6, 7]⟩]
    ∧ (mergePardon carrier ⟨st, []⟩).base.culprits
      = [2, 3]
    ∧ (mergePardon ⟨st, [⟨1, [4, 5, 6]⟩]⟩
        ⟨st, []⟩).base.culprits = [1, 2, 3]
    ∧ (mergePardon carrier
        ⟨⟨[4, 5, 6, 7], 3, treeHeadOf [20, 10],
          [1, 2, 3, 4], 0⟩, []⟩).base.culprits
      = [2, 3, 1, 4] := by
  decide
