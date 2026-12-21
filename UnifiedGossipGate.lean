import UnifiedWitnessGate

/-! Phase 81: Unified gossip gate — merging two unified
witness states without losing quarantine or adopting an
unproved head.

Phase 80 unified checkpoint acceptance, evidence and
quarantine in one state machine, but left one wiring gap
in its honest scope: merging culprit lists across peers
was Phase 78 over the accountability projection, so a
deployment still had to decide by hand how a peer's
culprits, alarms and accepted head combine with its own.
Phase 81 is that merge rule for the unified state itself.

The ordering is the point. `mergeUnified x y extra
signers` first forms the merged base — left roster and
threshold, left head, the Phase 78 culprit union, the
larger alarm counter — and only then offers the peer's
head to that base as an ordinary Phase 80 observation,
with `extra` as the claimed consistency proof and
`signers` as its cosigners. So the peer's own culprit
knowledge is already in force before its head is judged:
a head cosigned by a witness either side has named
cannot be adopted (`mergeUnified_culprit_cert_inert`),
and any head that is adopted was cosigned by nobody
either side named (`mergeUnified_adopted_no_culprit`).

What is proved:

* Culprits merge exactly as in Phase 78, whatever the
  head outcome: membership in the merged list is
  membership in one of the sources
  (`mem_mergeUnified_culprits`), so nobody is lost and
  nobody is fabricated, merge is commutative and
  absorbing on culprit sets, and merged culprits survive
  all later unified events
  (`mergeUnified_then_run_culprits_mono`). The culprit
  projection is exactly the Phase 78 merge of the
  accountability projections
  (`mergeUnified_accountability_culprits`).
* The head is never invented and never rolls back: it is
  the left head or the peer head
  (`mergeUnified_head_cases`), its size never decreases,
  a same-size fork alarms once over the larger counter
  and is never adopted (`mergeUnified_fork`), and a
  larger peer head is adopted exactly under the Phase 80
  conditions — verifying consistency proof of exactly
  the size difference plus a certificate quarantined
  against the *merged* culprit list
  (`mergeUnified_adopts`).
* Alarms never decrease below either source and grow by
  at most the one fork alarm (`mergeUnified_alarms_bounds`);
  away from a fork they are exactly the larger counter,
  so alarm counts agree under swapping the peers even
  when head adoption is directional
  (`mergeUnified_comm_alarms`).
* Merging a state with itself is the identity exactly
  (`mergeUnified_self`): re-receiving your own gossip
  changes nothing, whatever proof or certificate rides
  along.

Honest scope: this is the merge rule for two states of
the same deployment — the left roster and threshold are
authoritative, so peers with different rosters or
thresholds are outside the claim, as are gossip delivery,
signature binding of signer ids, and collision resistance
of a real digest. Head convergence is conditional, not
automatic: the peer head moves only when a verifying
consistency proof and a merged-quarantine certificate are
actually presented with the gossip; without them the
culprits and alarms still merge and the head stays.
-/

/-- The merged base before the peer head is judged: left
    roster, threshold and head, culprit union (Phase 78),
    larger alarm counter. -/
def mergedBase (x y : UnifiedWitnessState) :
    UnifiedWitnessState :=
  ⟨x.roster, x.threshold, x.head,
    unionCulprits x.culprits y.culprits,
    max x.alarms y.alarms⟩

/-- Merge peer state `y` into `x`: culprits and alarms
    merge first, then `y`'s head is offered to the merged
    base as a Phase 80 observation carrying the claimed
    consistency proof `extra` and cosigners `signers`. -/
def mergeUnified (x y : UnifiedWitnessState)
    (extra signers : List Nat) : UnifiedWitnessState :=
  stepUnified (mergedBase x y) (.observe y.head extra signers)

/-- An observation never changes the culprit list. -/
theorem stepUnified_observe_culprits
    (st : UnifiedWitnessState) (claimed : TreeHead)
    (extra signers : List Nat) :
    (stepUnified st (.observe claimed extra signers)).culprits
      = st.culprits := by
  by_cases hfork : claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root
  · rw [stepUnified_observe_equivocation hfork.1 hfork.2]
  · by_cases hacc : st.head.size < claimed.size
        ∧ extra.length = claimed.size - st.head.size
        ∧ verifyConsistency st.head.root claimed.root
            extra = true
        ∧ quarantinedCertOk st.roster st.threshold
            st.culprits signers = true
    · rw [stepUnified_observe_extends hacc.1 hacc.2.1
        hacc.2.2.1 hacc.2.2.2]
    · have h : stepUnified st (.observe claimed extra signers)
          = st := by
        simp [stepUnified, hfork, hacc]
      rw [h]

/-- The merged culprit list is exactly the Phase 78 union,
    whatever happens to the head. -/
theorem mergeUnified_culprits
    (x y : UnifiedWitnessState) (extra signers : List Nat) :
    (mergeUnified x y extra signers).culprits
      = unionCulprits x.culprits y.culprits :=
  stepUnified_observe_culprits _ _ _ _

/-- Nobody is lost and nobody is fabricated: merged
    culprit membership is membership in one source. -/
theorem mem_mergeUnified_culprits
    {x y : UnifiedWitnessState} {extra signers : List Nat}
    {w : Nat} :
    w ∈ (mergeUnified x y extra signers).culprits
      ↔ w ∈ x.culprits ∨ w ∈ y.culprits := by
  rw [mergeUnified_culprits]
  exact mem_unionCulprits

/-- The culprit projection of the unified merge is exactly
    the Phase 78 merge of the accountability projections. -/
theorem mergeUnified_accountability_culprits
    (x y : UnifiedWitnessState) (extra signers : List Nat) :
    (unifiedToAccountability
        (mergeUnified x y extra signers)).culprits
      = (mergeAccountability (unifiedToAccountability x)
          (unifiedToAccountability y)).culprits :=
  mergeUnified_culprits x y extra signers

/-- Merge keeps the left roster and threshold: it is a
    same-deployment rule, and the quorum rule is not up
    for renegotiation by gossip. -/
theorem mergeUnified_roster_threshold
    (x y : UnifiedWitnessState) (extra signers : List Nat) :
    (mergeUnified x y extra signers).roster = x.roster
      ∧ (mergeUnified x y extra signers).threshold
        = x.threshold :=
  stepUnified_roster_threshold _ _

/-- The merged head is one of the two source heads: gossip
    invents no checkpoint. -/
theorem mergeUnified_head_cases
    (x y : UnifiedWitnessState) (extra signers : List Nat) :
    (mergeUnified x y extra signers).head = x.head
      ∨ (mergeUnified x y extra signers).head = y.head := by
  by_cases hfork : y.head.size = x.head.size
      ∧ y.head.root ≠ x.head.root
  · left
    rw [mergeUnified, stepUnified_observe_equivocation
      (st := mergedBase x y) hfork.1 hfork.2]
    rfl
  · by_cases hacc : x.head.size < y.head.size
        ∧ extra.length = y.head.size - x.head.size
        ∧ verifyConsistency x.head.root y.head.root
            extra = true
        ∧ quarantinedCertOk x.roster x.threshold
            (unionCulprits x.culprits y.culprits)
            signers = true
    · right
      rw [mergeUnified, stepUnified_observe_extends
        (st := mergedBase x y) hacc.1 hacc.2.1 hacc.2.2.1
        hacc.2.2.2]
    · left
      have h : mergeUnified x y extra signers
          = mergedBase x y := by
        simp [mergeUnified, mergedBase, stepUnified,
          hfork, hacc]
      rw [h]
      rfl

/-- The merged head never rolls back below the left head. -/
theorem mergeUnified_size_ge
    (x y : UnifiedWitnessState) (extra signers : List Nat) :
    x.head.size
      ≤ (mergeUnified x y extra signers).head.size :=
  stepUnified_size_mono (mergedBase x y) _

/-- Alarms never drop below either source and exceed the
    larger counter by at most the one fork alarm. -/
theorem mergeUnified_alarms_bounds
    (x y : UnifiedWitnessState) (extra signers : List Nat) :
    x.alarms ≤ (mergeUnified x y extra signers).alarms
      ∧ y.alarms ≤ (mergeUnified x y extra signers).alarms
      ∧ (mergeUnified x y extra signers).alarms
        ≤ max x.alarms y.alarms + 1 := by
  have h := stepUnified_alarms_bounds (mergedBase x y)
    (.observe y.head extra signers)
  refine ⟨Nat.le_trans (Nat.le_max_left _ _) h.1,
    Nat.le_trans (Nat.le_max_right _ _) h.1, h.2⟩

/-- A same-size fork head alarms once over the larger
    counter and is never adopted; the culprits still
    merge. -/
theorem mergeUnified_fork
    {x y : UnifiedWitnessState} {extra signers : List Nat}
    (hsize : y.head.size = x.head.size)
    (hroot : y.head.root ≠ x.head.root) :
    mergeUnified x y extra signers
      = ⟨x.roster, x.threshold, x.head,
          unionCulprits x.culprits y.culprits,
          max x.alarms y.alarms + 1⟩ :=
  stepUnified_observe_equivocation hsize hroot

/-- A larger peer head is adopted exactly under the
    Phase 80 conditions, with the certificate quarantined
    against the merged culprit list — not just the left
    one. -/
theorem mergeUnified_adopts
    {x y : UnifiedWitnessState} {extra signers : List Nat}
    (hsize : x.head.size < y.head.size)
    (hlen : extra.length = y.head.size - x.head.size)
    (hverify : verifyConsistency x.head.root y.head.root
      extra = true)
    (hcert : quarantinedCertOk x.roster x.threshold
      (unionCulprits x.culprits y.culprits) signers = true) :
    mergeUnified x y extra signers
      = ⟨x.roster, x.threshold, y.head,
          unionCulprits x.culprits y.culprits,
          max x.alarms y.alarms⟩ :=
  stepUnified_observe_extends hsize hlen hverify hcert

/-- Away from a fork, a certificate containing a witness
    named by *either* peer cannot move the gate at all:
    the merge is exactly the merged base. The peer's own
    culprit knowledge blocks its own head. -/
theorem mergeUnified_culprit_cert_inert
    {x y : UnifiedWitnessState} {extra signers : List Nat}
    {w : Nat}
    (hwc : w ∈ x.culprits ∨ w ∈ y.culprits)
    (hws : w ∈ signers)
    (hfork : ¬ (y.head.size = x.head.size
      ∧ y.head.root ≠ x.head.root)) :
    mergeUnified x y extra signers = mergedBase x y :=
  stepUnified_culprit_observe_inert
    (mem_unionCulprits.mpr hwc) hws hfork

/-- Any strictly larger head that gossip adopts was
    cosigned by nobody either peer had named. -/
theorem mergeUnified_adopted_no_culprit
    {x y : UnifiedWitnessState} {extra signers : List Nat}
    (hsize : x.head.size < y.head.size)
    (hacc : (mergeUnified x y extra signers).head = y.head) :
    ∀ w ∈ signers, w ∉ x.culprits ∧ w ∉ y.culprits := by
  intro w hw
  have h := stepUnified_accepted_no_culprit
    (st := mergedBase x y) hsize hacc w hw
  constructor
  · exact fun hxc => h (mem_unionCulprits.mpr (Or.inl hxc))
  · exact fun hyc => h (mem_unionCulprits.mpr (Or.inr hyc))

/-- Away from a fork the merged alarm count is exactly the
    larger counter: adoption and refusal are both silent. -/
theorem mergeUnified_alarms_of_not_fork
    {x y : UnifiedWitnessState} {extra signers : List Nat}
    (hfork : ¬ (y.head.size = x.head.size
      ∧ y.head.root ≠ x.head.root)) :
    (mergeUnified x y extra signers).alarms
      = max x.alarms y.alarms := by
  by_cases hacc : x.head.size < y.head.size
      ∧ extra.length = y.head.size - x.head.size
      ∧ verifyConsistency x.head.root y.head.root
          extra = true
      ∧ quarantinedCertOk x.roster x.threshold
          (unionCulprits x.culprits y.culprits)
          signers = true
  · rw [mergeUnified_adopts hacc.1 hacc.2.1 hacc.2.2.1
      hacc.2.2.2]
  · have h : mergeUnified x y extra signers
        = mergedBase x y := by
      simp [mergeUnified, mergedBase, stepUnified,
        hfork, hacc]
    rw [h]
    rfl

/-- Alarm counts converge under swapping the peers, even
    though head adoption is directional: a fork is a fork
    from both sides. -/
theorem mergeUnified_comm_alarms
    (x y : UnifiedWitnessState) (extra signers : List Nat) :
    (mergeUnified x y extra signers).alarms
      = (mergeUnified y x extra signers).alarms := by
  by_cases hfork : y.head.size = x.head.size
      ∧ y.head.root ≠ x.head.root
  · rw [mergeUnified_fork hfork.1 hfork.2,
      mergeUnified_fork hfork.1.symm
        (fun h => hfork.2 h.symm), Nat.max_comm]
  · have hfork' : ¬ (x.head.size = y.head.size
        ∧ x.head.root ≠ y.head.root) := by
      rintro ⟨hsize, hroot⟩
      exact hfork ⟨hsize.symm, fun h => hroot h.symm⟩
    rw [mergeUnified_alarms_of_not_fork hfork,
      mergeUnified_alarms_of_not_fork hfork', Nat.max_comm]

/-- Culprit sets converge under swapping the peers:
    gossip order does not change who is named. -/
theorem mergeUnified_comm_culprits
    {x y : UnifiedWitnessState} {extra signers : List Nat}
    {w : Nat} :
    w ∈ (mergeUnified x y extra signers).culprits
      ↔ w ∈ (mergeUnified y x extra signers).culprits := by
  rw [mem_mergeUnified_culprits, mem_mergeUnified_culprits]
  exact or_comm

/-- Gossip stabilises: merging the same peer again names
    nobody new. -/
theorem mergeUnified_absorbs_culprits
    {x y : UnifiedWitnessState}
    {extra signers extra' signers' : List Nat} {w : Nat} :
    w ∈ (mergeUnified (mergeUnified x y extra signers) y
          extra' signers').culprits
      ↔ w ∈ (mergeUnified x y extra signers).culprits := by
  rw [mem_mergeUnified_culprits, mem_mergeUnified_culprits]
  constructor
  · rintro (h | h)
    · exact h
    · exact Or.inr h
  · intro h
    exact Or.inl h

/-- Merging a state with itself is the identity exactly,
    whatever proof or certificate rides along. -/
theorem mergeUnified_self (x : UnifiedWitnessState)
    (extra signers : List Nat) :
    mergeUnified x x extra signers = x := by
  cases x with
  | mk roster threshold head culprits alarms =>
      simp only [mergeUnified, mergedBase, unionCulprits_self,
        Nat.max_self]
      exact stepUnified_observe_same

/-- Merged culprits survive all later unified events:
    gossip-then-run never un-names anybody either peer
    had named. -/
theorem mergeUnified_then_run_culprits_mono
    {x y : UnifiedWitnessState} {extra signers : List Nat}
    {evs : List UnifiedWitnessEvent} {w : Nat}
    (hw : w ∈ x.culprits ∨ w ∈ y.culprits) :
    w ∈ (runUnified (mergeUnified x y extra signers)
          evs).culprits :=
  runUnified_culprits_mono _ _ w
    (mem_mergeUnified_culprits.mpr hw)

/-- Concrete instance: roster `[1, 2, 3, 4]`, threshold 2.
    The left peer accepted history `[20, 10]`, named
    culprit 1, alarmed once; the right peer accepted the
    extension `[30, 20, 10]` and named culprit 2. Gossip
    with the genuine proof cosigned by the still-active
    `[3, 4]` adopts the extension with culprits `[1, 2]`;
    the same gossip cosigned by culprit 1 merges the
    culprits but keeps the old head; a fork head
    `[99, 10]` from a peer alarmed five times merges
    culprits, keeps the old head, and alarms at six — all
    checked by `decide`. -/
example :
    mergeUnified
        ⟨[1, 2, 3, 4], 2, treeHeadOf [20, 10], [1], 1⟩
        ⟨[1, 2, 3, 4], 2, treeHeadOf [30, 20, 10], [2], 0⟩
        [30] [3, 4]
      = ⟨[1, 2, 3, 4], 2, treeHeadOf [30, 20, 10], [1, 2],
          1⟩
    ∧ mergeUnified
        ⟨[1, 2, 3, 4], 2, treeHeadOf [20, 10], [1], 1⟩
        ⟨[1, 2, 3, 4], 2, treeHeadOf [30, 20, 10], [2], 0⟩
        [30] [1, 3]
      = ⟨[1, 2, 3, 4], 2, treeHeadOf [20, 10], [1, 2], 1⟩
    ∧ mergeUnified
        ⟨[1, 2, 3, 4], 2, treeHeadOf [20, 10], [1], 1⟩
        ⟨[1, 2, 3, 4], 2, treeHeadOf [99, 10], [2], 5⟩
        [] [3, 4]
      = ⟨[1, 2, 3, 4], 2, treeHeadOf [20, 10], [1, 2], 6⟩ := by
  decide
