import CosignGate

/-! Phase 75: Quorum intersection — two quorums must overlap.

Phase 74 proved the cosign acceptance rule (proved extension
*and* a distinct on-roster quorum, or the checkpoint does not
land) and explicitly left one property unclaimed: that two
quorums must overlap, and how many roster witnesses may be
Byzantine before that stops protecting a client. Phase 75
proves exactly that, quantitatively.

The counting core is `nodup_subset_length_le`: a duplicate-free
list whose elements all lie in another list is no longer than
that list (the second list need not itself be duplicate-free).
Splitting one certificate into the signers the other also has
(`commonSigners`) and the signers it does not, the second part
together with the whole other certificate is duplicate-free and
lies in the roster, which gives the sharp bound
`certs_common_length`:

  roster.length + (commonSigners a b).length
    ≥ a.length + b.length.

So whenever the threshold is a strict majority of the roster
(`roster.length < 2 * k`), any two valid certificates share a
signer (`certs_intersect_of_majority`); the textbook choice
`k = roster.length / 2 + 1` always qualifies
(`majority_threshold_intersects`). One step further, the
overlap is large enough to contain an honest signer even when
some witnesses are Byzantine: if `bad` lists the compromised
witnesses and `bad.length + roster.length < 2 * k` — the
classic `k > (n + f) / 2` condition — then some signer common
to both certificates is not in `bad`
(`certs_honest_common`). Applied to the gate itself, two
checkpoints accepted by `stepCosign` from the same roster and
majority threshold were cosigned by a common witness
(`accepted_cosigns_intersect`): split-view acceptance by two
disjoint quorums is impossible, so a fork accepted somewhere
and an honest extension accepted elsewhere must share a signer
who attested to both — that signer is the equivocation
evidence Phase 73's alarm is about.

The bound is sharp, not an artefact of the proof: at exactly
half (`roster = [1, 2, 3, 4]`, `k = 2`) the certificates
`[1, 2]` and `[3, 4]` are both valid and disjoint, checked by
`decide` below.

Honest scope: this is the counting theorem. It says a common
signer id exists (and, under the `bad` bound, a common signer
outside the compromised list); it does not prove that signer
behaved honestly, that signatures bind ids to checkpoints, or
that gossip ever delivers both checkpoints to one client —
those remain the TCB items named in Phase 74. Choosing `k`
and bounding `bad` in a real deployment is still a deployment
decision; what is now proved is exactly what that choice buys.
-/

/-- Counting core: a duplicate-free list contained in another
    list is no longer than it. The containing list need not be
    duplicate-free. -/
theorem nodup_subset_length_le {a l : List Nat}
    (ha : a.Nodup) (hsub : ∀ x ∈ a, x ∈ l) :
    a.length ≤ l.length := by
  induction a generalizing l with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at ha
      have hx : x ∈ l := hsub x (by simp)
      have hsub' : ∀ y ∈ xs, y ∈ l.erase x := by
        intro y hy
        have hyne : y ≠ x := by
          intro h
          exact ha.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hyne).mpr
          (hsub y (List.mem_cons_of_mem x hy))
      have h := ih ha.2 hsub'
      rw [List.length_erase_of_mem hx] at h
      have hpos : 0 < l.length := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega

/-- Appending two duplicate-free lists with no element in
    common stays duplicate-free. -/
theorem nodup_append_of_disjoint {a b : List Nat}
    (ha : a.Nodup) (hb : b.Nodup)
    (hdis : ∀ x ∈ a, x ∉ b) : (a ++ b).Nodup := by
  induction a with
  | nil => simpa using hb
  | cons x xs ih =>
      rw [List.nodup_cons] at ha
      have ih' := ih ha.2 (fun y hy => hdis y
        (List.mem_cons_of_mem x hy))
      rw [List.cons_append, List.nodup_cons]
      refine ⟨?_, ih'⟩
      simp only [List.mem_append]
      rintro (h | h)
      · exact ha.1 h
      · exact hdis x (by simp) h

/-- Filtering a duplicate-free list stays duplicate-free. -/
theorem nodup_filter_of_nodup {a : List Nat}
    (p : Nat -> Bool) (ha : a.Nodup) :
    (a.filter p).Nodup := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at ha
      by_cases hp : p x = true
      · rw [List.filter_cons_of_pos hp, List.nodup_cons]
        refine ⟨?_, ih ha.2⟩
        intro h
        exact ha.1 ((List.mem_filter.mp h).1)
      · rw [List.filter_cons_of_neg hp]
        exact ih ha.2

/-- A list splits into the elements passing a test and the
    elements failing it, lengths adding up exactly. -/
theorem length_filter_partition (a : List Nat)
    (p : Nat -> Bool) :
    (a.filter p).length
        + (a.filter (fun x => !p x)).length
      = a.length := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      by_cases hp : p x = true
      · rw [List.filter_cons_of_pos hp,
          List.filter_cons_of_neg (by simp [hp])]
        simp only [List.length_cons]
        omega
      · have hp' : p x = false := by
          cases h : p x with
          | false => rfl
          | true => exact absurd h hp
        rw [List.filter_cons_of_neg hp,
          List.filter_cons_of_pos (by simp [hp'])]
        simp only [List.length_cons]
        omega

/-- The signers two certificates have in common, in the first
    certificate's order. -/
def commonSigners (a b : List Nat) : List Nat :=
  a.filter (fun w => b.contains w)

/-- Membership in `commonSigners` is membership in both. -/
theorem mem_commonSigners {a b : List Nat} {w : Nat} :
    w ∈ commonSigners a b ↔ w ∈ a ∧ w ∈ b := by
  simp [commonSigners]

/-- The common signers of a valid certificate are
    duplicate-free. -/
theorem nodup_commonSigners {a b : List Nat}
    (ha : a.Nodup) : (commonSigners a b).Nodup :=
  nodup_filter_of_nodup _ ha

/-- Sharp quantitative intersection bound: roster size plus
    the number of common signers is at least the two
    certificate sizes added together. -/
theorem certs_common_length {roster a b : List Nat} {k : Nat}
    (ha : certOk roster k a = true)
    (hb : certOk roster k b = true) :
    a.length + b.length
      ≤ roster.length + (commonSigners a b).length := by
  have hpart : (commonSigners a b).length
        + (a.filter (fun w => !(b.contains w))).length
      = a.length :=
    length_filter_partition a (fun w => b.contains w)
  have hnodup :
      ((a.filter (fun w => !(b.contains w))) ++ b).Nodup := by
    apply nodup_append_of_disjoint
    · exact nodup_filter_of_nodup _ (certOk_nodup ha)
    · exact certOk_nodup hb
    · intro x hx hxb
      have hxp : (!(b.contains x)) = true :=
        (List.mem_filter.mp hx).2
      simp at hxp
      exact hxp hxb
  have hsub : ∀ x ∈ (a.filter (fun w => !(b.contains w))) ++ b,
      x ∈ roster := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with h | h
    · exact certOk_roster ha x ((List.mem_filter.mp h).1)
    · exact certOk_roster hb x h
  have hle := nodup_subset_length_le hnodup hsub
  rw [List.length_append] at hle
  omega

/-- Majority threshold: any two valid certificates share a
    signer. Split-view acceptance by disjoint quorums is
    impossible. -/
theorem certs_intersect_of_majority
    {roster a b : List Nat} {k : Nat}
    (ha : certOk roster k a = true)
    (hb : certOk roster k b = true)
    (hmaj : roster.length < 2 * k) :
    ∃ w, w ∈ a ∧ w ∈ b := by
  have hbound := certs_common_length ha hb
  have hla := certOk_length ha
  have hlb := certOk_length hb
  have hpos : 0 < (commonSigners a b).length := by omega
  cases hc : commonSigners a b with
  | nil => simp [hc] at hpos
  | cons w rest =>
      have hw : w ∈ commonSigners a b := by
        rw [hc]; simp
      exact ⟨w, mem_commonSigners.mp hw⟩

/-- The textbook majority choice `k = n / 2 + 1` always
    satisfies the strict-majority condition, so any two
    certificates at that threshold intersect. -/
theorem majority_threshold_intersects
    {roster a b : List Nat}
    (ha : certOk roster (roster.length / 2 + 1) a = true)
    (hb : certOk roster (roster.length / 2 + 1) b = true) :
    ∃ w, w ∈ a ∧ w ∈ b := by
  apply certs_intersect_of_majority ha hb
  omega

/-- Byzantine version: if the compromised witnesses `bad`
    satisfy `bad.length + roster.length < 2 * k` (the classic
    `k > (n + f) / 2`), some signer common to both
    certificates is not compromised. -/
theorem certs_honest_common
    {roster a b bad : List Nat} {k : Nat}
    (ha : certOk roster k a = true)
    (hb : certOk roster k b = true)
    (hbad : bad.length + roster.length < 2 * k) :
    ∃ w, w ∈ a ∧ w ∈ b ∧ w ∉ bad := by
  refine Classical.byContradiction ?_
  intro hcon
  have hsub : ∀ w ∈ commonSigners a b, w ∈ bad := by
    intro w hw
    have hw' := mem_commonSigners.mp hw
    refine Classical.byContradiction ?_
    intro hwbad
    exact hcon ⟨w, hw'.1, hw'.2, hwbad⟩
  have hle := nodup_subset_length_le
    (nodup_commonSigners (certOk_nodup ha)) hsub
  have hbound := certs_common_length ha hb
  have hla := certOk_length ha
  have hlb := certOk_length hb
  omega

/-- Gate-level consequence: two checkpoints accepted by
    `stepCosign` from the same roster at a majority threshold
    were cosigned by a common witness. -/
theorem accepted_cosigns_intersect
    {st₁ st₂ : CosignState}
    {claimed₁ claimed₂ : TreeHead}
    {extra₁ extra₂ signers₁ signers₂ : List Nat}
    (hroster : st₁.roster = st₂.roster)
    (hthresh : st₁.threshold = st₂.threshold)
    (hmaj : st₁.roster.length < 2 * st₁.threshold)
    (hsize₁ : st₁.head.size < claimed₁.size)
    (hacc₁ : (stepCosign st₁
      (.observe claimed₁ extra₁ signers₁)).head = claimed₁)
    (hsize₂ : st₂.head.size < claimed₂.size)
    (hacc₂ : (stepCosign st₂
      (.observe claimed₂ extra₂ signers₂)).head = claimed₂) :
    ∃ w, w ∈ signers₁ ∧ w ∈ signers₂ := by
  have hcert₁ := stepCosign_accepted_quorum hsize₁ hacc₁
  have hcert₂ := stepCosign_accepted_quorum hsize₂ hacc₂
  rw [← hroster, ← hthresh] at hcert₂
  exact certs_intersect_of_majority hcert₁ hcert₂ hmaj

/-- Sharpness: at exactly half the roster, disjoint valid
    certificates exist — the strict-majority condition cannot
    be weakened. -/
example :
    certOk [1, 2, 3, 4] 2 [1, 2] = true
      ∧ certOk [1, 2, 3, 4] 2 [3, 4] = true
      ∧ commonSigners [1, 2] [3, 4] = [] := by
  decide

/-- Concrete majority instance: roster `[1, 2, 3]`, threshold
    2, certificates `[1, 3]` and `[2, 3]` share exactly the
    signer 3, and the quantitative bound is tight here
    (2 + 2 = 3 + 1). -/
example :
    certOk [1, 2, 3] 2 [1, 3] = true
      ∧ certOk [1, 2, 3] 2 [2, 3] = true
      ∧ commonSigners [1, 3] [2, 3] = [3] := by
  decide
