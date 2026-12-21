import RosterForkGate

/-! Phase 87: Multi-fork gate — three-way same-epoch
roster forks converge regardless of gossip order.

Phase 86 resolved a fork between two peers and said
honestly that three-way forks converge only pairwise,
not by a single proved round. Phase 87 proves the
three-way statement: when three peers rotated from the
same previous roster at the same epoch to three
canonically distinct proposals, and each sequential
merge is judged a genuine fork at the moment it happens
(so culprits learned along the way are already merged
into the re-judgement), resolving in either order —
first peer B then peer C, or first peer C then peer B —
ends at exactly the same roster, threshold, epoch,
previous roster and adopted proposal: the canonical
minimum of the three proposals. Arrival order does not
decide; the fixed public order does.

The mathematical core Phase 86 did not need is that the
canonical order is transitive (`lexLt_trans`,
`keyLt_trans`): without it a cycle `p < q < r < p` would
make the winner depend on which pair merged first.
With transitivity, `winner2` (the pairwise winner a
genuine Phase 86 merge installs) is commutative and
associative on canonically distinct proposals, so the
three-way winner `winner3` is order-independent, is one
of the three proposals, and no proposal is canonically
below it.

Honest scope: as in Phases 82/85/86, approver/roster ids
are modelled ids — signature binding, Sybil resistance
of new roster ids, gossip delivery and real-digest
collision resistance remain TCB/deployment items. The
theorem covers three peers whose sequential merges are
each genuine forks when judged (a merge that stops
being genuine because gossip named a new culprit is
inert by Phase 86, which is the safe outcome, not
convergence); a peer that never receives the gossip
keeps its roster, and forks among more than three peers
are covered only insofar as they reduce to such genuine
sequential merges. Certificate existence is not
liveness.
-/

/-- The lexicographic roster order is transitive: no
    cycle of rosters each below the next. -/
theorem lexLt_trans {l₁ l₂ l₃ : List Nat}
    (h₁ : lexLt l₁ l₂ = true)
    (h₂ : lexLt l₂ l₃ = true) :
    lexLt l₁ l₃ = true := by
  induction l₁ generalizing l₂ l₃ with
  | nil =>
      cases l₃ with
      | nil =>
          cases l₂ with
          | nil => simp [lexLt] at h₂
          | cons b bs => simp [lexLt] at h₂
      | cons c cs => rfl
  | cons a as ih =>
      cases l₂ with
      | nil => simp [lexLt] at h₁
      | cons b bs =>
          cases l₃ with
          | nil => simp [lexLt] at h₂
          | cons c cs =>
              by_cases hab : a < b
              · by_cases hbc : b < c
                · simp [lexLt, show a < c by omega]
                · by_cases hcb : c < b
                  · simp [lexLt, hbc, hcb] at h₂
                  · have : b = c := by omega
                    subst this
                    simp [lexLt, hab]
              · by_cases hba : b < a
                · simp [lexLt, hab, hba] at h₁
                · have heq : a = b := by omega
                  subst heq
                  by_cases hac : a < c
                  · simp [lexLt, hac]
                  · by_cases hca : c < a
                    · simp [lexLt, hac, hca] at h₂
                    · have heq2 : a = c := by omega
                      subst heq2
                      simp only [lexLt, hab, ite_false] at h₁ h₂ ⊢
                      exact ih h₁ h₂

/-- The canonical proposal order is transitive. -/
theorem keyLt_trans {p q r : RecoveryProposal}
    (h₁ : keyLt p q = true)
    (h₂ : keyLt q r = true) :
    keyLt p r = true := by
  simp only [keyLt, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h₁ h₂ ⊢
  rcases h₁ with h₁ | ⟨h₁r, h₁t⟩ <;>
    rcases h₂ with h₂ | ⟨h₂r, h₂t⟩
  · exact Or.inl (lexLt_trans h₁ h₂)
  · exact Or.inl (by rw [← h₂r]; exact h₁)
  · exact Or.inl (by rw [h₁r]; exact h₂)
  · exact Or.inr ⟨h₁r.trans h₂r, by omega⟩

/-- The canonical order never runs both ways. -/
theorem not_keyLt_of_keyLt {p q : RecoveryProposal}
    (h : keyLt p q = true) : ¬ keyLt q p = true := by
  intro h2
  rw [keyLt_not_both h] at h2
  exact Bool.noConfusion h2

/-- Two proposals are canonically distinct when they do
    not install the same roster and threshold. -/
def KeyDistinct (p q : RecoveryProposal) : Prop :=
  ¬ (p.newRoster = q.newRoster
    ∧ p.newThreshold = q.newThreshold)

/-- Canonical distinctness is symmetric. -/
theorem KeyDistinct.symm {p q : RecoveryProposal}
    (h : KeyDistinct p q) : KeyDistinct q p :=
  fun hbad => h ⟨hbad.1.symm, hbad.2.symm⟩

/-- Canonically distinct proposals are ordered one way
    or the other: no ties. -/
theorem keyLt_or_keyLt_of_distinct
    {p q : RecoveryProposal} (h : KeyDistinct p q) :
    keyLt p q = true ∨ keyLt q p = true := by
  rcases keyLt_trichotomy p q with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd h1 h
  · exact Or.inr h1

/-- The pairwise canonical winner: exactly the proposal
    a genuine Phase 86 merge installs. -/
def winner2 (p q : RecoveryProposal) : RecoveryProposal :=
  if keyLt q p = true then q else p

/-- The pairwise winner is one of the two proposals. -/
theorem winner2_mem (p q : RecoveryProposal) :
    winner2 p q = p ∨ winner2 p q = q := by
  unfold winner2
  by_cases h : keyLt q p = true
  · simp [h]
  · simp [h]

/-- No proposal is canonically below the pairwise
    winner of itself and another proposal. -/
theorem not_keyLt_winner2_left (p q : RecoveryProposal) :
    ¬ keyLt p (winner2 p q) = true := by
  by_cases h : keyLt q p = true
  · have hw : winner2 p q = q := by simp [winner2, h]
    rw [hw]
    exact not_keyLt_of_keyLt h
  · have hw : winner2 p q = p := by simp [winner2, h]
    rw [hw, keyLt_irrefl]
    exact Bool.noConfusion

/-- Likewise for the right-hand proposal. -/
theorem not_keyLt_winner2_right (p q : RecoveryProposal) :
    ¬ keyLt q (winner2 p q) = true := by
  by_cases h : keyLt q p = true
  · have hw : winner2 p q = q := by simp [winner2, h]
    rw [hw, keyLt_irrefl]
    exact Bool.noConfusion
  · have hw : winner2 p q = p := by simp [winner2, h]
    rw [hw]
    exact h

/-- If the pairwise winner is the right proposal, it
    either beat the left one or is the left one. -/
theorem winner2_eq_right_cases {p q : RecoveryProposal}
    (h : winner2 p q = q) :
    keyLt q p = true ∨ q = p := by
  by_cases hk : keyLt q p = true
  · exact Or.inl hk
  · right
    have hw : winner2 p q = p := by simp [winner2, hk]
    rw [hw] at h
    exact h.symm

/-- On canonically distinct proposals the pairwise
    winner does not depend on which peer is local. -/
theorem winner2_comm {p q : RecoveryProposal}
    (h : KeyDistinct p q) :
    winner2 p q = winner2 q p := by
  rcases keyLt_or_keyLt_of_distinct h with h1 | h1
  · simp [winner2, h1, not_keyLt_of_keyLt h1]
  · simp [winner2, h1, not_keyLt_of_keyLt h1]

/-- On pairwise canonically distinct proposals the
    pairwise winner is associative: grouping the merges
    differently cannot change the winner. This is where
    transitivity is load-bearing. -/
theorem winner2_assoc {p q r : RecoveryProposal}
    (hpq : KeyDistinct p q) (hpr : KeyDistinct p r)
    (hqr : KeyDistinct q r) :
    winner2 (winner2 p q) r = winner2 p (winner2 q r) := by
  rcases keyLt_or_keyLt_of_distinct hpq with hpq' | hpq' <;>
    rcases keyLt_or_keyLt_of_distinct hpr with hpr' | hpr' <;>
    rcases keyLt_or_keyLt_of_distinct hqr with hqr' | hqr'
  · -- p < q, p < r, q < r : winner p
    have h1 : ¬ keyLt q p = true := not_keyLt_of_keyLt hpq'
    have h2 : ¬ keyLt r p = true := not_keyLt_of_keyLt hpr'
    have h3 : ¬ keyLt r q = true := not_keyLt_of_keyLt hqr'
    simp [winner2, h1, h2, h3]
  · -- p < q, p < r, r < q : winner p
    have h1 : ¬ keyLt q p = true := not_keyLt_of_keyLt hpq'
    have h2 : ¬ keyLt r p = true := not_keyLt_of_keyLt hpr'
    simp [winner2, h1, h2, hqr']
  · -- p < q, r < p, q < r : cycle, impossible
    exact absurd (keyLt_trans hpr' hpq')
      (not_keyLt_of_keyLt hqr')
  · -- p < q, r < p, r < q : winner r
    have h1 : ¬ keyLt q p = true := not_keyLt_of_keyLt hpq'
    simp [winner2, h1, hpr', hqr']
  · -- q < p, p < r, q < r : winner q
    have h2 : ¬ keyLt r q = true := not_keyLt_of_keyLt hqr'
    simp [winner2, hpq', h2]
  · -- q < p, p < r, r < q : cycle, impossible
    exact absurd (keyLt_trans hpq' hpr')
      (not_keyLt_of_keyLt hqr')
  · -- q < p, r < p, q < r : winner q
    have h2 : ¬ keyLt r q = true := not_keyLt_of_keyLt hqr'
    simp [winner2, hpq', h2]
  · -- q < p, r < p, r < q : winner r
    simp [winner2, hpq', hpr', hqr']

/-- The three-way canonical winner. -/
def winner3 (p q r : RecoveryProposal) : RecoveryProposal :=
  winner2 (winner2 p q) r

/-- The three-way winner is one of the three proposals. -/
theorem winner3_mem (p q r : RecoveryProposal) :
    winner3 p q r = p ∨ winner3 p q r = q
      ∨ winner3 p q r = r := by
  unfold winner3
  rcases winner2_mem (winner2 p q) r with h | h
  · rcases winner2_mem p q with h2 | h2
    · exact Or.inl (h.trans h2)
    · exact Or.inr (Or.inl (h.trans h2))
  · exact Or.inr (Or.inr h)

/-- No proposal is canonically below the three-way
    winner. -/
theorem not_keyLt_winner3 (p q r s : RecoveryProposal)
    (hs : s = p ∨ s = q ∨ s = r) :
    ¬ keyLt s (winner3 p q r) = true := by
  intro h
  unfold winner3 at h
  rcases hs with rfl | rfl | rfl
  · rcases winner2_mem (winner2 s q) r with hw | hw
    · rw [hw] at h
      exact not_keyLt_winner2_left s q h
    · rw [hw] at h
      rcases winner2_eq_right_cases hw with hk | hk
      · rcases winner2_mem s q with hw2 | hw2
        · rw [hw2] at hk
          exact not_keyLt_of_keyLt h hk
        · rw [hw2] at hk
          have hpq_lt : keyLt s q = true :=
            keyLt_trans h hk
          rcases winner2_eq_right_cases hw2 with hk2 | hk2
          · exact not_keyLt_of_keyLt hpq_lt hk2
          · rw [hk2, keyLt_irrefl] at hpq_lt
            exact Bool.noConfusion hpq_lt
      · rw [hk] at h
        exact not_keyLt_winner2_left s q h
  · rcases winner2_mem (winner2 p s) r with hw | hw
    · rw [hw] at h
      exact not_keyLt_winner2_right p s h
    · rw [hw] at h
      rcases winner2_eq_right_cases hw with hk | hk
      · rcases winner2_mem p s with hw2 | hw2
        · rw [hw2] at hk
          have hqp_lt : keyLt s p = true :=
            keyLt_trans h hk
          have hw3 : winner2 p s = s := by
            simp [winner2, hqp_lt]
          have hsp : s = p := by rw [← hw3, hw2]
          subst hsp
          exact not_keyLt_of_keyLt h hk
        · rw [hw2] at hk
          exact not_keyLt_of_keyLt h hk
      · rw [hk] at h
        exact not_keyLt_winner2_right p s h
  · exact not_keyLt_winner2_right (winner2 p q) s h

/-- A genuine Phase 86 merge installs exactly the
    pairwise canonical winner: roster, threshold, epoch,
    previous roster and adopted proposal. -/
theorem mergeFork_installs_winner2
    {x y : RosterForkState} {p q : RecoveryProposal}
    {extra signers : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hcond : forkConditions x y p q = true) :
    (mergeFork x y extra signers).base.roster
        = (winner2 p q).newRoster
      ∧ (mergeFork x y extra signers).base.threshold
          = (winner2 p q).newThreshold
      ∧ (mergeFork x y extra signers).epoch = x.epoch
      ∧ (mergeFork x y extra signers).prevRoster
          = x.prevRoster
      ∧ (mergeFork x y extra signers).adopted
          = some (winner2 p q) := by
  obtain ⟨-, -, hproster, hpthr, -, -, -, -, -⟩ :=
    forkConditions_iff.mp hcond
  by_cases hkey : keyLt q p = true
  · obtain ⟨hr, ht, he, ha⟩ :=
      mergeFork_switch_installs hx hy hcond hkey
    have hw : winner2 p q = q := by simp [winner2, hkey]
    rw [hw]
    refine ⟨hr, ht, he, ?_, ha⟩
    rw [mergeFork_switch hx hy hcond hkey]
  · have hkeyf : keyLt q p = false := by
      cases h : keyLt q p with
      | false => rfl
      | true => exact absurd h hkey
    obtain ⟨hr, ht, he, ha⟩ :=
      mergeFork_keep_installs hx hy hcond hkeyf
    have hw : winner2 p q = p := by simp [winner2, hkey]
    rw [hw, hr, ht, hproster, hpthr]
    refine ⟨rfl, rfl, he, ?_, ha⟩
    rw [mergeFork_keep hx hy hcond hkeyf]

/-- Resolve a three-way fork sequentially: merge peer B,
    then merge peer C into the result. -/
def mergeFork3 (x y z : RosterForkState)
    (e₁ : List Nat) (s₁ : List Nat)
    (e₂ : List Nat) (s₂ : List Nat) : RosterForkState :=
  mergeFork (mergeFork x y e₁ s₁) z e₂ s₂

/-- Headline: three-way convergence independent of
    gossip order. Three peers with canonically distinct
    adopted proposals, each sequential merge judged a
    genuine fork when it happens, end at the same
    roster, threshold, epoch, previous roster and adopted
    proposal — the three-way canonical winner — whether
    B or C is merged first. Culprits are the union of
    all three peers' in the order merged. -/
theorem mergeFork3_order_independent
    {x y z : RosterForkState}
    {p q r : RecoveryProposal}
    {e₁ s₁ e₂ s₂ e₃ s₃ e₄ s₄ : List Nat}
    (hx : x.adopted = some p) (hy : y.adopted = some q)
    (hz : z.adopted = some r)
    (hpq : KeyDistinct p q) (hpr : KeyDistinct p r)
    (hqr : KeyDistinct q r)
    (hxy : forkConditions x y p q = true)
    (hxyz : forkConditions (mergeFork x y e₁ s₁) z
      (winner2 p q) r = true)
    (hxz : forkConditions x z p r = true)
    (hxzy : forkConditions (mergeFork x z e₃ s₃) y
      (winner2 p r) q = true) :
    (mergeFork3 x y z e₁ s₁ e₂ s₂).base.roster
        = (winner3 p q r).newRoster
      ∧ (mergeFork3 x y z e₁ s₁ e₂ s₂).base.threshold
          = (winner3 p q r).newThreshold
      ∧ (mergeFork3 x y z e₁ s₁ e₂ s₂).epoch = x.epoch
      ∧ (mergeFork3 x y z e₁ s₁ e₂ s₂).prevRoster
          = x.prevRoster
      ∧ (mergeFork3 x y z e₁ s₁ e₂ s₂).adopted
          = some (winner3 p q r)
      ∧ (mergeFork3 x z y e₃ s₃ e₄ s₄).base.roster
          = (winner3 p q r).newRoster
      ∧ (mergeFork3 x z y e₃ s₃ e₄ s₄).base.threshold
          = (winner3 p q r).newThreshold
      ∧ (mergeFork3 x z y e₃ s₃ e₄ s₄).epoch = x.epoch
      ∧ (mergeFork3 x z y e₃ s₃ e₄ s₄).prevRoster
          = x.prevRoster
      ∧ (mergeFork3 x z y e₃ s₃ e₄ s₄).adopted
          = some (winner3 p q r)
      ∧ (mergeFork3 x y z e₁ s₁ e₂ s₂).base.culprits
          = unionCulprits
              (unionCulprits x.base.culprits y.base.culprits)
              z.base.culprits
      ∧ (mergeFork3 x z y e₃ s₃ e₄ s₄).base.culprits
          = unionCulprits
              (unionCulprits x.base.culprits z.base.culprits)
              y.base.culprits := by
  obtain ⟨-, -, -, -, hadopt_xy⟩ :=
    mergeFork_installs_winner2 hx hy hxy
  obtain ⟨-, -, -, -, hadopt_xz⟩ :=
    mergeFork_installs_winner2 hx hz hxz
  obtain ⟨hr1, ht1, he1, hp1, ha1⟩ :=
    mergeFork_installs_winner2 hadopt_xy hz hxyz
  obtain ⟨hr2, ht2, he2, hp2, ha2⟩ :=
    mergeFork_installs_winner2 hadopt_xz hy hxzy
  obtain ⟨-, -, hexy, hpxy, -⟩ :=
    mergeFork_installs_winner2 hx hy hxy
  obtain ⟨-, -, hexz, hpxz, -⟩ :=
    mergeFork_installs_winner2 hx hz hxz
  have hwin : winner2 (winner2 p r) q = winner3 p q r := by
    have hdist : KeyDistinct (winner2 p r) q := by
      rcases winner2_mem p r with h | h
      · rw [h]; exact hpq
      · rw [h]; exact hqr.symm
    calc winner2 (winner2 p r) q
        = winner2 q (winner2 p r) := winner2_comm hdist
      _ = winner2 (winner2 q p) r :=
          (winner2_assoc hpq.symm hqr hpr).symm
      _ = winner2 (winner2 p q) r := by
          rw [winner2_comm hpq.symm]
      _ = winner3 p q r := rfl
  refine ⟨hr1, ht1, he1.trans hexy, hp1.trans hpxy, ha1,
    ?_, ?_, he2.trans hexz, hp2.trans hpxz, ?_, ?_, ?_⟩
  · exact hr2.trans (by rw [hwin])
  · exact ht2.trans (by rw [hwin])
  · exact ha2.trans (by rw [hwin])
  · show (mergeFork (mergeFork x y e₁ s₁) z e₂ s₂).base.culprits
        = _
    rw [mergeFork_culprits, mergeFork_culprits]
  · show (mergeFork (mergeFork x z e₃ s₃) y e₄ s₄).base.culprits
        = _
    rw [mergeFork_culprits, mergeFork_culprits]

/-- Concrete instance: three peers rotated from
    `[1, 2, 3, 4]` (culprits `[1, 2]`, approvers `[3, 4]`)
    at epoch 1 to `[3, 4, 5, 8]`, `[3, 4, 5, 7]` and
    `[3, 4, 5, 6]`, all threshold 3. Merging the
    `[3, 4, 5, 7]` peer first or the `[3, 4, 5, 6]` peer
    first both end on `[3, 4, 5, 6]` at epoch 1 with the
    same adopted proposal. Checked by `decide`. -/
example :
    mergeFork3
        ⟨⟨[3, 4, 5, 8], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 8], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 7], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 7], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        [] [] [] []
      = ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 4⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
    ∧ mergeFork3
        ⟨⟨[3, 4, 5, 8], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 8], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩
        ⟨⟨[3, 4, 5, 7], 3, treeHeadOf [20, 10], [1, 2], 2⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 7], 3, [3, 4]⟩⟩
        [] [] [] []
      = ⟨⟨[3, 4, 5, 6], 3, treeHeadOf [20, 10], [1, 2], 4⟩,
          1, [1, 2, 3, 4], some ⟨[3, 4, 5, 6], 3, [3, 4]⟩⟩ := by
  decide
