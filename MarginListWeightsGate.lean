import MarginWeightsGate

/-! Phase 206: Margin list-weights gate — weighting
any number of runs still only interpolates.

Phase 205 trapped two-sided weights on two runs. A
reporter could still weight a whole list of runs —
ten copies of the cheap run, one of each expensive
one, across as many runs as they like — hoping sheer
numbers quote past every component. Phase 206 proves
the list version. `weightedListPool` pools a list of
`(weight, run)` pairs. If every listed run passes the
checker at `m`, the weighted list pool passes too
(`marginFactorCheck_weightedListPool_of_all`), and
conversely a passing nonempty positively weighted
list pool means some listed run already passed
(`marginFactorCheck_weightedListPool_imp_exists`):
no list of weights manufactures a pass no component
had. Hence the pooled exact margin is at most any
bound every component respects
(`exactMargin_weightedListPool_le_of_all_le`) and at
least any floor every component clears
(`exactMargin_le_weightedListPool_of_all_ge`) — it is
trapped inside the component range however long the
list. Multiplying every weight by a common positive
factor changes nothing
(`exactMargin_weightedListPool_common_scale`): only
weight ratios matter. Two entries are exactly Phase
205 (`exactMargin_weightedListPool_pair`), and a
zero-weight entry is inert
(`exactMargin_weightedListPool_zero_head`) — which is
precisely why zero weights are subsetting in disguise
(Phase 203) and must be declared, never silent.
Concretely, weights `(10, 1, 1)` on margin-7, margin-3
and margin-1 runs quote margin 6, while `(1, 1, 10)`
quotes margin 1 (`marginListWeights_concrete`).

Honest scope: bookkeeping over score records, as in
Phases 190-205. This does not stop anyone weighting a
report; it proves every positively weighted list
margin is trapped inside the component range, so
weights must be declared and a complete trial list
remains required before any weighted quote means
anything. Same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline rather than
a strawman, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic, not
a frontier LLM, no trial of this shape has been run
against one, and no lower-cost, margin, or superiority
claim is made. -/

/-- The empty record: no accepted, no spent. -/
def zeroBenchScore : BenchScore := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Weight a whole list of runs: pool each run counted
    its declared number of times over. -/
def weightedListPool : List (Nat × BenchScore) → BenchScore
  | [] => zeroBenchScore
  | (k, a) :: rest =>
      poolScore (scaleScore k a) (weightedListPool rest)

/-- The empty list pools to the empty record, whose
    checker pass is vacuous — a nonempty list and
    positive spend are required before any quote. -/
theorem weightedListPool_nil_columns :
    (weightedListPool []).accepted = 0
      ∧ (weightedListPool []).spent = 0 :=
  ⟨rfl, rfl⟩

/-- The head columns add onto the rest. -/
theorem weightedListPool_cons_columns
    (k : Nat) (a : BenchScore)
    (rest : List (Nat × BenchScore)) :
    (weightedListPool ((k, a) :: rest)).accepted
        = k * a.accepted + (weightedListPool rest).accepted
      ∧ (weightedListPool ((k, a) :: rest)).spent
        = k * a.spent + (weightedListPool rest).spent :=
  ⟨rfl, rfl⟩

/-- A nonempty positively weighted list of runs with
    positive spend pools to positive spend: the pool
    is a real record, not the vacuous empty one. -/
theorem weightedListPool_spent_pos
    {l : List (Nat × BenchScore)} (hl : l ≠ [])
    (hw : ∀ p ∈ l, 0 < p.1)
    (hs : ∀ p ∈ l, 0 < p.2.spent) :
    0 < (weightedListPool l).spent := by
  cases l with
  | nil => exact absurd rfl hl
  | cons p rest =>
    obtain ⟨k, a⟩ := p
    have hk : 0 < k := hw (k, a) (List.mem_cons_self)
    have ha : 0 < a.spent :=
      hs (k, a) (List.mem_cons_self)
    show 0 < k * a.spent + (weightedListPool rest).spent
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hk ha)
      (Nat.le_add_right _ _)

/-- If every listed run passes the checker at `m`, the
    weighted list pool passes too, whatever the
    weights: weighting cannot lose a unanimous pass. -/
theorem marginFactorCheck_weightedListPool_of_all
    {m : Nat} {c : BenchScore}
    (l : List (Nat × BenchScore))
    (hall : ∀ p ∈ l, marginFactorCheck m p.2 c = true) :
    marginFactorCheck m (weightedListPool l) c = true := by
  induction l with
  | nil =>
    simp [weightedListPool, zeroBenchScore, marginFactorCheck]
  | cons p rest ih =>
    obtain ⟨k, a⟩ := p
    apply marginFactorCheck_pool_of_both
    · cases k with
      | zero =>
        simp [scaleScore, marginFactorCheck]
      | succ k =>
        rw [marginFactorCheck_scale_left (Nat.succ_pos k)]
        exact hall (k + 1, a) (List.mem_cons_self)
    · exact ih (fun q hq =>
        hall q (List.mem_cons_of_mem _ hq))

/-- If a nonempty positively weighted list pool passes
    at `m`, some listed run already passed it: no list
    of weights manufactures a pass no component had. -/
theorem marginFactorCheck_weightedListPool_imp_exists
    {m : Nat} {c : BenchScore}
    {l : List (Nat × BenchScore)} (hl : l ≠ [])
    (hw : ∀ p ∈ l, 0 < p.1)
    (h : marginFactorCheck m (weightedListPool l) c
        = true) :
    ∃ p ∈ l, marginFactorCheck m p.2 c = true := by
  induction l with
  | nil => exact absurd rfl hl
  | cons p rest ih =>
    obtain ⟨k, a⟩ := p
    have hk : 0 < k := hw (k, a) (List.mem_cons_self)
    cases rest with
    | nil =>
      refine ⟨(k, a), List.mem_cons_self, ?_⟩
      have h' : marginFactorCheck m (scaleScore k a) c
          = true := by
        have hcol : marginFactorCheck m
            (weightedListPool [(k, a)]) c
            = marginFactorCheck m (scaleScore k a) c := by
          rfl
        rwa [hcol] at h
      rwa [marginFactorCheck_scale_left hk] at h'
    | cons q rest' =>
      rcases marginFactorCheck_pool_imp h with h' | h'
      · refine ⟨(k, a), List.mem_cons_self, ?_⟩
        rwa [marginFactorCheck_scale_left hk] at h'
      · obtain ⟨r, hr, hpass⟩ := ih (by simp)
          (fun s hs => hw s (List.mem_cons_of_mem _ hs)) h'
        exact ⟨r, List.mem_cons_of_mem _ hr, hpass⟩

/-- The pooled exact margin is at most any bound every
    component respects: a long weighted list cannot
    quote past its best component. -/
theorem exactMargin_weightedListPool_le_of_all_le
    {M : Nat} {c : BenchScore}
    {l : List (Nat × BenchScore)} (hl : l ≠ [])
    (hw : ∀ p ∈ l, 0 < p.1)
    (hs : ∀ p ∈ l, 0 < p.2.spent)
    (hc : 0 < c.accepted)
    (hall : ∀ p ∈ l, exactMargin p.2 c ≤ M) :
    exactMargin (weightedListPool l) c ≤ M := by
  by_cases hle : exactMargin (weightedListPool l) c ≤ M
  · exact hle
  exfalso
  have hgt : M + 1 ≤ exactMargin (weightedListPool l) c := by
    omega
  have hpool_spent := weightedListPool_spent_pos hl hw hs
  have hfactor : (M + 1 + 1)
        * ((weightedListPool l).spent * c.accepted)
      ≤ c.spent * (weightedListPool l).accepted :=
    (le_exactMargin_iff_factor hpool_spent hc
      (Or.inl (Nat.le_add_left 1 M))).mp hgt
  have hcheck : marginFactorCheck (M + 1)
      (weightedListPool l) c = true :=
    marginFactorCheck_iff.mpr hfactor
  obtain ⟨p, hp, hpass⟩ :=
    marginFactorCheck_weightedListPool_imp_exists hl hw hcheck
  have hfactor_p : (M + 1 + 1) * (p.2.spent * c.accepted)
      ≤ c.spent * p.2.accepted :=
    marginFactorCheck_iff.mp hpass
  have hge : M + 1 ≤ exactMargin p.2 c :=
    (le_exactMargin_iff_factor (hs p hp) hc
      (Or.inl (Nat.le_add_left 1 M))).mpr hfactor_p
  have := hall p hp
  omega

/-- The pooled exact margin is at least any floor
    every component clears: weighting cannot drag a
    unanimous floor down either. -/
theorem exactMargin_le_weightedListPool_of_all_ge
    {M : Nat} {c : BenchScore}
    {l : List (Nat × BenchScore)} (hl : l ≠ [])
    (hw : ∀ p ∈ l, 0 < p.1)
    (hs : ∀ p ∈ l, 0 < p.2.spent)
    (hc : 0 < c.accepted)
    (hall : ∀ p ∈ l, M ≤ exactMargin p.2 c) :
    M ≤ exactMargin (weightedListPool l) c := by
  cases M with
  | zero => exact Nat.zero_le _
  | succ M =>
    have hcheck_all : ∀ p ∈ l,
        marginFactorCheck (M + 1) p.2 c = true := by
      intro p hp
      apply marginFactorCheck_iff.mpr
      exact (le_exactMargin_iff_factor (hs p hp) hc
        (Or.inl (Nat.le_add_left 1 M))).mp (hall p hp)
    have hcheck := marginFactorCheck_weightedListPool_of_all
      l hcheck_all
    have hfactor := marginFactorCheck_iff.mp hcheck
    exact (le_exactMargin_iff_factor
      (weightedListPool_spent_pos hl hw hs) hc
      (Or.inl (Nat.le_add_left 1 M))).mpr hfactor

/-- Multiplying every weight by a common positive
    factor cannot change the exact margin: only the
    weight ratios can matter, never their size. -/
theorem exactMargin_weightedListPool_common_scale
    {t : Nat} (ht : 0 < t)
    (l : List (Nat × BenchScore)) (c : BenchScore) :
    exactMargin
        (weightedListPool (l.map (fun p => (t * p.1, p.2)))) c
      = exactMargin (weightedListPool l) c := by
  have hcols : ∀ l : List (Nat × BenchScore),
      (weightedListPool (l.map (fun p => (t * p.1, p.2)))).accepted
          = t * (weightedListPool l).accepted
        ∧ (weightedListPool
            (l.map (fun p => (t * p.1, p.2)))).spent
          = t * (weightedListPool l).spent := by
    intro l
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons p rest ih =>
      obtain ⟨k, a⟩ := p
      obtain ⟨ihacc, ihsp⟩ := ih
      constructor
      · show t * k * a.accepted
            + (weightedListPool
                (rest.map (fun p => (t * p.1, p.2)))).accepted
          = t * (k * a.accepted
            + (weightedListPool rest).accepted)
        rw [ihacc, Nat.mul_add, Nat.mul_assoc]
      · show t * k * a.spent
            + (weightedListPool
                (rest.map (fun p => (t * p.1, p.2)))).spent
          = t * (k * a.spent
            + (weightedListPool rest).spent)
        rw [ihsp, Nat.mul_add, Nat.mul_assoc]
  obtain ⟨hacc, hsp⟩ := hcols l
  have h : exactMargin
        (weightedListPool (l.map (fun p => (t * p.1, p.2)))) c
      = exactMargin (scaleScore t (weightedListPool l)) c :=
    exactMargin_eq_of_columns_eq_left hacc hsp
  rw [h, exactMargin_scale_left ht]

/-- Two entries are exactly the Phase 205 two-sided
    weighting. -/
theorem exactMargin_weightedListPool_pair
    (k l : Nat) (a b c : BenchScore) :
    exactMargin (weightedListPool [(k, a), (l, b)]) c
      = exactMargin (weightedPool2 k l a b) c :=
  exactMargin_eq_of_columns_eq_left
    (by simp [weightedListPool, weightedPool2, poolScore,
      scaleScore, zeroBenchScore])
    (by simp [weightedListPool, weightedPool2, poolScore,
      scaleScore, zeroBenchScore])

/-- A zero-weight entry is inert — subsetting in
    disguise (Phase 203), so zero weights must be
    declared, never silent. -/
theorem exactMargin_weightedListPool_zero_head
    (a c : BenchScore) (l : List (Nat × BenchScore)) :
    exactMargin (weightedListPool ((0, a) :: l)) c
      = exactMargin (weightedListPool l) c :=
  exactMargin_eq_of_columns_eq_left
    (by simp [weightedListPool, poolScore, scaleScore])
    (by simp [weightedListPool, poolScore, scaleScore])

/-- Concretely: weights `(10, 1, 1)` on the margin-7,
    margin-3 and margin-1 runs quote margin 6 (checker
    passing at 6, failing at 7), while weights
    `(1, 1, 10)` quote margin 1. -/
theorem marginListWeights_concrete :
    exactMargin
        (weightedListPool
          [(10, ⟨8, 8, 0, 8, 100, 10, 18⟩),
           (1, ⟨4, 4, 0, 8, 100, 10, 14⟩),
           (1, ⟨2, 2, 0, 8, 100, 10, 12⟩)])
        ⟨1, 1, 0, 8, 100, 10, 11⟩ = 6
      ∧ marginFactorCheck 6
          (weightedListPool
            [(10, ⟨8, 8, 0, 8, 100, 10, 18⟩),
             (1, ⟨4, 4, 0, 8, 100, 10, 14⟩),
             (1, ⟨2, 2, 0, 8, 100, 10, 12⟩)])
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = true
      ∧ marginFactorCheck 7
          (weightedListPool
            [(10, ⟨8, 8, 0, 8, 100, 10, 18⟩),
             (1, ⟨4, 4, 0, 8, 100, 10, 14⟩),
             (1, ⟨2, 2, 0, 8, 100, 10, 12⟩)])
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = false
      ∧ exactMargin
          (weightedListPool
            [(1, ⟨8, 8, 0, 8, 100, 10, 18⟩),
             (1, ⟨4, 4, 0, 8, 100, 10, 14⟩),
             (10, ⟨2, 2, 0, 8, 100, 10, 12⟩)])
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms weightedListPool_nil_columns
#print axioms weightedListPool_cons_columns
#print axioms weightedListPool_spent_pos
#print axioms marginFactorCheck_weightedListPool_of_all
#print axioms marginFactorCheck_weightedListPool_imp_exists
#print axioms exactMargin_weightedListPool_le_of_all_le
#print axioms exactMargin_le_weightedListPool_of_all_ge
#print axioms exactMargin_weightedListPool_common_scale
#print axioms exactMargin_weightedListPool_pair
#print axioms exactMargin_weightedListPool_zero_head
#print axioms marginListWeights_concrete
