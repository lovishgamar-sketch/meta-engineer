import MarginListWeightsGate

/-! Phase 207: Margin list-order gate — reordering,
splitting, merging, or copying list entries cannot
change the quoted margin.

Phase 206 trapped every positively weighted list
margin inside the component range. A reporter could
still try presentation tricks on the list itself:
reorder the entries, split one run's weight across
several entries, merge entries, append two reports
in either order, or copy the same run many times so
the list looks longer. Phase 207 proves none of
these moves changes anything. Appending two lists
pools exactly as pooling their pools
(`exactMargin_weightedListPool_append`), so append
order is irrelevant
(`exactMargin_weightedListPool_append_comm`) and
any permutation of the list quotes the same exact
margin and passes the checker at exactly the same
margins (`exactMargin_weightedListPool_perm`,
`marginFactorCheck_weightedListPool_perm`).
Splitting a head weight `k₁ + k₂` into two entries
for the same run is inert
(`exactMargin_weightedListPool_split_head`), and
copying one run `n > 0` times quotes exactly that
run's own margin
(`exactMargin_weightedListPool_replicate_one`):
list length is not evidence. Concretely, the
Phase 206 list reordered, and with its weight-10
entry split as `4 + 6`, still quotes margin 6, and
ten copies of the margin-7 run quote margin 7, not
more (`marginListOrder_concrete`).

Honest scope: bookkeeping over score records, as in
Phases 190-206. This does not stop anyone presenting
a reordered or duplicated list; it proves the quote
is invariant under those presentations, so a complete
trial list with declared weights remains required and
duplicated entries must be disclosed as copies, never
counted as independent trials. Same sealed tasks,
one honest spend unit, faithful counts, a real
frontier baseline rather than a strawman, sealing,
and the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one, and
no lower-cost, margin, or superiority claim is made. -/

/-- The checker, like the exact margin, reads only
    the accepted and spent columns of the winner. -/
theorem marginFactorCheck_eq_of_columns_eq_left
    {m : Nat} {a a' b : BenchScore}
    (hacc : a.accepted = a'.accepted)
    (hsp : a.spent = a'.spent) :
    marginFactorCheck m a b = marginFactorCheck m a' b := by
  unfold marginFactorCheck
  rw [hacc, hsp]

/-- Appending two weighted lists adds their pooled
    columns, entry order inside each list aside. -/
theorem weightedListPool_append_columns
    (l₁ l₂ : List (Nat × BenchScore)) :
    (weightedListPool (l₁ ++ l₂)).accepted
        = (weightedListPool l₁).accepted
          + (weightedListPool l₂).accepted
      ∧ (weightedListPool (l₁ ++ l₂)).spent
        = (weightedListPool l₁).spent
          + (weightedListPool l₂).spent := by
  induction l₁ with
  | nil => exact ⟨by simp [weightedListPool, zeroBenchScore], by simp [weightedListPool, zeroBenchScore]⟩
  | cons p rest ih =>
    obtain ⟨k, a⟩ := p
    obtain ⟨ihacc, ihsp⟩ := ih
    constructor
    · show k * a.accepted
          + (weightedListPool (rest ++ l₂)).accepted
        = (k * a.accepted + (weightedListPool rest).accepted)
          + (weightedListPool l₂).accepted
      rw [ihacc]; omega
    · show k * a.spent
          + (weightedListPool (rest ++ l₂)).spent
        = (k * a.spent + (weightedListPool rest).spent)
          + (weightedListPool l₂).spent
      rw [ihsp]; omega

/-- Appending two reports pools exactly as pooling
    their two pools: grouping entries into reports
    cannot change the quote. -/
theorem exactMargin_weightedListPool_append
    (l₁ l₂ : List (Nat × BenchScore)) (c : BenchScore) :
    exactMargin (weightedListPool (l₁ ++ l₂)) c
      = exactMargin
          (poolScore (weightedListPool l₁)
            (weightedListPool l₂)) c := by
  obtain ⟨hacc, hsp⟩ := weightedListPool_append_columns l₁ l₂
  exact exactMargin_eq_of_columns_eq_left hacc hsp

/-- Append order is irrelevant: report A then B
    quotes exactly what B then A quotes. -/
theorem exactMargin_weightedListPool_append_comm
    (l₁ l₂ : List (Nat × BenchScore)) (c : BenchScore) :
    exactMargin (weightedListPool (l₁ ++ l₂)) c
      = exactMargin (weightedListPool (l₂ ++ l₁)) c := by
  obtain ⟨hacc₁, hsp₁⟩ := weightedListPool_append_columns l₁ l₂
  obtain ⟨hacc₂, hsp₂⟩ := weightedListPool_append_columns l₂ l₁
  apply exactMargin_eq_of_columns_eq_left
  · rw [hacc₁, hacc₂]; omega
  · rw [hsp₁, hsp₂]; omega

/-- Any permutation of the list has the same pooled
    columns: entry order carries no information. -/
theorem weightedListPool_perm_columns
    {l₁ l₂ : List (Nat × BenchScore)}
    (h : l₁.Perm l₂) :
    (weightedListPool l₁).accepted
        = (weightedListPool l₂).accepted
      ∧ (weightedListPool l₁).spent
        = (weightedListPool l₂).spent := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons p _ ih =>
    obtain ⟨k, a⟩ := p
    obtain ⟨ihacc, ihsp⟩ := ih
    exact ⟨by show k * a.accepted + _ = k * a.accepted + _; rw [ihacc],
      by show k * a.spent + _ = k * a.spent + _; rw [ihsp]⟩
  | swap p q l =>
    obtain ⟨k, a⟩ := p
    obtain ⟨j, b⟩ := q
    constructor <;> simp [weightedListPool, poolScore, scaleScore]
      <;> omega
  | trans _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

/-- Reordering the list cannot change the exact
    margin. -/
theorem exactMargin_weightedListPool_perm
    {l₁ l₂ : List (Nat × BenchScore)}
    (h : l₁.Perm l₂) (c : BenchScore) :
    exactMargin (weightedListPool l₁) c
      = exactMargin (weightedListPool l₂) c := by
  obtain ⟨hacc, hsp⟩ := weightedListPool_perm_columns h
  exact exactMargin_eq_of_columns_eq_left hacc hsp

/-- Reordering the list cannot change which margins
    the checker passes either. -/
theorem marginFactorCheck_weightedListPool_perm
    {m : Nat} {l₁ l₂ : List (Nat × BenchScore)}
    (h : l₁.Perm l₂) (c : BenchScore) :
    marginFactorCheck m (weightedListPool l₁) c
      = marginFactorCheck m (weightedListPool l₂) c := by
  obtain ⟨hacc, hsp⟩ := weightedListPool_perm_columns h
  exact marginFactorCheck_eq_of_columns_eq_left hacc hsp

/-- Splitting one entry's weight across two entries
    for the same run is inert — and so is merging
    them back. Entry count is not evidence. -/
theorem exactMargin_weightedListPool_split_head
    (k₁ k₂ : Nat) (a c : BenchScore)
    (l : List (Nat × BenchScore)) :
    exactMargin (weightedListPool ((k₁ + k₂, a) :: l)) c
      = exactMargin
          (weightedListPool ((k₁, a) :: (k₂, a) :: l)) c :=
  exactMargin_eq_of_columns_eq_left
    (by simp [weightedListPool, poolScore, scaleScore,
        Nat.add_mul]; omega)
    (by simp [weightedListPool, poolScore, scaleScore,
        Nat.add_mul]; omega)

/-- Copying one run `n > 0` times quotes exactly
    that run's own margin: duplicates are not
    independent trials and cannot inflate the quote. -/
theorem exactMargin_weightedListPool_replicate_one
    {n : Nat} (hn : 0 < n) (a c : BenchScore) :
    exactMargin
        (weightedListPool (List.replicate n (1, a))) c
      = exactMargin a c := by
  have hcols : ∀ n : Nat,
      (weightedListPool (List.replicate n (1, a))).accepted
          = n * a.accepted
        ∧ (weightedListPool (List.replicate n (1, a))).spent
          = n * a.spent := by
    intro n
    induction n with
    | zero => exact ⟨by simp [weightedListPool, zeroBenchScore], by simp [weightedListPool, zeroBenchScore]⟩
    | succ n ih =>
      obtain ⟨ihacc, ihsp⟩ := ih
      constructor
      · show 1 * a.accepted
            + (weightedListPool (List.replicate n (1, a))).accepted
          = (n + 1) * a.accepted
        rw [ihacc, Nat.add_mul, Nat.one_mul]; omega
      · show 1 * a.spent
            + (weightedListPool (List.replicate n (1, a))).spent
          = (n + 1) * a.spent
        rw [ihsp, Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨hacc, hsp⟩ := hcols n
  have h : exactMargin
        (weightedListPool (List.replicate n (1, a))) c
      = exactMargin (scaleScore n a) c :=
    exactMargin_eq_of_columns_eq_left hacc hsp
  rw [h, exactMargin_scale_left hn]

/-- Concretely: the Phase 206 list reordered quotes
    margin 6, splitting its weight-10 entry as
    `4 + 6` still quotes margin 6, and ten copies of
    the margin-7 run quote margin 7, not more. -/
theorem marginListOrder_concrete :
    exactMargin
        (weightedListPool
          [(1, ⟨2, 2, 0, 8, 100, 10, 12⟩),
           (10, ⟨8, 8, 0, 8, 100, 10, 18⟩),
           (1, ⟨4, 4, 0, 8, 100, 10, 14⟩)])
        ⟨1, 1, 0, 8, 100, 10, 11⟩ = 6
      ∧ exactMargin
          (weightedListPool
            [(4, ⟨8, 8, 0, 8, 100, 10, 18⟩),
             (6, ⟨8, 8, 0, 8, 100, 10, 18⟩),
             (1, ⟨4, 4, 0, 8, 100, 10, 14⟩),
             (1, ⟨2, 2, 0, 8, 100, 10, 12⟩)])
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 6
      ∧ exactMargin
          (weightedListPool
            (List.replicate 10 (1, ⟨8, 8, 0, 8, 100, 10, 18⟩)))
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 7 :=
  ⟨rfl, rfl, rfl⟩

#print axioms marginFactorCheck_eq_of_columns_eq_left
#print axioms weightedListPool_append_columns
#print axioms exactMargin_weightedListPool_append
#print axioms exactMargin_weightedListPool_append_comm
#print axioms weightedListPool_perm_columns
#print axioms exactMargin_weightedListPool_perm
#print axioms marginFactorCheck_weightedListPool_perm
#print axioms exactMargin_weightedListPool_split_head
#print axioms exactMargin_weightedListPool_replicate_one
#print axioms marginListOrder_concrete
