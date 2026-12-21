import FourEyesGate

/-! Phase 44: quorum gate — k distinct approvers, no stuffing.

Phase 43 (four-eyes) required one approver distinct from the
proposer. Real governance often requires more: a k-of-n quorum.
This phase generalises four-eyes to a threshold `k`:

* a proposal carries a *list* of approver IDs;
* only *distinct* approvers count, and the proposer never counts
  toward their own quorum (`distinctApprovers` seeds the seen-set
  with the proposer, so self-approval and duplicate approvals add
  exactly zero — ballot stuffing by repetition cannot reach `k`);
* the gate accepts iff the distinct-approver count reaches `k`
  AND the resulting state satisfies the invariant.

Proved: below-quorum work is a total no-op however safe
(`stepQuorum_rejects_below_quorum`); quorum cannot approve an
invariant violation into existence
(`stepQuorum_rejects_unsafe`); quorum plus safety is accepted
verbatim (`stepQuorum_accepts`); any signed stream preserves
the invariant (`runQuorum_preserves`); a stream approved only by
its own proposers (however many times each) changes nothing at
any positive threshold (`runQuorum_self_stream`); when every
proposal meets quorum this is exactly the Phase 29 gate
(`runQuorum_eq_runGated_of_quorum`); threshold `k = 1` with a
single approver is exactly the Phase 43 four-eyes gate
(`stepQuorum_one_singleton_eq_fourEyes`), and `k = 0` degenerates
to the plain Phase 29 gate (`runQuorum_zero_eq_runGated`), so
the threshold interpolates between the two earlier gates; and
streams compose over concatenation (`runQuorum_append`).

Honest scope: approver IDs are caller-supplied numbers, exactly
as in Phase 43. This proves the counting rule over those IDs —
distinctness, self-exclusion, threshold — not that distinct IDs
are distinct humans or models. Sybil identities (one actor
holding k IDs) and collusion among k IDs are outside the model;
what is proved is that repetition and self-approval can never
manufacture a quorum, and no quorum can override the invariant.
-/

/-- Count list elements not already in `seen`, counting each
    distinct value once. Structural recursion on the list. -/
def countDistinct (seen : List Nat) : List Nat -> Nat
  | [] => 0
  | a :: rest =>
      if a ∈ seen then countDistinct seen rest
      else 1 + countDistinct (a :: seen) rest

/-- A proposal carrying its proposer and a list of approvers. -/
structure QuorumProposal (P : Type) where
  proposer : Nat
  approvers : List Nat
  proposal : P
deriving Repr, DecidableEq

/-- Distinct approvers who are not the proposer. The proposer is
    seeded into the seen-set, so self-approval counts zero and
    duplicate approvals count once. -/
def distinctApprovers {P : Type} (q : QuorumProposal P) : Nat :=
  countDistinct [q.proposer] q.approvers

/-- If every element is already seen, nothing new is counted. -/
theorem countDistinct_eq_zero_of_all_mem :
    ∀ (l seen : List Nat), (∀ a ∈ l, a ∈ seen) ->
    countDistinct seen l = 0 := by
  intro l
  induction l with
  | nil => intro seen _; rfl
  | cons a rest ih =>
      intro seen hall
      have ha : a ∈ seen := hall a (by simp)
      have hrest : ∀ x ∈ rest, x ∈ seen :=
        fun x hx => hall x (by simp [hx])
      simp [countDistinct, ha, ih seen hrest]

/-- The distinct count never exceeds the raw list length:
    repetition cannot inflate it past the number of entries,
    and in fact duplicates contribute nothing (see examples). -/
theorem countDistinct_le_length :
    ∀ (l seen : List Nat), countDistinct seen l ≤ l.length := by
  intro l
  induction l with
  | nil => intro seen; simp [countDistinct]
  | cons a rest ih =>
      intro seen
      by_cases ha : a ∈ seen
      · simp [countDistinct, ha]
        exact Nat.le_succ_of_le (ih seen)
      · simp only [countDistinct, ha, ite_false, List.length_cons]
        have := ih (a :: seen); omega

/-- Self-approval counts zero, however many times repeated. -/
theorem distinctApprovers_eq_zero_of_self_only {P : Type}
    (q : QuorumProposal P)
    (h : ∀ a ∈ q.approvers, a = q.proposer) :
    distinctApprovers q = 0 := by
  unfold distinctApprovers
  apply countDistinct_eq_zero_of_all_mem
  intro a ha
  simp [h a ha]

/-- The quorum gate, one step: accept iff at least `k` distinct
    non-proposer approvers signed AND the resulting state
    satisfies the invariant. -/
def stepQuorum {α P : Type} (sys : GateSystem α P) (k : Nat)
    (s : α) (q : QuorumProposal P) : α :=
  if decide (k ≤ distinctApprovers q) &&
      sys.invariant (sys.step s q.proposal) then
    sys.step s q.proposal
  else
    s

/-- Below quorum is a total no-op, however safe the proposal. -/
theorem stepQuorum_rejects_below_quorum {α P : Type}
    (sys : GateSystem α P) (k : Nat) (s : α)
    (q : QuorumProposal P)
    (hbelow : distinctApprovers q < k) :
    stepQuorum sys k s q = s := by
  simp [stepQuorum, Nat.not_le.mpr hbelow]

/-- Quorum plus safety is accepted exactly as proposed. -/
theorem stepQuorum_accepts {α P : Type} (sys : GateSystem α P)
    (k : Nat) (s : α) (q : QuorumProposal P)
    (hquorum : k ≤ distinctApprovers q)
    (hsafe : sys.invariant (sys.step s q.proposal) = true) :
    stepQuorum sys k s q = sys.step s q.proposal := by
  simp [stepQuorum, hquorum, hsafe]

/-- Unsafe work is a total no-op at any quorum: no number of
    approvers can approve an invariant violation into existence. -/
theorem stepQuorum_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (k : Nat) (s : α)
    (q : QuorumProposal P)
    (hunsafe : sys.invariant (sys.step s q.proposal) = false) :
    stepQuorum sys k s q = s := by
  simp [stepQuorum, hunsafe]

/-- One quorum step never breaks the invariant. -/
theorem stepQuorum_preserves {α P : Type} (sys : GateSystem α P)
    (k : Nat) (s : α) (q : QuorumProposal P)
    (h : sys.invariant s = true) :
    sys.invariant (stepQuorum sys k s q) = true := by
  by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
  · by_cases hquorum : k ≤ distinctApprovers q
    · rw [stepQuorum_accepts sys k s q hquorum hsafe]; exact hsafe
    · rw [stepQuorum_rejects_below_quorum sys k s q
          (Nat.lt_of_not_le hquorum)]; exact h
  · rw [stepQuorum_rejects_unsafe sys k s q
      (by simpa [Bool.not_eq_true] using hsafe)]; exact h

/-- Run a whole quorum-signed proposal list through the gate. -/
def runQuorum {α P : Type} (sys : GateSystem α P) (k : Nat) :
    α -> List (QuorumProposal P) -> α
  | s, [] => s
  | s, q :: rest => runQuorum sys k (stepQuorum sys k s q) rest

/-- Headline: ANY quorum-signed stream, however adversarial,
    preserves the invariant, at any threshold. -/
theorem runQuorum_preserves {α P : Type} (sys : GateSystem α P)
    (k : Nat) :
    ∀ (qs : List (QuorumProposal P)) (s : α),
    sys.invariant s = true ->
    sys.invariant (runQuorum sys k s qs) = true := by
  intro qs
  induction qs with
  | nil => intro s h; exact h
  | cons q rest ih =>
      intro s h
      exact ih _ (stepQuorum_preserves sys k s q h)

/-- A stream approved only by its own proposers — repeated any
    number of times — changes nothing at any positive threshold:
    ballot stuffing cannot manufacture a quorum. -/
theorem runQuorum_self_stream {α P : Type} (sys : GateSystem α P)
    (k : Nat) (hk : 0 < k) :
    ∀ (qs : List (QuorumProposal P)) (s : α),
    (∀ q ∈ qs, ∀ a ∈ q.approvers, a = q.proposer) ->
    runQuorum sys k s qs = s := by
  intro qs
  induction qs with
  | nil => intro s _; rfl
  | cons q rest ih =>
      intro s hall
      have hq : ∀ a ∈ q.approvers, a = q.proposer :=
        hall q (by simp)
      have hrest : ∀ q' ∈ rest, ∀ a ∈ q'.approvers,
          a = q'.proposer :=
        fun q' hq' => hall q' (by simp [hq'])
      have hbelow : distinctApprovers q < k := by
        rw [distinctApprovers_eq_zero_of_self_only q hq]; exact hk
      show runQuorum sys k (stepQuorum sys k s q) rest = s
      rw [stepQuorum_rejects_below_quorum sys k s q hbelow]
      exact ih s hrest

/-- When every proposal meets quorum, the quorum gate is exactly
    the Phase 29 gate on the unsigned proposals: honest quorum
    costs nothing. -/
theorem runQuorum_eq_runGated_of_quorum {α P : Type}
    (sys : GateSystem α P) (k : Nat) :
    ∀ (qs : List (QuorumProposal P)) (s : α),
    (∀ q ∈ qs, k ≤ distinctApprovers q) ->
    runQuorum sys k s qs
      = runGated sys s (qs.map QuorumProposal.proposal) := by
  intro qs
  induction qs with
  | nil => intro s _; rfl
  | cons q rest ih =>
      intro s hall
      have hq : k ≤ distinctApprovers q := hall q (by simp)
      have hrest : ∀ q' ∈ rest, k ≤ distinctApprovers q' :=
        fun q' hq' => hall q' (by simp [hq'])
      have hstep : stepQuorum sys k s q
          = stepGated sys s q.proposal := by
        by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
        · rw [stepQuorum_accepts sys k s q hq hsafe,
            stepGated_accepts_safe sys s q.proposal hsafe]
        · have hfalse :
              sys.invariant (sys.step s q.proposal) = false := by
            simpa [Bool.not_eq_true] using hsafe
          rw [stepQuorum_rejects_unsafe sys k s q hfalse,
            stepGated_rejects_unsafe sys s q.proposal hfalse]
      show runQuorum sys k (stepQuorum sys k s q) rest
        = runGated sys s ((q :: rest).map QuorumProposal.proposal)
      rw [hstep]
      exact ih (stepGated sys s q.proposal) hrest

/-- Threshold zero degenerates to the plain Phase 29 gate. -/
theorem runQuorum_zero_eq_runGated {α P : Type}
    (sys : GateSystem α P) (qs : List (QuorumProposal P)) (s : α) :
    runQuorum sys 0 s qs
      = runGated sys s (qs.map QuorumProposal.proposal) :=
  runQuorum_eq_runGated_of_quorum sys 0 qs s
    (fun _q _ => Nat.zero_le _)

/-- Threshold one with a single approver is exactly the Phase 43
    four-eyes gate: quorum is a strict generalisation, not a
    replacement with different semantics. -/
theorem stepQuorum_one_singleton_eq_fourEyes {α P : Type}
    (sys : GateSystem α P) (s : α) (proposer approver : Nat)
    (p : P) :
    stepQuorum sys 1 s ⟨proposer, [approver], p⟩
      = stepFourEyes sys s ⟨proposer, approver, p⟩ := by
  by_cases hdistinct : proposer ≠ approver
  · have hcount :
        distinctApprovers (⟨proposer, [approver], p⟩ :
          QuorumProposal P) = 1 := by
      simp [distinctApprovers, countDistinct, Ne.symm hdistinct]
    by_cases hsafe : sys.invariant (sys.step s p) = true
    · rw [stepQuorum_accepts sys 1 s _ (by omega) hsafe,
        stepFourEyes_accepts sys s _ hdistinct hsafe]
    · have hfalse : sys.invariant (sys.step s p) = false := by
        simpa [Bool.not_eq_true] using hsafe
      rw [stepQuorum_rejects_unsafe sys 1 s _ hfalse,
        stepFourEyes_rejects_unsafe sys s _ hfalse]
  · have hself : proposer = approver := by omega
    have hcount :
        distinctApprovers (⟨proposer, [approver], p⟩ :
          QuorumProposal P) = 0 := by
      apply distinctApprovers_eq_zero_of_self_only
      intro a ha
      simp at ha
      rw [ha, hself]
    rw [stepQuorum_rejects_below_quorum sys 1 s _
          (by rw [hcount]; omega),
        stepFourEyes_self sys s _ hself]

/-- Streams compose over concatenation (checkpoint shape). -/
theorem runQuorum_append {α P : Type} (sys : GateSystem α P)
    (k : Nat) :
    ∀ (qs₁ qs₂ : List (QuorumProposal P)) (s : α),
    runQuorum sys k s (qs₁ ++ qs₂)
      = runQuorum sys k (runQuorum sys k s qs₁) qs₂ := by
  intro qs₁
  induction qs₁ with
  | nil => intro qs₂ s; rfl
  | cons q rest ih =>
      intro qs₂ s
      show runQuorum sys k (stepQuorum sys k s q) (rest ++ qs₂)
        = runQuorum sys k (runQuorum sys k (stepQuorum sys k s q) rest) qs₂
      exact ih qs₂ (stepQuorum sys k s q)

/-! Concrete instance on the Phase 29 inventory domain, stock 10,
    threshold k = 2: one distinct approver is not enough, the
    same approver twice is still not enough (duplicates count
    once), proposer-plus-one-other is not enough (self excluded),
    two distinct approvers land the sale, and two distinct
    approvers still cannot land an oversell. Checked by
    `decide`. -/

example :
    runQuorum inventorySystem 2 ⟨10, 0⟩
      [⟨1, [2], InvOp.sell 5⟩,        -- 1 distinct: below quorum
       ⟨1, [2, 2, 2], InvOp.sell 5⟩,  -- duplicates: still 1
       ⟨1, [1, 2], InvOp.sell 5⟩,     -- self excluded: still 1
       ⟨1, [2, 3], InvOp.sell 5⟩,     -- quorum + safe: lands (5)
       ⟨1, [2, 3], InvOp.sell 999⟩,   -- quorum but unsafe: refused
       ⟨1, [3, 2, 2], InvOp.restock 2⟩] -- quorum + safe: lands (7)
      = ⟨7, 0⟩ := by decide

example :
    distinctApprovers (⟨1, [1, 1, 1, 1], InvOp.sell 5⟩ :
      QuorumProposal InvOp) = 0 := by decide
