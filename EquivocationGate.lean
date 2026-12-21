import InclusionGate

/-! Phase 73: Equivocation gate — a witness that only ever
moves forward along a proved extension, and alarms on a fork.

Phases 71–72 let a client check consistency and inclusion
against a root it already trusts. They do not say what a
long-lived witness (a monitor, a gossip peer, a second
client) should do when a log presents it with a *new*
checkpoint: a malicious or split log can show different
histories to different witnesses (equivocation / split view),
or try to roll a witness back to an older checkpoint.
Phase 73 is that witness's acceptance rule.

* a checkpoint (`TreeHead`) is a size plus a root;
* the witness holds one accepted checkpoint and an alarm
  counter. An observed checkpoint is handled in exactly
  one of four ways:
  - same size, different root: this is equivocation — two
    histories of the same length cannot both extend the
    accepted one. The alarm counter increments by one and
    the accepted checkpoint does not move
    (`stepWitness_equivocation`);
  - larger size with a consistency proof of exactly the
    size difference that verifies (Phase 71): accepted,
    alarm counter unchanged (`stepWitness_extends`);
  - identical checkpoint: idempotent no-op
    (`stepWitness_same`);
  - anything else — a rollback to a smaller size, or a
    larger checkpoint whose proof does not verify or has
    the wrong length: total no-op
    (`stepWitness_rollback_inert`,
    `stepWitness_bad_proof_inert`);
* fork mathematics: two different histories of equal length
  have different roots (`fork_root_ne`), no consistency
  proof extends one to the other in either direction
  (`no_consistency_between_forks`), and a verifying
  consistency proof between real histories has length
  forced to the size difference
  (`consistency_length_forced`) — so the gate's length
  check rejects nothing honest;
* honesty is never refused: a genuine extension checkpoint
  with its genuine proof is always accepted
  (`witness_accepts_honest`), and a forked checkpoint of a
  real history alarms and is never adopted
  (`witness_alarms_on_fork`);
* streams: checkpoint size never decreases
  (`runWitness_size_mono`), alarms never decrease and grow
  by at most one per event (`runWitness_alarms_le`),
  streams compose (`runWitness_append`), and replaying the
  same equivocating checkpoint alarms every time without
  ever moving the witness (`runWitness_fork_replay`).

Honest scope: this detects equivocation *at the witness*
when both checkpoints reach it; it does not prove gossip
delivery, signatures on checkpoints, or that two witnesses
ever compare notes — those are transport/TCB items, as is
collision resistance of a real digest replacing the
structural `MHash`. What is proved is the acceptance rule:
forward only along a proved extension, rollback and
unproved jumps inert, same-size forks alarmed and never
adopted.
-/

/-- A checkpoint presented by a log: history size + root. -/
structure TreeHead where
  size : Nat
  root : MHash
deriving DecidableEq, Repr

/-- The checkpoint of a real history. -/
def treeHeadOf (xs : List Nat) : TreeHead :=
  ⟨xs.length, logRoot xs⟩

/-- Witness state: the accepted checkpoint and how many
    equivocations have been observed. -/
structure WitnessState where
  head : TreeHead
  alarms : Nat
deriving DecidableEq, Repr

/-- One observed checkpoint, with its claimed consistency
    proof (newer entries, newest-first) from the accepted
    checkpoint. -/
inductive WitnessEvent where
  | observe (claimed : TreeHead) (extra : List Nat)
deriving DecidableEq, Repr

/-- The witness acceptance rule, one event. -/
def stepWitness (st : WitnessState) :
    WitnessEvent -> WitnessState
  | .observe claimed extra =>
      if claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root then
        ⟨st.head, st.alarms + 1⟩
      else if st.head.size < claimed.size
          ∧ extra.length = claimed.size - st.head.size
          ∧ verifyConsistency st.head.root claimed.root
              extra = true then
        ⟨claimed, st.alarms⟩
      else
        st

/-- Run a stream of observed checkpoints. -/
def runWitness (st : WitnessState)
    (evs : List WitnessEvent) : WitnessState :=
  evs.foldl stepWitness st

/-- A verifying consistency proof between real histories
    has its length forced: it is exactly the size
    difference, so the gate's length check is free. -/
theorem consistency_length_forced {ys zs extra : List Nat}
    (h : verifyConsistency (logRoot ys) (logRoot zs)
      extra = true) :
    extra.length + ys.length = zs.length := by
  have hzs := consistency_sound h
  rw [hzs]
  simp

/-- Two different histories of equal length have different
    roots: a same-size fork is visible in the checkpoint. -/
theorem fork_root_ne {xs ys : List Nat}
    (_hlen : xs.length = ys.length) (hne : xs ≠ ys) :
    logRoot xs ≠ logRoot ys := by
  intro h
  exact hne (logRoot_injective h)

/-- No consistency proof extends one fork to the other:
    equal-length different histories are incomparable, so a
    fork can never be laundered into an "extension". -/
theorem no_consistency_between_forks {xs ys : List Nat}
    (hlen : xs.length = ys.length) (hne : xs ≠ ys)
    (extra : List Nat) :
    verifyConsistency (logRoot xs) (logRoot ys) extra
      = false := by
  cases hv : verifyConsistency (logRoot xs) (logRoot ys)
      extra with
  | false => rfl
  | true =>
      exfalso
      have hlen' := consistency_length_forced hv
      have : extra.length = 0 := by omega
      have hextra : extra = [] := by cases extra with | nil => rfl | cons a t => simp at this
      have hys := consistency_sound hv
      rw [hextra] at hys
      simp at hys
      exact hne hys.symm

/-- Equivocation: same size, different root alarms exactly
    once and the accepted checkpoint does not move. -/
theorem stepWitness_equivocation {st : WitnessState}
    {claimed : TreeHead} {extra : List Nat}
    (hsize : claimed.size = st.head.size)
    (hroot : claimed.root ≠ st.head.root) :
    stepWitness st (.observe claimed extra)
      = ⟨st.head, st.alarms + 1⟩ := by
  simp [stepWitness, hsize, hroot]

/-- A proved extension is accepted verbatim, alarms
    unchanged. -/
theorem stepWitness_extends {st : WitnessState}
    {claimed : TreeHead} {extra : List Nat}
    (hsize : st.head.size < claimed.size)
    (hlen : extra.length = claimed.size - st.head.size)
    (hverify : verifyConsistency st.head.root claimed.root
      extra = true) :
    stepWitness st (.observe claimed extra)
      = ⟨claimed, st.alarms⟩ := by
  have hnot : ¬ (claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root) := by
    rintro ⟨h, -⟩
    omega
  simp [stepWitness, hnot, hsize, hlen, hverify]

/-- Re-observing the accepted checkpoint is a no-op. -/
theorem stepWitness_same {st : WitnessState}
    {extra : List Nat} :
    stepWitness st (.observe st.head extra) = st := by
  simp [stepWitness]

/-- A rollback to a smaller checkpoint is inert, whatever
    proof is attached. -/
theorem stepWitness_rollback_inert {st : WitnessState}
    {claimed : TreeHead} {extra : List Nat}
    (hsize : claimed.size < st.head.size) :
    stepWitness st (.observe claimed extra) = st := by
  have hnot : ¬ (claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root) := by
    rintro ⟨h, -⟩
    omega
  have hnot2 : ¬ (st.head.size < claimed.size
      ∧ extra.length = claimed.size - st.head.size
      ∧ verifyConsistency st.head.root claimed.root
          extra = true) := by
    rintro ⟨h, -, -⟩
    omega
  simp [stepWitness, hnot, hnot2]

/-- A larger checkpoint whose consistency proof does not
    verify is inert: size alone never moves the witness. -/
theorem stepWitness_bad_proof_inert {st : WitnessState}
    {claimed : TreeHead} {extra : List Nat}
    (hverify : verifyConsistency st.head.root claimed.root
      extra = false) :
    stepWitness st (.observe claimed extra) = st
      ∨ (claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
          ∧ stepWitness st (.observe claimed extra)
            = ⟨st.head, st.alarms + 1⟩) := by
  by_cases hfork : claimed.size = st.head.size
      ∧ claimed.root ≠ st.head.root
  · right
    exact ⟨hfork.1, hfork.2,
      stepWitness_equivocation hfork.1 hfork.2⟩
  · left
    have hnot2 : ¬ (st.head.size < claimed.size
        ∧ extra.length = claimed.size - st.head.size
        ∧ verifyConsistency st.head.root claimed.root
            extra = true) := by
      rintro ⟨-, -, hv⟩
      rw [hverify] at hv
      exact Bool.false_ne_true hv
    simp [stepWitness, hfork, hnot2]

/-- Honesty is never refused: the checkpoint of a genuine
    extension, with the genuine proof, is always accepted. -/
theorem witness_accepts_honest {ys extra : List Nat}
    {alarms : Nat} (hne : extra ≠ []) :
    stepWitness ⟨treeHeadOf ys, alarms⟩
        (.observe (treeHeadOf (extra ++ ys)) extra)
      = ⟨treeHeadOf (extra ++ ys), alarms⟩ := by
  apply stepWitness_extends
  · simp [treeHeadOf]
    have : 0 < extra.length := by
      cases extra with
      | nil => exact absurd rfl hne
      | cons a t => simp
    omega
  · simp [treeHeadOf]
  · simp [treeHeadOf, consistency_complete]

/-- A forked checkpoint of a real history alarms and is
    never adopted. -/
theorem witness_alarms_on_fork {xs ys : List Nat}
    {alarms : Nat} {extra : List Nat}
    (hlen : xs.length = ys.length) (hne : xs ≠ ys) :
    stepWitness ⟨treeHeadOf xs, alarms⟩
        (.observe (treeHeadOf ys) extra)
      = ⟨treeHeadOf xs, alarms + 1⟩ := by
  apply stepWitness_equivocation
  · simp [treeHeadOf, hlen]
  · simp only [treeHeadOf]
    exact fun h => fork_root_ne hlen hne h.symm

/-- Whatever happens, the accepted size never decreases in
    one step. -/
theorem stepWitness_size_mono (st : WitnessState)
    (ev : WitnessEvent) :
    st.head.size ≤ (stepWitness st ev).head.size := by
  cases ev with
  | observe claimed extra =>
      by_cases hfork : claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
      · rw [stepWitness_equivocation hfork.1 hfork.2]
        exact Nat.le_refl _
      · by_cases hacc : st.head.size < claimed.size
            ∧ extra.length
              = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
        · rw [stepWitness_extends hacc.1 hacc.2.1 hacc.2.2]
          exact Nat.le_of_lt hacc.1
        · have : stepWitness st (.observe claimed extra)
              = st := by
            simp [stepWitness, hfork, hacc]
          rw [this]
          exact Nat.le_refl _

/-- Alarms never decrease and grow by at most one per
    event. -/
theorem stepWitness_alarms_bounds (st : WitnessState)
    (ev : WitnessEvent) :
    st.alarms ≤ (stepWitness st ev).alarms
      ∧ (stepWitness st ev).alarms ≤ st.alarms + 1 := by
  cases ev with
  | observe claimed extra =>
      by_cases hfork : claimed.size = st.head.size
          ∧ claimed.root ≠ st.head.root
      · rw [stepWitness_equivocation hfork.1 hfork.2]
        simp
      · by_cases hacc : st.head.size < claimed.size
            ∧ extra.length
              = claimed.size - st.head.size
            ∧ verifyConsistency st.head.root claimed.root
                extra = true
        · rw [stepWitness_extends hacc.1 hacc.2.1 hacc.2.2]
          simp
        · have : stepWitness st (.observe claimed extra)
              = st := by
            simp [stepWitness, hfork, hacc]
          rw [this]
          simp

/-- Streams compose. -/
theorem runWitness_append (st : WitnessState)
    (evs₁ evs₂ : List WitnessEvent) :
    runWitness st (evs₁ ++ evs₂)
      = runWitness (runWitness st evs₁) evs₂ := by
  simp [runWitness, List.foldl_append]

/-- Over any stream the accepted size never decreases. -/
theorem runWitness_size_mono (st : WitnessState)
    (evs : List WitnessEvent) :
    st.head.size ≤ (runWitness st evs).head.size := by
  induction evs generalizing st with
  | nil => simp [runWitness]
  | cons ev rest ih =>
      have h1 := stepWitness_size_mono st ev
      have h2 := ih (st := stepWitness st ev)
      simp only [runWitness, List.foldl_cons] at h2 ⊢
      omega

/-- Over any stream alarms grow by at most one per event. -/
theorem runWitness_alarms_le (st : WitnessState)
    (evs : List WitnessEvent) :
    (runWitness st evs).alarms
      ≤ st.alarms + evs.length := by
  induction evs generalizing st with
  | nil => simp [runWitness]
  | cons ev rest ih =>
      have h1 := (stepWitness_alarms_bounds st ev).2
      have h2 := ih (st := stepWitness st ev)
      simp only [runWitness, List.foldl_cons,
        List.length_cons] at h2 ⊢
      omega

/-- Replaying the same forked checkpoint alarms every time
    and never moves the witness: persistence cannot wear
    the gate down. -/
theorem runWitness_fork_replay {st : WitnessState}
    {claimed : TreeHead} {extra : List Nat} (n : Nat)
    (hsize : claimed.size = st.head.size)
    (hroot : claimed.root ≠ st.head.root) :
    runWitness st
        (List.replicate n (.observe claimed extra))
      = ⟨st.head, st.alarms + n⟩ := by
  induction n generalizing st with
  | zero => simp [runWitness]
  | succ n ih =>
      have hstep := stepWitness_equivocation (st := st)
        (claimed := claimed) (extra := extra) hsize hroot
      simp only [List.replicate_succ, runWitness,
        List.foldl_cons, hstep]
      have := ih (st := ⟨st.head, st.alarms + 1⟩) hsize hroot
      simp only [runWitness] at this
      rw [this]
      congr 1
      omega

/-- Concrete instance: witness at history `[20, 10]`.
    The honest extension to `[30, 20, 10]` with proof `[30]`
    is accepted; the same-size fork `[99, 10]` alarms and
    is not adopted; a rollback to `[10]` and an unproved
    jump to `[40, 30, 20, 10]` with a wrong proof are both
    inert — all checked by `decide`. -/
example :
    stepWitness ⟨treeHeadOf [20, 10], 0⟩
        (.observe (treeHeadOf [30, 20, 10]) [30])
      = ⟨treeHeadOf [30, 20, 10], 0⟩ := by decide

example :
    stepWitness ⟨treeHeadOf [20, 10], 0⟩
        (.observe (treeHeadOf [99, 10]) [])
      = ⟨treeHeadOf [20, 10], 1⟩ := by decide

example :
    stepWitness ⟨treeHeadOf [20, 10], 0⟩
        (.observe (treeHeadOf [10]) [])
      = ⟨treeHeadOf [20, 10], 0⟩ := by decide

example :
    stepWitness ⟨treeHeadOf [20, 10], 0⟩
        (.observe (treeHeadOf [40, 30, 20, 10]) [41, 30])
      = ⟨treeHeadOf [20, 10], 0⟩ := by decide

example :
    verifyConsistency (logRoot [20, 10])
      (logRoot [99, 10]) [] = false := by decide
