import SequenceGate

/-! Phase 48: version gate — optimistic concurrency (CAS).

Phases 45–47 stop stale-by-time, replayed, and reordered work,
but none stops the classic *lost update*: two proposers both
read state version `v`, both compute a change against it, and
both land — the second silently overwriting a state its author
never saw. This phase puts a state version inside the gate:

* each proposal carries the `baseVersion` it was computed
  against; it is considered only if that is exactly the
  gate's current version, otherwise it is a total no-op
  (`stepVersioned_stale`) — too old (someone else landed
  first) or from the future, it makes no difference;
* the version advances by exactly one when, and only when, a
  proposal actually lands (`stepVersioned_accepts`,
  `runVersioned_version_eq` — final version = start + number
  accepted). Unlike Phase 47's sequence counter, a refused
  unsafe proposal does NOT move the version
  (`stepVersioned_rejects_unsafe`): the state did not change,
  so other proposals based on the same version are still
  honestly based, and one bad proposal cannot invalidate
  everyone else's work;
* the lost update is impossible by construction
  (`stepVersioned_no_lost_update`): of two proposals both
  based on `v`, once the first lands the second is stale and
  inert — the second writer must re-read and recompute;
* a stream based entirely on versions older than the current
  one changes nothing at any length
  (`runVersioned_all_outdated`), since the version never
  rewinds (`runVersioned_version_bounds`);
* a fresh proposal behaves exactly like the Phase 29 gate on
  state, plus the version bump iff it lands
  (`stepVersioned_fresh_eq_stepGated`), so honest
  read-modify-write work costs nothing;
* any versioned stream preserves the invariant
  (`runVersioned_preserves`) and streams compose over
  concatenation (`runVersioned_append`, checkpoint shape —
  the checkpoint carries the version, so resuming cannot
  rewind it and resurrect stale bases).

Honest scope: base versions are caller-supplied numbers; this
proves the compare-and-swap rule over those numbers, not that
a proposer really read the state at that version, and there
is no retry/fairness claim — a stale writer is refused, not
queued, and under contention could starve. Liveness is the
caller's problem; safety (no lost update, invariant intact)
is the gate's.
-/

/-- A proposal carrying the state version it was computed
    against. -/
structure VersionedProposal (P : Type) where
  baseVersion : Nat
  proposal : P
deriving Repr, DecidableEq

/-- The version gate, one step (compare-and-swap): the
    proposal is considered only if its base version is the
    current version; then it lands iff the resulting state
    satisfies the invariant, and only a landing proposal
    advances the version. Stale/future bases and unsafe
    proposals are total no-ops that leave the version alone. -/
def stepVersioned {α P : Type} (sys : GateSystem α P)
    (version : Nat) (s : α) (q : VersionedProposal P) :
    Nat × α :=
  if q.baseVersion = version then
    if sys.invariant (sys.step s q.proposal) then
      (version + 1, sys.step s q.proposal)
    else
      (version, s)
  else
    (version, s)

/-- Stale (or future-based) work is a total no-op and does not
    move the version, however safe it would have been: it was
    computed against a state that is not the current one. -/
theorem stepVersioned_stale {α P : Type} (sys : GateSystem α P)
    (version : Nat) (s : α) (q : VersionedProposal P)
    (hbase : q.baseVersion ≠ version) :
    stepVersioned sys version s q = (version, s) := by
  simp [stepVersioned, hbase]

/-- Fresh, safe work is accepted exactly as proposed, and the
    version advances past the base it was computed against. -/
theorem stepVersioned_accepts {α P : Type}
    (sys : GateSystem α P) (version : Nat) (s : α)
    (q : VersionedProposal P)
    (hbase : q.baseVersion = version)
    (hsafe : sys.invariant (sys.step s q.proposal) = true) :
    stepVersioned sys version s q
      = (version + 1, sys.step s q.proposal) := by
  simp [stepVersioned, hbase, hsafe]

/-- Fresh but unsafe work is refused — being based on the
    current state cannot approve an invariant violation — and
    the version does NOT move: the state is unchanged, so
    other proposals based on this version remain honestly
    based (contrast Phase 47, where the sequence number is
    consumed either way). -/
theorem stepVersioned_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (version : Nat) (s : α)
    (q : VersionedProposal P)
    (hbase : q.baseVersion = version)
    (hunsafe : sys.invariant (sys.step s q.proposal) = false) :
    stepVersioned sys version s q = (version, s) := by
  simp [stepVersioned, hbase, hunsafe]

/-- The lost update is impossible: of two proposals both based
    on the same version, once the first lands, the second is
    stale and a total no-op — it cannot overwrite a state its
    author never saw, however safe it looks. -/
theorem stepVersioned_no_lost_update {α P : Type}
    (sys : GateSystem α P) (version : Nat) (s : α)
    (q₁ q₂ : VersionedProposal P)
    (h₁ : q₁.baseVersion = version)
    (h₂ : q₂.baseVersion = version)
    (hsafe : sys.invariant (sys.step s q₁.proposal) = true) :
    stepVersioned sys (stepVersioned sys version s q₁).1
        (stepVersioned sys version s q₁).2 q₂
      = (version + 1, sys.step s q₁.proposal) := by
  rw [stepVersioned_accepts sys version s q₁ h₁ hsafe]
  exact stepVersioned_stale sys (version + 1)
    (sys.step s q₁.proposal) q₂ (by omega)

/-- A fresh proposal is exactly the Phase 29 gate on state,
    with the version bumped iff it lands: honest
    read-modify-write work costs nothing. -/
theorem stepVersioned_fresh_eq_stepGated {α P : Type}
    (sys : GateSystem α P) (version : Nat) (s : α)
    (q : VersionedProposal P)
    (hbase : q.baseVersion = version) :
    (stepVersioned sys version s q).2
      = stepGated sys s q.proposal := by
  by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
  · rw [stepVersioned_accepts sys version s q hbase hsafe,
      stepGated_accepts_safe sys s q.proposal hsafe]
  · have hfalse :
        sys.invariant (sys.step s q.proposal) = false := by
      simpa [Bool.not_eq_true] using hsafe
    rw [stepVersioned_rejects_unsafe sys version s q hbase hfalse,
      stepGated_rejects_unsafe sys s q.proposal hfalse]

/-- One versioned step moves the version by at most one and
    never rewinds it. -/
theorem stepVersioned_version {α P : Type}
    (sys : GateSystem α P) (version : Nat) (s : α)
    (q : VersionedProposal P) :
    (stepVersioned sys version s q).1 = version
      ∨ (stepVersioned sys version s q).1 = version + 1 := by
  by_cases hbase : q.baseVersion = version
  · by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
    · rw [stepVersioned_accepts sys version s q hbase hsafe]
      exact Or.inr rfl
    · rw [stepVersioned_rejects_unsafe sys version s q hbase
        (by simpa [Bool.not_eq_true] using hsafe)]
      exact Or.inl rfl
  · rw [stepVersioned_stale sys version s q hbase]
    exact Or.inl rfl

/-- One versioned step never breaks the invariant. -/
theorem stepVersioned_preserves {α P : Type}
    (sys : GateSystem α P) (version : Nat) (s : α)
    (q : VersionedProposal P)
    (h : sys.invariant s = true) :
    sys.invariant (stepVersioned sys version s q).2 = true := by
  by_cases hbase : q.baseVersion = version
  · by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
    · rw [stepVersioned_accepts sys version s q hbase hsafe]
      exact hsafe
    · rw [stepVersioned_rejects_unsafe sys version s q hbase
        (by simpa [Bool.not_eq_true] using hsafe)]
      exact h
  · rw [stepVersioned_stale sys version s q hbase]; exact h

/-- Run a whole versioned proposal list through the gate. -/
def runVersioned {α P : Type} (sys : GateSystem α P) :
    Nat -> α -> List (VersionedProposal P) -> Nat × α
  | version, s, [] => (version, s)
  | version, s, q :: rest =>
      let r := stepVersioned sys version s q
      runVersioned sys r.1 r.2 rest

/-- How many proposals in a versioned stream actually land. -/
def versionAcceptedCount {α P : Type} (sys : GateSystem α P) :
    Nat -> α -> List (VersionedProposal P) -> Nat
  | _, _, [] => 0
  | version, s, q :: rest =>
      (if q.baseVersion = version
          ∧ sys.invariant (sys.step s q.proposal) = true
       then 1 else 0)
      + versionAcceptedCount sys
          (stepVersioned sys version s q).1
          (stepVersioned sys version s q).2 rest

/-- Headline: ANY versioned stream, however stale or
    adversarial, preserves the invariant. -/
theorem runVersioned_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (VersionedProposal P)) (version : Nat) (s : α),
    sys.invariant s = true ->
    sys.invariant (runVersioned sys version s qs).2 = true := by
  intro qs
  induction qs with
  | nil => intro version s h; exact h
  | cons q rest ih =>
      intro version s h
      show sys.invariant
        (runVersioned sys (stepVersioned sys version s q).1
          (stepVersioned sys version s q).2 rest).2 = true
      exact ih _ _ (stepVersioned_preserves sys version s q h)

/-- The version counts landings exactly: final version =
    start + number accepted. Refusals — stale or unsafe —
    never inflate it, so the version is a faithful count of
    state changes, not of attempts. -/
theorem runVersioned_version_eq {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (VersionedProposal P)) (version : Nat) (s : α),
    (runVersioned sys version s qs).1
      = version + versionAcceptedCount sys version s qs := by
  intro qs
  induction qs with
  | nil => intro version s; simp [runVersioned, versionAcceptedCount]
  | cons q rest ih =>
      intro version s
      show (runVersioned sys (stepVersioned sys version s q).1
              (stepVersioned sys version s q).2 rest).1
            = version + versionAcceptedCount sys version s (q :: rest)
      rw [ih (stepVersioned sys version s q).1
        (stepVersioned sys version s q).2]
      show (stepVersioned sys version s q).1
            + versionAcceptedCount sys
                (stepVersioned sys version s q).1
                (stepVersioned sys version s q).2 rest
          = version
            + ((if q.baseVersion = version
                  ∧ sys.invariant (sys.step s q.proposal) = true
                then 1 else 0)
               + versionAcceptedCount sys
                   (stepVersioned sys version s q).1
                   (stepVersioned sys version s q).2 rest)
      by_cases hbase : q.baseVersion = version
      · by_cases hsafe :
            sys.invariant (sys.step s q.proposal) = true
        · rw [stepVersioned_accepts sys version s q hbase hsafe]
          simp [hbase, hsafe]
          omega
        · have hfalse :
              sys.invariant (sys.step s q.proposal) = false := by
            simpa [Bool.not_eq_true] using hsafe
          rw [stepVersioned_rejects_unsafe sys version s q
            hbase hfalse]
          simp [hbase, hfalse]
      · rw [stepVersioned_stale sys version s q hbase]
        simp [hbase]

/-- A stream based entirely on versions older than the
    current one changes nothing and moves nothing, at any
    length: every base stays outdated because the version
    never rewinds. -/
theorem runVersioned_all_outdated {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (VersionedProposal P)) (version : Nat) (s : α),
    (∀ q ∈ qs, q.baseVersion < version) ->
    runVersioned sys version s qs = (version, s) := by
  intro qs
  induction qs with
  | nil => intro version s _; rfl
  | cons q rest ih =>
      intro version s hall
      have hq : q.baseVersion < version := hall q (by simp)
      have hrest : ∀ q' ∈ rest, q'.baseVersion < version :=
        fun q' hq' => hall q' (by simp [hq'])
      show runVersioned sys (stepVersioned sys version s q).1
            (stepVersioned sys version s q).2 rest = (version, s)
      rw [stepVersioned_stale sys version s q (by omega)]
      exact ih version s hrest

/-- The version never rewinds and advances by at most one per
    proposal: after any stream it lies between the start and
    start + length. -/
theorem runVersioned_version_bounds {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (VersionedProposal P)) (version : Nat) (s : α),
    version ≤ (runVersioned sys version s qs).1
      ∧ (runVersioned sys version s qs).1
        ≤ version + qs.length := by
  intro qs
  induction qs with
  | nil => intro version s; exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  | cons q rest ih =>
      intro version s
      show version ≤ (runVersioned sys
              (stepVersioned sys version s q).1
              (stepVersioned sys version s q).2 rest).1
            ∧ (runVersioned sys (stepVersioned sys version s q).1
                (stepVersioned sys version s q).2 rest).1
              ≤ version + (q :: rest).length
      have hstep := stepVersioned_version sys version s q
      have hrest := ih (stepVersioned sys version s q).1
        (stepVersioned sys version s q).2
      simp only [List.length_cons]
      rcases hstep with h | h <;> omega

/-- Streams compose over concatenation (checkpoint shape).
    The checkpoint carries the version, so resuming a stream
    cannot rewind it and let a stale base land. -/
theorem runVersioned_append {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs₁ qs₂ : List (VersionedProposal P)) (version : Nat)
      (s : α),
    runVersioned sys version s (qs₁ ++ qs₂)
      = runVersioned sys (runVersioned sys version s qs₁).1
          (runVersioned sys version s qs₁).2 qs₂ := by
  intro qs₁
  induction qs₁ with
  | nil => intro qs₂ version s; rfl
  | cons q rest ih =>
      intro qs₂ version s
      show runVersioned sys (stepVersioned sys version s q).1
            (stepVersioned sys version s q).2 (rest ++ qs₂)
          = runVersioned sys
              (runVersioned sys (stepVersioned sys version s q).1
                (stepVersioned sys version s q).2 rest).1
              (runVersioned sys (stepVersioned sys version s q).1
                (stepVersioned sys version s q).2 rest).2 qs₂
      exact ih qs₂ (stepVersioned sys version s q).1
        (stepVersioned sys version s q).2

/-! Concrete instance on the Phase 29 inventory domain, stock
    10 at version 0: `sell 5` based on version 0 lands (stock
    5, version 1); a `restock 100` also based on version 0 —
    computed before the sale — is now stale and refused, so
    it cannot overwrite the sale (no lost update); an
    oversell based on the current version 1 is refused by
    the invariant and does not move the version, so
    `restock 2` based on version 1 still lands (stock 7,
    version 2); a proposal based on future version 5 is
    refused. Checked by `decide`. -/

example :
    runVersioned inventorySystem 0 ⟨10, 0⟩
      [⟨0, InvOp.sell 5⟩,       -- fresh + safe: lands (5, v1)
       ⟨0, InvOp.restock 100⟩,  -- stale base: refused
       ⟨1, InvOp.sell 999⟩,     -- fresh, unsafe: refused, v stays
       ⟨1, InvOp.restock 2⟩,    -- still fresh: lands (7, v2)
       ⟨5, InvOp.sell 1⟩]       -- future base: refused
      = (2, ⟨7, 0⟩) := by decide

example :
    runVersioned inventorySystem 5 ⟨10, 0⟩
      [⟨0, InvOp.sell 5⟩, ⟨3, InvOp.restock 100⟩,
       ⟨4, InvOp.sell 1⟩]
      = (5, ⟨10, 0⟩) := by decide
