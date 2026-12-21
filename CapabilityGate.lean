import VersionGate

/-! Phase 49: capability gate — scoped, revocable permissions.

Phases 43–44 check *who approved* a proposal (a distinct
approver, a quorum), but none checks *what the proposer is
allowed to do at all*: a proposer trusted only to sell can
still restock, reserve, or ship, as long as the result is
invariant-safe. This phase puts capabilities inside the gate:

* the gate holds a set of currently granted capability
  numbers; a proposal carries the capability it exercises and
  is considered only if that capability is currently granted,
  otherwise it is a total no-op (`stepCap_ungranted`) however
  safe it would have been;
* `grant` and `revoke` are events in the same stream, so
  permission changes are ordered against proposals exactly
  as they arrive — there is no side channel that can widen
  or narrow access between two proposals unnoticed;
* revocation bites immediately (`stepCap_revoked_never_lands`):
  once a capability is revoked, the very next proposal
  exercising it is inert, and revoking one capability never
  disturbs the others (`stepCap_revoke_other_mem`);
* a capability cannot override the invariant
  (`stepCap_rejects_unsafe`): being allowed to act is not
  being allowed to break safety — both checks must pass;
* granting is idempotent and the granted set never gains a
  duplicate (`stepCap_grant_idempotent`, `runCap_nodup`), so
  a double grant cannot later survive a single revoke;
* a granted proposal is exactly the Phase 29 gate on state
  (`stepCap_granted_eq_stepGated`), a stream of proposals
  exercising only ungranted capabilities changes nothing at
  any length (`runCap_all_ungranted`), any event stream
  preserves the invariant (`runCap_preserves`), and streams
  compose over concatenation (`runCap_append`, checkpoint
  shape — the checkpoint carries the granted set, so resuming
  cannot resurrect a revoked capability).

Honest scope: capabilities are caller-supplied numbers in an
in-model list. This proves the grant/revoke/exercise rule
over those numbers, not that a proposer really holds the
capability it names (no unforgeable tokens, signatures, or
identity binding), and grant/revoke events are trusted
inputs — who may issue them is the caller's authorisation
problem, one level up.
-/

/-- One event in a capability-gated stream: grant a
    capability, revoke one, or propose a change exercising
    one. -/
inductive CapEvent (P : Type) where
  | grant (cap : Nat)
  | revoke (cap : Nat)
  | propose (cap : Nat) (proposal : P)
deriving Repr, DecidableEq

/-- The capability gate, one step. Granting an already-held
    capability changes nothing (no duplicates); revoking
    removes every trace of it; a proposal lands iff its
    capability is currently granted AND the resulting state
    satisfies the invariant. Every other event leaves the
    state untouched, and proposals never change the granted
    set. -/
def stepCap {α P : Type} (sys : GateSystem α P)
    (granted : List Nat) (s : α) : CapEvent P -> List Nat × α
  | .grant c =>
      (if c ∈ granted then granted else c :: granted, s)
  | .revoke c =>
      (granted.filter (fun x => x != c), s)
  | .propose c p =>
      if c ∈ granted then
        if sys.invariant (sys.step s p) then
          (granted, sys.step s p)
        else
          (granted, s)
      else
        (granted, s)

/-- Granting a capability the gate already holds is a total
    no-op: the granted set gains no duplicate that a later
    single revoke would leave behind. -/
theorem stepCap_grant_idempotent {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (c : Nat) (h : c ∈ granted) :
    stepCap sys granted s (.grant c) = (granted, s) := by
  simp [stepCap, h]

/-- After a grant, the capability is held. -/
theorem stepCap_grant_mem {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (c : Nat) :
    c ∈ (stepCap sys granted s (.grant c)).1 := by
  by_cases h : c ∈ granted <;> simp [stepCap, h]

/-- After a revoke, the capability is gone — every copy. -/
theorem stepCap_revoke_not_mem {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (c : Nat) :
    c ∉ (stepCap sys granted s (.revoke c)).1 := by
  simp [stepCap]

/-- Revoking one capability never disturbs another: a
    different held capability is still held afterwards. -/
theorem stepCap_revoke_other_mem {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (c d : Nat) (hd : d ∈ granted) (hdc : d ≠ c) :
    d ∈ (stepCap sys granted s (.revoke c)).1 := by
  simp [stepCap, hd, hdc]

/-- Ungranted work is a total no-op, however safe it would
    have been: permission is checked before safety, and
    failing either check refuses the proposal whole. -/
theorem stepCap_ungranted {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (c : Nat) (p : P) (h : c ∉ granted) :
    stepCap sys granted s (.propose c p) = (granted, s) := by
  simp [stepCap, h]

/-- Granted, safe work is accepted exactly as proposed, and
    exercising a capability does not consume it. -/
theorem stepCap_accepts {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (c : Nat) (p : P) (hcap : c ∈ granted)
    (hsafe : sys.invariant (sys.step s p) = true) :
    stepCap sys granted s (.propose c p)
      = (granted, sys.step s p) := by
  simp [stepCap, hcap, hsafe]

/-- Granted but unsafe work is refused: holding a capability
    authorises acting, not breaking the invariant. -/
theorem stepCap_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (c : Nat) (p : P) (hcap : c ∈ granted)
    (hunsafe : sys.invariant (sys.step s p) = false) :
    stepCap sys granted s (.propose c p) = (granted, s) := by
  simp [stepCap, hcap, hunsafe]

/-- Revocation bites immediately: once a capability is
    revoked, the next proposal exercising it is inert,
    however safe — there is no grace window in which
    yesterday's permission still lands. -/
theorem stepCap_revoked_never_lands {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (c : Nat) (p : P) :
    stepCap sys (stepCap sys granted s (.revoke c)).1
        (stepCap sys granted s (.revoke c)).2 (.propose c p)
      = ((stepCap sys granted s (.revoke c)).1, s) := by
  have h := stepCap_ungranted sys
    (granted.filter (fun x => x != c)) s c p (by simp)
  simp [stepCap]

/-- A granted proposal is exactly the Phase 29 gate on
    state: holding the right capability costs honest work
    nothing. -/
theorem stepCap_granted_eq_stepGated {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (c : Nat) (p : P) (hcap : c ∈ granted) :
    (stepCap sys granted s (.propose c p)).2
      = stepGated sys s p := by
  by_cases hsafe : sys.invariant (sys.step s p) = true
  · rw [stepCap_accepts sys granted s c p hcap hsafe,
      stepGated_accepts_safe sys s p hsafe]
  · have hfalse :
        sys.invariant (sys.step s p) = false := by
      simpa [Bool.not_eq_true] using hsafe
    rw [stepCap_rejects_unsafe sys granted s c p hcap hfalse,
      stepGated_rejects_unsafe sys s p hfalse]

/-- One capability step never breaks the invariant. -/
theorem stepCap_preserves {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (e : CapEvent P) (h : sys.invariant s = true) :
    sys.invariant (stepCap sys granted s e).2 = true := by
  cases e with
  | grant c => simpa [stepCap] using h
  | revoke c => simpa [stepCap] using h
  | propose c p =>
      by_cases hcap : c ∈ granted
      · by_cases hsafe : sys.invariant (sys.step s p) = true
        · rw [stepCap_accepts sys granted s c p hcap hsafe]
          exact hsafe
        · rw [stepCap_rejects_unsafe sys granted s c p hcap
            (by simpa [Bool.not_eq_true] using hsafe)]
          exact h
      · rw [stepCap_ungranted sys granted s c p hcap]; exact h

/-- One capability step never introduces a duplicate into a
    duplicate-free granted set. -/
theorem stepCap_nodup {α P : Type}
    (sys : GateSystem α P) (granted : List Nat) (s : α)
    (e : CapEvent P) (h : granted.Nodup) :
    (stepCap sys granted s e).1.Nodup := by
  cases e with
  | grant c =>
      by_cases hc : c ∈ granted
      · simpa [stepCap, hc] using h
      · simp only [stepCap, hc, ite_false]
        exact List.nodup_cons.mpr ⟨hc, h⟩
  | revoke c =>
      exact h.filter _
  | propose c p =>
      by_cases hcap : c ∈ granted
      · by_cases hsafe : sys.invariant (sys.step s p) = true
        · rw [stepCap_accepts sys granted s c p hcap hsafe]
          exact h
        · rw [stepCap_rejects_unsafe sys granted s c p hcap
            (by simpa [Bool.not_eq_true] using hsafe)]
          exact h
      · rw [stepCap_ungranted sys granted s c p hcap]; exact h

/-- Run a whole capability event list through the gate. -/
def runCap {α P : Type} (sys : GateSystem α P) :
    List Nat -> α -> List (CapEvent P) -> List Nat × α
  | granted, s, [] => (granted, s)
  | granted, s, e :: rest =>
      let r := stepCap sys granted s e
      runCap sys r.1 r.2 rest

/-- Headline: ANY capability event stream — grants, revokes
    and proposals in any order, however adversarial —
    preserves the invariant. -/
theorem runCap_preserves {α P : Type}
    (sys : GateSystem α P) :
    ∀ (es : List (CapEvent P)) (granted : List Nat) (s : α),
    sys.invariant s = true ->
    sys.invariant (runCap sys granted s es).2 = true := by
  intro es
  induction es with
  | nil => intro granted s h; exact h
  | cons e rest ih =>
      intro granted s h
      show sys.invariant
        (runCap sys (stepCap sys granted s e).1
          (stepCap sys granted s e).2 rest).2 = true
      exact ih _ _ (stepCap_preserves sys granted s e h)

/-- The granted set stays duplicate-free over any stream, so
    one revoke always suffices to remove a capability. -/
theorem runCap_nodup {α P : Type}
    (sys : GateSystem α P) :
    ∀ (es : List (CapEvent P)) (granted : List Nat) (s : α),
    granted.Nodup -> (runCap sys granted s es).1.Nodup := by
  intro es
  induction es with
  | nil => intro granted s h; exact h
  | cons e rest ih =>
      intro granted s h
      show (runCap sys (stepCap sys granted s e).1
          (stepCap sys granted s e).2 rest).1.Nodup
      exact ih _ _ (stepCap_nodup sys granted s e h)

/-- A stream of proposals exercising only capabilities the
    gate does not hold changes nothing and grants nothing,
    at any length. -/
theorem runCap_all_ungranted {α P : Type}
    (sys : GateSystem α P) :
    ∀ (es : List (CapEvent P)) (granted : List Nat) (s : α),
    (∀ e ∈ es, ∃ c p, e = CapEvent.propose c p
      ∧ c ∉ granted) ->
    runCap sys granted s es = (granted, s) := by
  intro es
  induction es with
  | nil => intro granted s _; rfl
  | cons e rest ih =>
      intro granted s hall
      obtain ⟨c, p, rfl, hc⟩ := hall e (by simp)
      have hrest : ∀ e' ∈ rest, ∃ c' p',
          e' = CapEvent.propose c' p' ∧ c' ∉ granted :=
        fun e' he' => hall e' (by simp [he'])
      show runCap sys
            (stepCap sys granted s (.propose c p)).1
            (stepCap sys granted s (.propose c p)).2 rest
          = (granted, s)
      rw [stepCap_ungranted sys granted s c p hc]
      exact ih granted s hrest

/-- Streams compose over concatenation (checkpoint shape).
    The checkpoint carries the granted set, so resuming a
    stream cannot resurrect a revoked capability. -/
theorem runCap_append {α P : Type}
    (sys : GateSystem α P) :
    ∀ (es₁ es₂ : List (CapEvent P)) (granted : List Nat)
      (s : α),
    runCap sys granted s (es₁ ++ es₂)
      = runCap sys (runCap sys granted s es₁).1
          (runCap sys granted s es₁).2 es₂ := by
  intro es₁
  induction es₁ with
  | nil => intro es₂ granted s; rfl
  | cons e rest ih =>
      intro es₂ granted s
      show runCap sys (stepCap sys granted s e).1
            (stepCap sys granted s e).2 (rest ++ es₂)
          = runCap sys
              (runCap sys (stepCap sys granted s e).1
                (stepCap sys granted s e).2 rest).1
              (runCap sys (stepCap sys granted s e).1
                (stepCap sys granted s e).2 rest).2 es₂
      exact ih es₂ (stepCap sys granted s e).1
        (stepCap sys granted s e).2

/-! Concrete instance on the Phase 29 inventory domain, stock
    10, capability 1 = sell, capability 2 = restock, only
    sell granted at the start: a restock exercising the
    ungranted capability 2 is refused however safe; a sale
    under capability 1 lands (stock 5); granting capability
    2 lets a restock land (stock 7); revoking capability 1
    makes the next sale inert; and an oversell under the
    still-granted capability 2 is refused by the invariant
    — permission does not override safety. Ends with granted
    [2], stock 7, checked by `decide`. A double grant of
    capability 2 followed by one revoke leaves it unheld. -/

example :
    runCap inventorySystem [1] ⟨10, 0⟩
      [.propose 2 (InvOp.restock 100),  -- ungranted: refused
       .propose 1 (InvOp.sell 5),       -- granted + safe: lands
       .grant 2,
       .propose 2 (InvOp.restock 2),    -- now granted: lands
       .revoke 1,
       .propose 1 (InvOp.sell 1),       -- revoked: refused
       .propose 2 (InvOp.sell 999)]     -- granted, unsafe: refused
      = ([2], ⟨7, 0⟩) := by decide

example :
    runCap inventorySystem [] ⟨10, 0⟩
      [.grant 2, .grant 2, .revoke 2,
       .propose 2 (InvOp.restock 5)]
      = ([], ⟨10, 0⟩) := by decide
