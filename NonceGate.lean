import DeadlineGate

/-! Phase 46: nonce gate — a proposal can land at most once.

Phase 45 stops *stale* work: after its deadline a proposal is
inert. But inside its deadline window the same approved proposal
can be submitted twice — a retried request, a duplicated queue
message, a replayed approval — and a plain gate would apply it
twice (sell 5, sell 5 again). This phase puts an idempotency
nonce inside the gate:

* each proposal carries a `nonce`; the gate remembers every nonce
  it has seen, and a proposal whose nonce is already seen is a
  total no-op (`stepNonce_replay`), whatever its contents — the
  same nonce with a *different* proposal is still a replay;
* a fresh nonce is consumed on first sight, whether the proposal
  lands or is refused as unsafe (`stepNonce_rejects_unsafe`
  burns the nonce), so a refused attempt cannot be retried
  under the same identity — a genuine retry must mint a new
  nonce, which is exactly the idempotency-key contract;
* freshness never overrides the invariant: fresh but unsafe
  work is refused (`stepNonce_rejects_unsafe`), and fresh safe
  work lands verbatim (`stepNonce_accepts`);
* a stream whose nonces are all already seen changes nothing
  and records nothing (`runNonce_all_seen`) — replaying a whole
  processed stream is inert at any length;
* the seen-set only grows (`runNonce_seen_mono`), never gains a
  duplicate (`runNonce_seen_nodup`), and grows by at most the
  stream length (`runNonce_seen_length_le`);
* when every nonce is fresh and pairwise distinct, the nonce
  gate is exactly the Phase 29 gate on state
  (`runNonce_eq_runGated_of_fresh`), so honest unique work
  costs nothing;
* any nonce stream preserves the invariant
  (`runNonce_preserves`) and streams compose over concatenation
  (`runNonce_append`, checkpoint shape — the checkpoint carries
  the seen-set, so resuming cannot forget a spent nonce).

Honest scope: nonces are caller-supplied numbers and the
seen-set is an in-model list. This proves the at-most-once rule
over those numbers — not that nonces are unguessable, that the
seen-set survives a crash (that is the checkpoint's job to
persist), or that two different nonces are not the same intent
submitted twice. Distinct nonces are distinct proposals here.
-/

/-- A proposal carrying its idempotency nonce. -/
structure NonceProposal (P : Type) where
  nonce : Nat
  proposal : P
deriving Repr, DecidableEq

/-- The nonce gate, one step: a seen nonce is a total no-op;
    a fresh nonce is recorded, and the proposal lands iff the
    resulting state satisfies the invariant. -/
def stepNonce {α P : Type} (sys : GateSystem α P)
    (seen : List Nat) (s : α) (q : NonceProposal P) :
    List Nat × α :=
  if q.nonce ∈ seen then
    (seen, s)
  else if sys.invariant (sys.step s q.proposal) then
    (q.nonce :: seen, sys.step s q.proposal)
  else
    (q.nonce :: seen, s)

/-- Replay is a total no-op, whatever the proposal would do:
    the same nonce can never land twice. -/
theorem stepNonce_replay {α P : Type} (sys : GateSystem α P)
    (seen : List Nat) (s : α) (q : NonceProposal P)
    (hseen : q.nonce ∈ seen) :
    stepNonce sys seen s q = (seen, s) := by
  simp [stepNonce, hseen]

/-- Fresh, safe work is accepted exactly as proposed, and its
    nonce is recorded. -/
theorem stepNonce_accepts {α P : Type} (sys : GateSystem α P)
    (seen : List Nat) (s : α) (q : NonceProposal P)
    (hfresh : q.nonce ∉ seen)
    (hsafe : sys.invariant (sys.step s q.proposal) = true) :
    stepNonce sys seen s q
      = (q.nonce :: seen, sys.step s q.proposal) := by
  simp [stepNonce, hfresh, hsafe]

/-- Fresh but unsafe work is refused — freshness cannot approve
    an invariant violation — and the nonce is still burned, so
    the same identity cannot be retried. -/
theorem stepNonce_rejects_unsafe {α P : Type}
    (sys : GateSystem α P) (seen : List Nat) (s : α)
    (q : NonceProposal P)
    (hfresh : q.nonce ∉ seen)
    (hunsafe : sys.invariant (sys.step s q.proposal) = false) :
    stepNonce sys seen s q = (q.nonce :: seen, s) := by
  simp [stepNonce, hfresh, hunsafe]

/-- One nonce step never breaks the invariant. -/
theorem stepNonce_preserves {α P : Type} (sys : GateSystem α P)
    (seen : List Nat) (s : α) (q : NonceProposal P)
    (h : sys.invariant s = true) :
    sys.invariant (stepNonce sys seen s q).2 = true := by
  by_cases hseen : q.nonce ∈ seen
  · rw [stepNonce_replay sys seen s q hseen]; exact h
  · by_cases hsafe : sys.invariant (sys.step s q.proposal) = true
    · rw [stepNonce_accepts sys seen s q hseen hsafe]; exact hsafe
    · rw [stepNonce_rejects_unsafe sys seen s q hseen
        (by simpa [Bool.not_eq_true] using hsafe)]; exact h

/-- Run a whole nonce proposal list through the gate. -/
def runNonce {α P : Type} (sys : GateSystem α P) :
    List Nat -> α -> List (NonceProposal P) -> List Nat × α
  | seen, s, [] => (seen, s)
  | seen, s, q :: rest =>
      let r := stepNonce sys seen s q
      runNonce sys r.1 r.2 rest

/-- Headline: ANY nonce stream, however adversarial, preserves
    the invariant. -/
theorem runNonce_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (NonceProposal P)) (seen : List Nat) (s : α),
    sys.invariant s = true ->
    sys.invariant (runNonce sys seen s qs).2 = true := by
  intro qs
  induction qs with
  | nil => intro seen s h; exact h
  | cons q rest ih =>
      intro seen s h
      show sys.invariant
        (runNonce sys (stepNonce sys seen s q).1
          (stepNonce sys seen s q).2 rest).2 = true
      exact ih _ _ (stepNonce_preserves sys seen s q h)

/-- Replaying a stream whose nonces are all already seen
    changes nothing and records nothing, at any length:
    a processed stream is inert when resubmitted whole. -/
theorem runNonce_all_seen {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (NonceProposal P)) (seen : List Nat) (s : α),
    (∀ q ∈ qs, q.nonce ∈ seen) ->
    runNonce sys seen s qs = (seen, s) := by
  intro qs
  induction qs with
  | nil => intro seen s _; rfl
  | cons q rest ih =>
      intro seen s hall
      have hq : q.nonce ∈ seen := hall q (by simp)
      have hrest : ∀ q' ∈ rest, q'.nonce ∈ seen :=
        fun q' hq' => hall q' (by simp [hq'])
      show runNonce sys (stepNonce sys seen s q).1
            (stepNonce sys seen s q).2 rest = (seen, s)
      rw [stepNonce_replay sys seen s q hq]
      exact ih seen s hrest

/-- The seen-set only grows: a spent nonce is never forgotten
    by running more proposals. -/
theorem runNonce_seen_mono {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (NonceProposal P)) (seen : List Nat) (s : α)
      (n : Nat), n ∈ seen -> n ∈ (runNonce sys seen s qs).1 := by
  intro qs
  induction qs with
  | nil => intro seen s n hn; exact hn
  | cons q rest ih =>
      intro seen s n hn
      show n ∈ (runNonce sys (stepNonce sys seen s q).1
        (stepNonce sys seen s q).2 rest).1
      apply ih
      by_cases hseen : q.nonce ∈ seen
      · rw [stepNonce_replay sys seen s q hseen]; exact hn
      · by_cases hsafe :
            sys.invariant (sys.step s q.proposal) = true
        · rw [stepNonce_accepts sys seen s q hseen hsafe]
          exact List.mem_cons_of_mem _ hn
        · rw [stepNonce_rejects_unsafe sys seen s q hseen
            (by simpa [Bool.not_eq_true] using hsafe)]
          exact List.mem_cons_of_mem _ hn

/-- The seen-set never gains a duplicate: starting duplicate-free,
    it stays duplicate-free however the stream repeats nonces. -/
theorem runNonce_seen_nodup {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (NonceProposal P)) (seen : List Nat) (s : α),
    seen.Nodup -> (runNonce sys seen s qs).1.Nodup := by
  intro qs
  induction qs with
  | nil => intro seen s h; exact h
  | cons q rest ih =>
      intro seen s h
      show (runNonce sys (stepNonce sys seen s q).1
        (stepNonce sys seen s q).2 rest).1.Nodup
      apply ih
      by_cases hseen : q.nonce ∈ seen
      · rw [stepNonce_replay sys seen s q hseen]; exact h
      · by_cases hsafe :
            sys.invariant (sys.step s q.proposal) = true
        · rw [stepNonce_accepts sys seen s q hseen hsafe]
          exact List.nodup_cons.mpr ⟨hseen, h⟩
        · rw [stepNonce_rejects_unsafe sys seen s q hseen
            (by simpa [Bool.not_eq_true] using hsafe)]
          exact List.nodup_cons.mpr ⟨hseen, h⟩

/-- The seen-set grows by at most one per proposal: replays
    record nothing, fresh nonces record exactly one. -/
theorem runNonce_seen_length_le {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (NonceProposal P)) (seen : List Nat) (s : α),
    (runNonce sys seen s qs).1.length
      ≤ seen.length + qs.length := by
  intro qs
  induction qs with
  | nil => intro seen s; exact Nat.le_add_right _ _
  | cons q rest ih =>
      intro seen s
      show (runNonce sys (stepNonce sys seen s q).1
            (stepNonce sys seen s q).2 rest).1.length
          ≤ seen.length + (q :: rest).length
      have hstep : (stepNonce sys seen s q).1.length
          ≤ seen.length + 1 := by
        by_cases hseen : q.nonce ∈ seen
        · rw [stepNonce_replay sys seen s q hseen]; simp
        · by_cases hsafe :
              sys.invariant (sys.step s q.proposal) = true
          · rw [stepNonce_accepts sys seen s q hseen hsafe]
            simp
          · rw [stepNonce_rejects_unsafe sys seen s q hseen
              (by simpa [Bool.not_eq_true] using hsafe)]
            simp
      have := ih (stepNonce sys seen s q).1
        (stepNonce sys seen s q).2
      simp only [List.length_cons] at this ⊢
      omega

/-- When every nonce is fresh and pairwise distinct, the nonce
    gate is exactly the Phase 29 gate on state, and the
    seen-set grows by exactly the stream length: honest unique
    work costs nothing. -/
theorem runNonce_eq_runGated_of_fresh {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (NonceProposal P)) (seen : List Nat) (s : α),
    (qs.map NonceProposal.nonce).Nodup ->
    (∀ q ∈ qs, q.nonce ∉ seen) ->
    (runNonce sys seen s qs).2
        = runGated sys s (qs.map NonceProposal.proposal)
      ∧ (runNonce sys seen s qs).1.length
        = seen.length + qs.length := by
  intro qs
  induction qs with
  | nil => intro seen s _ _; exact ⟨rfl, rfl⟩
  | cons q rest ih =>
      intro seen s hnodup hdisj
      have hq : q.nonce ∉ seen := hdisj q (by simp)
      rw [List.map_cons, List.nodup_cons] at hnodup
      have hrest_disj : ∀ q' ∈ rest,
          q'.nonce ∉ q.nonce :: seen := by
        intro q' hq' hmem
        rw [List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · exact hnodup.1 (List.mem_map.mpr ⟨q', hq', heq⟩)
        · exact hdisj q' (by simp [hq']) hmem
      have hstep_state : (stepNonce sys seen s q).2
          = stepGated sys s q.proposal := by
        by_cases hsafe :
            sys.invariant (sys.step s q.proposal) = true
        · rw [stepNonce_accepts sys seen s q hq hsafe,
            stepGated_accepts_safe sys s q.proposal hsafe]
        · have hfalse :
              sys.invariant (sys.step s q.proposal) = false := by
            simpa [Bool.not_eq_true] using hsafe
          rw [stepNonce_rejects_unsafe sys seen s q hq hfalse,
            stepGated_rejects_unsafe sys s q.proposal hfalse]
      have hstep_seen : (stepNonce sys seen s q).1
          = q.nonce :: seen := by
        by_cases hsafe :
            sys.invariant (sys.step s q.proposal) = true
        · rw [stepNonce_accepts sys seen s q hq hsafe]
        · rw [stepNonce_rejects_unsafe sys seen s q hq
            (by simpa [Bool.not_eq_true] using hsafe)]
      have hrest := ih (q.nonce :: seen)
        (stepGated sys s q.proposal) hnodup.2 hrest_disj
      constructor
      · show (runNonce sys (stepNonce sys seen s q).1
              (stepNonce sys seen s q).2 rest).2
            = runGated sys s
              ((q :: rest).map NonceProposal.proposal)
        rw [hstep_seen, hstep_state]
        show (runNonce sys (q.nonce :: seen)
              (stepGated sys s q.proposal) rest).2
            = runGated sys (stepGated sys s q.proposal)
              (rest.map NonceProposal.proposal)
        exact hrest.1
      · show (runNonce sys (stepNonce sys seen s q).1
              (stepNonce sys seen s q).2 rest).1.length
            = seen.length + (q :: rest).length
        rw [hstep_seen, hstep_state]
        have := hrest.2
        simp only [List.length_cons] at this ⊢
        omega

/-- Streams compose over concatenation (checkpoint shape).
    The checkpoint carries the seen-set, so resuming a stream
    cannot forget a spent nonce and let a replay land. -/
theorem runNonce_append {α P : Type} (sys : GateSystem α P) :
    ∀ (qs₁ qs₂ : List (NonceProposal P)) (seen : List Nat)
      (s : α),
    runNonce sys seen s (qs₁ ++ qs₂)
      = runNonce sys (runNonce sys seen s qs₁).1
          (runNonce sys seen s qs₁).2 qs₂ := by
  intro qs₁
  induction qs₁ with
  | nil => intro qs₂ seen s; rfl
  | cons q rest ih =>
      intro qs₂ seen s
      show runNonce sys (stepNonce sys seen s q).1
            (stepNonce sys seen s q).2 (rest ++ qs₂)
          = runNonce sys
              (runNonce sys (stepNonce sys seen s q).1
                (stepNonce sys seen s q).2 rest).1
              (runNonce sys (stepNonce sys seen s q).1
                (stepNonce sys seen s q).2 rest).2 qs₂
      exact ih qs₂ (stepNonce sys seen s q).1
        (stepNonce sys seen s q).2

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    `sell 5` under nonce 1 lands; the identical replay under
    nonce 1 is refused (no double-sell); an oversell under
    nonce 2 is refused by the invariant and burns nonce 2, so a
    later safe `sell 1` reusing nonce 2 is also refused; a fresh
    `restock 2` under nonce 3 lands — ending at stock 7 with
    seen-set [3, 2, 1]. Replaying the whole stream afterwards
    leaves stock and seen-set untouched. Checked by `decide`. -/

example :
    runNonce inventorySystem [] ⟨10, 0⟩
      [⟨1, InvOp.sell 5⟩,      -- fresh + safe: lands (5)
       ⟨1, InvOp.sell 5⟩,      -- replay of nonce 1: refused
       ⟨2, InvOp.sell 999⟩,    -- fresh but unsafe: refused, burns 2
       ⟨3, InvOp.restock 2⟩,   -- fresh + safe: lands (7)
       ⟨2, InvOp.sell 1⟩]      -- nonce 2 already burned: refused
      = ([3, 2, 1], ⟨7, 0⟩) := by decide

example :
    runNonce inventorySystem [3, 2, 1] ⟨7, 0⟩
      [⟨1, InvOp.sell 5⟩, ⟨2, InvOp.sell 999⟩,
       ⟨3, InvOp.restock 2⟩]
      = ([3, 2, 1], ⟨7, 0⟩) := by decide
