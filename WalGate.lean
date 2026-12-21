import DependencyGate

/-! Phase 58: write-ahead log gate — accepted work survives a crash.

Every earlier gate is a pure function of its current state: if the
process dies, the state dies with it, and with it every accepted
change. Phase 58 puts the classic fix, a write-ahead log, inside
the gate:

* the gate state carries a durable `base` (the initial state) and
  a durable `log` of exactly the proposals it has *accepted*, in
  acceptance order, alongside the volatile `current` state;
* a proposal is judged by exactly the Phase 29 invariant check.
  Safe work lands and is appended to the log in the same step
  (`stepWal_accepts`) — there is no step in which work has landed
  but is not logged, and no step in which the log claims work
  that did not land. Unsafe work is refused whole and leaves no
  log entry (`stepWal_rejects_unsafe`);
* `crash` loses the volatile state (`current` reverts to `base`)
  but cannot touch `base` or `log` (`stepWal_crash`). Proposals
  arriving while crashed are total no-ops (`stepWal_propose_crashed`)
  — a crashed gate accepts nothing and logs nothing;
* `recover` rebuilds `current` by raw replay of the log from
  `base` (`stepWal_recover`), the Phase 33 certificate replay.
  Crash followed by recovery restores the pre-crash state exactly
  (`crash_recover_restores`), however many proposals were thrown
  at the crashed gate in between
  (`crash_proposes_recover_restores`), and recovery is idempotent
  (`stepWal_recover_idempotent`);
* the log only ever grows by appending (`runWal_log_prefix`), by
  at most one entry per event (`runWal_log_length_le`), and the
  base never changes (`runWal_base`). A stream with no crash is
  exactly the Phase 29 gated run, and its log growth is exactly
  the Phase 33 accepted-trace certificate
  (`runWal_proposes_eq_runGated`);
* any event stream — proposals, crashes and recoveries in any
  order — preserves the invariant and the validity predicate
  (`runWal_preserves`, `runWal_valid`): the current state is
  always safe, the log is always a step-by-step safe trace from
  the base, and whenever the gate is up, `current` is exactly the
  replay of the log.

Honest scope: `base` and `log` are modelled as durable — this
proves the gate's bookkeeping *given* a log that survives the
crash, not that any real disk, fsync, or replication layer
actually preserves it. The whole log is replayed from the base;
checkpoint compaction (Phase 36) composing with recovery is not
proved here. There is no liveness claim: if nobody sends
`recover`, the gate stays down and accepts nothing.
-/

/-- Write-ahead-log gate state: durable `base` and accepted-proposal
    `log`, volatile `current`, and whether the gate is crashed. -/
structure WalState (α P : Type) where
  base : α
  current : α
  log : List P
  crashed : Bool
deriving DecidableEq

/-- Events the WAL gate understands. -/
inductive WalEvent (P : Type) where
  | propose (p : P)
  | crash
  | recover
deriving Repr, DecidableEq

/-- The WAL gate, one event. A proposal lands (and is logged in the
    same step) iff the gate is up and the result is safe; `crash`
    loses only the volatile state; `recover` replays the log. -/
def stepWal {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) : WalEvent P -> WalState α P
  | .propose p =>
      if st.crashed then st
      else if sys.invariant (sys.step st.current p) then
        ⟨st.base, sys.step st.current p, st.log ++ [p], false⟩
      else st
  | .crash => ⟨st.base, st.base, st.log, true⟩
  | .recover => ⟨st.base, replay sys st.base st.log, st.log, false⟩

/-- Validity of a WAL state: the base is safe, the log is a
    step-by-step safe trace from the base, the current state is
    safe, and whenever the gate is up the current state is exactly
    the replay of the log (no landed-but-unlogged work). -/
def WalValid {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) : Prop :=
  sys.invariant st.base = true
    ∧ traceSafe sys st.base st.log = true
    ∧ sys.invariant st.current = true
    ∧ (st.crashed = false -> st.current = replay sys st.base st.log)

/-- The initial WAL state for a base: empty log, gate up. -/
def walInit {α P : Type} (base : α) : WalState α P :=
  ⟨base, base, [], false⟩

/-- A fresh gate on a safe base is valid. -/
theorem walInit_valid {α P : Type} (sys : GateSystem α P)
    (base : α) (h : sys.invariant base = true) :
    WalValid sys (walInit base : WalState α P) :=
  ⟨h, rfl, h, fun _ => rfl⟩

/-- Replay of an appended proposal is one raw step after replay. -/
theorem replay_append_singleton {α P : Type} (sys : GateSystem α P)
    (s : α) (log : List P) (p : P) :
    replay sys s (log ++ [p]) = sys.step (replay sys s log) p := by
  unfold replay
  rw [List.foldl_append]
  rfl

/-- Trace safety splits over concatenation at the replay point. -/
theorem traceSafe_append {α P : Type} (sys : GateSystem α P) :
    ∀ (l₁ l₂ : List P) (s : α),
    traceSafe sys s (l₁ ++ l₂)
      = (traceSafe sys s l₁ && traceSafe sys (replay sys s l₁) l₂) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ s; simp [traceSafe, replay]
  | cons p rest ih =>
      intro l₂ s
      show (sys.invariant (sys.step s p)
          && traceSafe sys (sys.step s p) (rest ++ l₂)) = _
      rw [ih l₂ (sys.step s p)]
      simp [traceSafe, replay, Bool.and_assoc]

/-- A step-by-step safe trace replays to a safe state. -/
theorem replay_safe_of_traceSafe {α P : Type} (sys : GateSystem α P) :
    ∀ (log : List P) (s : α),
    sys.invariant s = true -> traceSafe sys s log = true ->
    sys.invariant (replay sys s log) = true := by
  intro log
  induction log with
  | nil => intro s h _; exact h
  | cons p rest ih =>
      intro s _ htrace
      have h1 : sys.invariant (sys.step s p) = true := by
        have := htrace
        simp only [traceSafe, Bool.and_eq_true] at this
        exact this.1
      have h2 : traceSafe sys (sys.step s p) rest = true := by
        have := htrace
        simp only [traceSafe, Bool.and_eq_true] at this
        exact this.2
      exact ih _ h1 h2

/-- A crashed gate accepts nothing and logs nothing. -/
theorem stepWal_propose_crashed {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (p : P) (hc : st.crashed = true) :
    stepWal sys st (.propose p) = st := by
  simp [stepWal, hc]

/-- Safe work on a live gate lands verbatim and is appended to the
    log in the same step. -/
theorem stepWal_accepts {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (p : P) (hup : st.crashed = false)
    (hsafe : sys.invariant (sys.step st.current p) = true) :
    stepWal sys st (.propose p)
      = ⟨st.base, sys.step st.current p, st.log ++ [p], false⟩ := by
  simp [stepWal, hup, hsafe]

/-- Unsafe work on a live gate is refused whole and leaves no log
    entry: the log never claims work that did not land. -/
theorem stepWal_rejects_unsafe {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (p : P) (hup : st.crashed = false)
    (hunsafe : sys.invariant (sys.step st.current p) = false) :
    stepWal sys st (.propose p) = st := by
  simp [stepWal, hup, hunsafe]

/-- A crash loses exactly the volatile state: base and log are
    untouched. -/
theorem stepWal_crash {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) :
    stepWal sys st .crash = ⟨st.base, st.base, st.log, true⟩ :=
  rfl

/-- Recovery rebuilds the current state by raw replay of the log
    from the base, and brings the gate up. -/
theorem stepWal_recover {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) :
    stepWal sys st .recover
      = ⟨st.base, replay sys st.base st.log, st.log, false⟩ :=
  rfl

/-- Recovery is idempotent: recovering a recovered gate changes
    nothing. -/
theorem stepWal_recover_idempotent {α P : Type}
    (sys : GateSystem α P) (st : WalState α P) :
    stepWal sys (stepWal sys st .recover) .recover
      = stepWal sys st .recover :=
  rfl

/-- Recovering a live, consistent gate is a no-op: its current
    state already is the replay of its log. -/
theorem stepWal_recover_of_valid_up {α P : Type}
    (sys : GateSystem α P) (st : WalState α P)
    (hvalid : WalValid sys st) (hup : st.crashed = false) :
    stepWal sys st .recover = st := by
  obtain ⟨base, current, log, crashed⟩ := st
  simp only [WalValid] at hvalid
  have hcurrent : current = replay sys base log := hvalid.2.2.2 hup
  have hc : crashed = false := hup
  simp [stepWal, hcurrent, hc]

/-- Headline durability: crash then recover restores a live valid
    gate exactly — every accepted change is back, bit for bit. -/
theorem crash_recover_restores {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (hvalid : WalValid sys st)
    (hup : st.crashed = false) :
    stepWal sys (stepWal sys st .crash) .recover = st := by
  obtain ⟨base, current, log, crashed⟩ := st
  simp only [WalValid] at hvalid
  have hcurrent : current = replay sys base log := hvalid.2.2.2 hup
  have hc : crashed = false := hup
  simp [stepWal, hcurrent, hc]

/-- One WAL event preserves validity, whatever it is. -/
theorem stepWal_valid {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (ev : WalEvent P)
    (hvalid : WalValid sys st) :
    WalValid sys (stepWal sys st ev) := by
  obtain ⟨hbase, htrace, hcurrent, hconsistent⟩ := hvalid
  cases ev with
  | propose p =>
      by_cases hc : st.crashed = true
      · rw [stepWal_propose_crashed sys st p hc]
        exact ⟨hbase, htrace, hcurrent, hconsistent⟩
      · have hup : st.crashed = false := by
          cases h : st.crashed with
          | false => rfl
          | true => exact absurd h hc
        by_cases hsafe :
            sys.invariant (sys.step st.current p) = true
        · rw [stepWal_accepts sys st p hup hsafe]
          refine ⟨hbase, ?_, hsafe, fun _ => ?_⟩
          · rw [traceSafe_append]
            have hreplay : replay sys st.base st.log = st.current :=
              (hconsistent hup).symm
            simp [htrace, traceSafe, hreplay, hsafe]
          · rw [replay_append_singleton, ← hconsistent hup]
        · rw [stepWal_rejects_unsafe sys st p hup
            (by simpa [Bool.not_eq_true] using hsafe)]
          exact ⟨hbase, htrace, hcurrent, hconsistent⟩
  | crash =>
      rw [stepWal_crash]
      exact ⟨hbase, htrace, hbase, fun h => by simp at h⟩
  | recover =>
      rw [stepWal_recover]
      exact ⟨hbase, htrace,
        replay_safe_of_traceSafe sys st.log st.base hbase htrace,
        fun _ => rfl⟩

/-- One WAL event never breaks the invariant on the current state. -/
theorem stepWal_preserves {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (ev : WalEvent P)
    (hvalid : WalValid sys st) :
    sys.invariant (stepWal sys st ev).current = true :=
  (stepWal_valid sys st ev hvalid).2.2.1

/-- One event only ever appends to the log; it never rewrites or
    truncates it. -/
theorem stepWal_log_prefix {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (ev : WalEvent P) :
    st.log <+: (stepWal sys st ev).log := by
  cases ev with
  | propose p =>
      by_cases hc : st.crashed = true
      · rw [stepWal_propose_crashed sys st p hc]
        exact List.prefix_refl _
      · have hup : st.crashed = false := by
          cases h : st.crashed with
          | false => rfl
          | true => exact absurd h hc
        by_cases hsafe :
            sys.invariant (sys.step st.current p) = true
        · rw [stepWal_accepts sys st p hup hsafe]
          exact ⟨[p], rfl⟩
        · rw [stepWal_rejects_unsafe sys st p hup
            (by simpa [Bool.not_eq_true] using hsafe)]
          exact List.prefix_refl _
  | crash => rw [stepWal_crash]; exact List.prefix_refl _
  | recover => rw [stepWal_recover]; exact List.prefix_refl _

/-- Run a whole WAL event list through the gate. -/
def runWal {α P : Type} (sys : GateSystem α P) :
    WalState α P -> List (WalEvent P) -> WalState α P
  | st, [] => st
  | st, ev :: rest => runWal sys (stepWal sys st ev) rest

/-- Any event stream preserves validity: crashes and recoveries
    interleaved with proposals cannot corrupt the log or the
    state. -/
theorem runWal_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (WalEvent P)) (st : WalState α P),
    WalValid sys st -> WalValid sys (runWal sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
      intro st h
      exact ih _ (stepWal_valid sys st ev h)

/-- Headline: any event stream, however adversarial, keeps the
    current state safe. -/
theorem runWal_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (WalEvent P)) (st : WalState α P),
    WalValid sys st ->
    sys.invariant (runWal sys st evs).current = true :=
  fun evs st h => (runWal_valid sys evs st h).2.2.1

/-- The log only grows over a stream, by appending: an accepted
    entry, once logged, is never removed or reordered. -/
theorem runWal_log_prefix {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (WalEvent P)) (st : WalState α P),
    st.log <+: (runWal sys st evs).log := by
  intro evs
  induction evs with
  | nil => intro st; exact List.prefix_refl _
  | cons ev rest ih =>
      intro st
      exact List.IsPrefix.trans (stepWal_log_prefix sys st ev)
        (ih (stepWal sys st ev))

/-- The log grows by at most one entry per event. -/
theorem runWal_log_length_le {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (WalEvent P)) (st : WalState α P),
    (runWal sys st evs).log.length ≤ st.log.length + evs.length := by
  intro evs
  induction evs with
  | nil => intro st; exact Nat.le_add_right _ _
  | cons ev rest ih =>
      intro st
      have hstep : (stepWal sys st ev).log.length
          ≤ st.log.length + 1 := by
        cases ev with
        | propose p =>
            by_cases hc : st.crashed = true
            · rw [stepWal_propose_crashed sys st p hc]; simp
            · have hup : st.crashed = false := by
                cases h : st.crashed with
                | false => rfl
                | true => exact absurd h hc
              by_cases hsafe :
                  sys.invariant (sys.step st.current p) = true
              · rw [stepWal_accepts sys st p hup hsafe]; simp
              · rw [stepWal_rejects_unsafe sys st p hup
                  (by simpa [Bool.not_eq_true] using hsafe)]; simp
        | crash => rw [stepWal_crash]; simp
        | recover => rw [stepWal_recover]; simp
      have hrest := ih (stepWal sys st ev)
      show (runWal sys (stepWal sys st ev) rest).log.length
        ≤ st.log.length + (ev :: rest).length
      simp only [List.length_cons] at hrest ⊢
      omega

/-- The base never changes, whatever happens. -/
theorem runWal_base {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (WalEvent P)) (st : WalState α P),
    (runWal sys st evs).base = st.base := by
  intro evs
  induction evs with
  | nil => intro st; rfl
  | cons ev rest ih =>
      intro st
      have hstep : (stepWal sys st ev).base = st.base := by
        cases ev with
        | propose p =>
            by_cases hc : st.crashed = true
            · rw [stepWal_propose_crashed sys st p hc]
            · have hup : st.crashed = false := by
                cases h : st.crashed with
                | false => rfl
                | true => exact absurd h hc
              by_cases hsafe :
                  sys.invariant (sys.step st.current p) = true
              · rw [stepWal_accepts sys st p hup hsafe]
              · rw [stepWal_rejects_unsafe sys st p hup
                  (by simpa [Bool.not_eq_true] using hsafe)]
        | crash => rw [stepWal_crash]
        | recover => rw [stepWal_recover]
      show (runWal sys (stepWal sys st ev) rest).base = st.base
      rw [ih (stepWal sys st ev), hstep]

/-- Proposals thrown at a crashed gate change nothing at all. -/
theorem runWal_crashed_proposes {α P : Type} (sys : GateSystem α P) :
    ∀ (ps : List P) (st : WalState α P),
    st.crashed = true ->
    runWal sys st (ps.map WalEvent.propose) = st := by
  intro ps
  induction ps with
  | nil => intro st _; rfl
  | cons p rest ih =>
      intro st hc
      show runWal sys (stepWal sys st (.propose p))
          (rest.map WalEvent.propose) = st
      rw [stepWal_propose_crashed sys st p hc]
      exact ih st hc

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint must carry base, log and crashed flag. -/
theorem runWal_append {α P : Type} (sys : GateSystem α P) :
    ∀ (evs₁ evs₂ : List (WalEvent P)) (st : WalState α P),
    runWal sys st (evs₁ ++ evs₂)
      = runWal sys (runWal sys st evs₁) evs₂ := by
  intro evs₁
  induction evs₁ with
  | nil => intro evs₂ st; rfl
  | cons ev rest ih =>
      intro evs₂ st
      show runWal sys (stepWal sys st ev) (rest ++ evs₂)
        = runWal sys (runWal sys (stepWal sys st ev) rest) evs₂
      exact ih evs₂ (stepWal sys st ev)

/-- Durability under fire: crash, any number of proposals at the
    crashed gate, then recover — a live valid gate comes back
    exactly as it was. -/
theorem crash_proposes_recover_restores {α P : Type}
    (sys : GateSystem α P) (ps : List P) (st : WalState α P)
    (hvalid : WalValid sys st) (hup : st.crashed = false) :
    runWal sys st
        (.crash :: (ps.map WalEvent.propose) ++ [.recover]) = st := by
  show runWal sys (stepWal sys st .crash)
      ((ps.map WalEvent.propose) ++ [.recover]) = st
  rw [runWal_append]
  have hcrashed : (stepWal sys st .crash).crashed = true := rfl
  rw [runWal_crashed_proposes sys ps _ hcrashed]
  show stepWal sys (stepWal sys st .crash) .recover = st
  exact crash_recover_restores sys st hvalid hup

/-- With no crash, the WAL gate is exactly the Phase 29 gate on
    state, and its log growth is exactly the Phase 33
    accepted-trace certificate: durability bookkeeping costs
    honest work nothing. -/
theorem runWal_proposes_eq_runGated {α P : Type}
    (sys : GateSystem α P) :
    ∀ (ps : List P) (st : WalState α P),
    st.crashed = false ->
    (runWal sys st (ps.map WalEvent.propose)).current
        = runGated sys st.current ps
      ∧ (runWal sys st (ps.map WalEvent.propose)).log
        = st.log ++ acceptedTrace sys st.current ps
      ∧ (runWal sys st (ps.map WalEvent.propose)).crashed = false := by
  intro ps
  induction ps with
  | nil => intro st hup; exact ⟨rfl, by show st.log = st.log ++ []; simp, hup⟩
  | cons p rest ih =>
      intro st hup
      show (runWal sys (stepWal sys st (.propose p))
              (rest.map WalEvent.propose)).current
            = runGated sys st.current (p :: rest)
          ∧ (runWal sys (stepWal sys st (.propose p))
              (rest.map WalEvent.propose)).log
            = st.log ++ acceptedTrace sys st.current (p :: rest)
          ∧ (runWal sys (stepWal sys st (.propose p))
              (rest.map WalEvent.propose)).crashed = false
      by_cases hsafe :
          sys.invariant (sys.step st.current p) = true
      · rw [stepWal_accepts sys st p hup hsafe]
        obtain ⟨h1, h2, h3⟩ := ih ⟨st.base, sys.step st.current p,
          st.log ++ [p], false⟩ rfl
        refine ⟨?_, ?_, h3⟩
        · rw [h1]
          simp [runGated, stepGated, hsafe]
        · rw [h2]
          simp [acceptedTrace, hsafe, List.append_assoc]
      · have hunsafe :
            sys.invariant (sys.step st.current p) = false :=
          by simpa [Bool.not_eq_true] using hsafe
        rw [stepWal_rejects_unsafe sys st p hup hunsafe]
        obtain ⟨h1, h2, h3⟩ := ih st hup
        refine ⟨?_, ?_, h3⟩
        · rw [h1]
          simp [runGated, stepGated, hunsafe]
        · rw [h2]
          simp [acceptedTrace, hunsafe]

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    restock 5 and sell 4 land and are logged; crash loses the
    volatile stock (back to 10) but not the log; a sale thrown at
    the crashed gate is inert; recover replays to stock 11;
    sell 11 lands; an oversell is refused and unlogged; a second
    crash/recover restores stock 0. Checked by `decide`. -/

example :
    runWal inventorySystem (walInit ⟨10, 0⟩)
      [.propose (.restock 5),   -- lands, stock 15, logged
       .propose (.sell 4),      -- lands, stock 11, logged
       .crash,                  -- volatile stock lost, log kept
       .propose (.sell 1),      -- crashed: inert, unlogged
       .recover,                -- replay: stock 11 again
       .propose (.sell 11),     -- lands, stock 0, logged
       .propose (.sell 1),      -- unsafe: refused, unlogged
       .crash,
       .recover]                -- replay: stock 0 again
      = ⟨⟨10, 0⟩, ⟨0, 0⟩,
          [InvOp.restock 5, InvOp.sell 4, InvOp.sell 11], false⟩ := by
  decide

/-- Crash and recover before anything was accepted is the identity,
    and a double crash still recovers the accepted work. -/
example :
    runWal inventorySystem (walInit ⟨10, 0⟩)
      [.crash, .recover, .propose (.sell 10), .crash, .crash,
       .recover]
      = ⟨⟨10, 0⟩, ⟨0, 0⟩, [InvOp.sell 10], false⟩ := by
  decide
