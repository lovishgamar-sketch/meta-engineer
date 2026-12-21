import WalGate

/-! Phase 59: compaction gate — folding the write-ahead log.

Phase 58's honest scope named the gap: recovery replays the whole
log from the original base, so the log (and replay cost) grows
forever. Phase 59 adds the classic fix, compaction, as a fourth
event on the same WAL state:

* `compact` on a live gate folds the log into the base — the new
  base is exactly the replay of the old log from the old base,
  the log becomes empty, and `current` does not move
  (`stepCompact_compact_up`, `stepCompact_compact_current`).
  For a valid live gate that new base is exactly `current`
  (`compact_base_eq_current_of_valid_up`): compaction checkpoints
  the state the gate already has, it invents no new one;
* compaction while crashed is a total no-op
  (`stepCompact_compact_crashed`): a down gate must recover
  before it may checkpoint, so a stale volatile state can never
  be folded over the durable log;
* compaction preserves validity (`stepCompact_valid`), is
  idempotent (`stepCompact_compact_idempotent`), and empties the
  log (`stepCompact_compact_log`), so repeated compaction keeps
  replay cost bounded by work accepted since the last compaction;
* the headline: compact, then crash, then recover restores the
  same current state as crash/recover without compaction
  (`compact_crash_recover_current`, and the whole compacted gate
  exactly, `compact_crash_recover_restores`). Durability is
  unchanged; only the replay is shorter;
* work after compaction behaves exactly as work without it: a
  proposal stream from the compacted gate reaches the same
  current state as from the uncompacted gate
  (`compact_proposes_current_eq`), and its new log is exactly the
  Phase 33 accepted trace of that stream
  (`compact_proposes_log`) — the old history is in the base, the
  new history is in the log, nothing is double-counted;
* a stream that never compacts is exactly the Phase 58 WAL run
  (`runCompact_embedWal`), any stream preserves validity and the
  invariant (`runCompact_valid`, `runCompact_preserves`), the log
  never exceeds the number of events since the start
  (`runCompact_log_length_le`), and streams compose over
  concatenation (`runCompact_append`).

Honest scope: as in Phase 58, `base` and `log` are modelled as
durable — this proves compaction's bookkeeping given durable
storage, not that any real disk makes the base/log swap atomic.
A crash *during* a real compaction (new base written, old log
not yet truncated, or vice versa) is not modelled: here
`compact` is one atomic step. No claim that compaction is ever
scheduled; if nobody sends it, the log grows as in Phase 58.
-/

/-- Events the compaction gate understands: the Phase 58 WAL
    events plus `compact`. -/
inductive CompactEvent (P : Type) where
  | propose (p : P)
  | crash
  | recover
  | compact
deriving Repr, DecidableEq

/-- Embed a Phase 58 WAL event into the compaction gate. -/
def embedWal {P : Type} : WalEvent P -> CompactEvent P
  | .propose p => .propose p
  | .crash => .crash
  | .recover => .recover

/-- The compaction gate, one event. Proposals, crash and recover
    are exactly Phase 58; `compact` on a live gate folds the log
    into the base and empties the log, and is inert while
    crashed. -/
def stepCompact {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) : CompactEvent P -> WalState α P
  | .propose p => stepWal sys st (.propose p)
  | .crash => stepWal sys st .crash
  | .recover => stepWal sys st .recover
  | .compact =>
      if st.crashed then st
      else ⟨replay sys st.base st.log, st.current, [], false⟩

/-- Compacting a live gate: base becomes the log's replay, log
    empties, current and the up flag do not move. -/
theorem stepCompact_compact_up {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (hup : st.crashed = false) :
    stepCompact sys st .compact
      = ⟨replay sys st.base st.log, st.current, [], false⟩ := by
  simp [stepCompact, hup]

/-- Compaction while crashed is a total no-op: recover first. -/
theorem stepCompact_compact_crashed {α P : Type}
    (sys : GateSystem α P) (st : WalState α P)
    (hc : st.crashed = true) :
    stepCompact sys st .compact = st := by
  simp [stepCompact, hc]

/-- Compaction never moves the current state, crashed or not. -/
theorem stepCompact_compact_current {α P : Type}
    (sys : GateSystem α P) (st : WalState α P) :
    (stepCompact sys st .compact).current = st.current := by
  cases hc : st.crashed with
  | false => rw [stepCompact_compact_up sys st hc]
  | true => rw [stepCompact_compact_crashed sys st hc]

/-- Compaction never changes whether the gate is up. -/
theorem stepCompact_compact_crashed_flag {α P : Type}
    (sys : GateSystem α P) (st : WalState α P) :
    (stepCompact sys st .compact).crashed = st.crashed := by
  cases hc : st.crashed with
  | false => simp [stepCompact, hc]
  | true => simp [stepCompact, hc]

/-- Compacting a live gate empties the log. -/
theorem stepCompact_compact_log {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (hup : st.crashed = false) :
    (stepCompact sys st .compact).log = [] := by
  rw [stepCompact_compact_up sys st hup]

/-- For a valid live gate, compaction checkpoints exactly the
    state the gate already has: the new base is `current`. -/
theorem compact_base_eq_current_of_valid_up {α P : Type}
    (sys : GateSystem α P) (st : WalState α P)
    (hvalid : WalValid sys st) (hup : st.crashed = false) :
    (stepCompact sys st .compact).base = st.current := by
  rw [stepCompact_compact_up sys st hup]
  exact (hvalid.2.2.2 hup).symm

/-- Compaction is idempotent: compacting a compacted gate
    changes nothing, crashed or not. -/
theorem stepCompact_compact_idempotent {α P : Type}
    (sys : GateSystem α P) (st : WalState α P) :
    stepCompact sys (stepCompact sys st .compact) .compact
      = stepCompact sys st .compact := by
  cases hc : st.crashed with
  | false =>
      rw [stepCompact_compact_up sys st hc]
      simp [stepCompact, replay]
  | true =>
      rw [stepCompact_compact_crashed sys st hc,
        stepCompact_compact_crashed sys st hc]

/-- One compaction-gate event preserves validity, whatever it
    is. The WAL events are Phase 58; compaction's new base is
    safe because the old log was a safe trace from the old
    base. -/
theorem stepCompact_valid {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (ev : CompactEvent P)
    (hvalid : WalValid sys st) :
    WalValid sys (stepCompact sys st ev) := by
  cases ev with
  | propose p => exact stepWal_valid sys st (.propose p) hvalid
  | crash => exact stepWal_valid sys st .crash hvalid
  | recover => exact stepWal_valid sys st .recover hvalid
  | compact =>
      cases hc : st.crashed with
      | true =>
          rw [stepCompact_compact_crashed sys st hc]; exact hvalid
      | false =>
          rw [stepCompact_compact_up sys st hc]
          obtain ⟨hbase, htrace, hcurrent, hconsistent⟩ := hvalid
          refine ⟨replay_safe_of_traceSafe sys st.log st.base
              hbase htrace, rfl, hcurrent, fun _ => ?_⟩
          show st.current = replay sys (replay sys st.base st.log) []
          exact hconsistent hc

/-- One compaction-gate event never breaks the invariant on the
    current state. -/
theorem stepCompact_preserves {α P : Type} (sys : GateSystem α P)
    (st : WalState α P) (ev : CompactEvent P)
    (hvalid : WalValid sys st) :
    sys.invariant (stepCompact sys st ev).current = true :=
  (stepCompact_valid sys st ev hvalid).2.2.1

/-- Headline: compact, crash, recover restores the compacted
    gate exactly — the folded base plus the empty log rebuild
    the same state the full log would have. -/
theorem compact_crash_recover_restores {α P : Type}
    (sys : GateSystem α P) (st : WalState α P)
    (hvalid : WalValid sys st) (hup : st.crashed = false) :
    stepCompact sys
        (stepCompact sys (stepCompact sys st .compact) .crash)
        .recover
      = stepCompact sys st .compact := by
  have hvalid' := stepCompact_valid sys st .compact hvalid
  have hup' : (stepCompact sys st .compact).crashed = false := by
    rw [stepCompact_compact_crashed_flag]; exact hup
  show stepWal sys
      (stepWal sys (stepCompact sys st .compact) .crash) .recover
    = stepCompact sys st .compact
  exact crash_recover_restores sys _ hvalid' hup'

/-- Compaction does not change what a crash costs: the current
    state after compact/crash/recover is the pre-compaction
    current state, exactly as crash/recover alone restores. -/
theorem compact_crash_recover_current {α P : Type}
    (sys : GateSystem α P) (st : WalState α P)
    (hvalid : WalValid sys st) (hup : st.crashed = false) :
    (stepCompact sys
        (stepCompact sys (stepCompact sys st .compact) .crash)
        .recover).current = st.current := by
  rw [compact_crash_recover_restores sys st hvalid hup,
    stepCompact_compact_current]

/-- Run a whole compaction-gate event list. -/
def runCompact {α P : Type} (sys : GateSystem α P) :
    WalState α P -> List (CompactEvent P) -> WalState α P
  | st, [] => st
  | st, ev :: rest => runCompact sys (stepCompact sys st ev) rest

/-- Any event stream preserves validity: compactions interleaved
    with proposals, crashes and recoveries cannot corrupt the
    base, the log or the state. -/
theorem runCompact_valid {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (CompactEvent P)) (st : WalState α P),
    WalValid sys st -> WalValid sys (runCompact sys st evs) := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
      intro st h
      exact ih _ (stepCompact_valid sys st ev h)

/-- Headline: any event stream, however adversarial, keeps the
    current state safe. -/
theorem runCompact_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (CompactEvent P)) (st : WalState α P),
    WalValid sys st ->
    sys.invariant (runCompact sys st evs).current = true :=
  fun evs st h => (runCompact_valid sys evs st h).2.2.1

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint must carry base, log and crashed flag. -/
theorem runCompact_append {α P : Type} (sys : GateSystem α P) :
    ∀ (evs₁ evs₂ : List (CompactEvent P)) (st : WalState α P),
    runCompact sys st (evs₁ ++ evs₂)
      = runCompact sys (runCompact sys st evs₁) evs₂ := by
  intro evs₁
  induction evs₁ with
  | nil => intro evs₂ st; rfl
  | cons ev rest ih =>
      intro evs₂ st
      show runCompact sys (stepCompact sys st ev) (rest ++ evs₂)
        = runCompact sys (runCompact sys (stepCompact sys st ev) rest)
            evs₂
      exact ih evs₂ (stepCompact sys st ev)

/-- A stream that never compacts is exactly the Phase 58 WAL
    run: compaction bookkeeping costs honest work nothing. -/
theorem runCompact_embedWal {α P : Type} (sys : GateSystem α P) :
    ∀ (evs : List (WalEvent P)) (st : WalState α P),
    runCompact sys st (evs.map embedWal) = runWal sys st evs := by
  intro evs
  induction evs with
  | nil => intro st; rfl
  | cons ev rest ih =>
      intro st
      cases ev with
      | propose p =>
          show runCompact sys (stepWal sys st (.propose p))
              (rest.map embedWal)
            = runWal sys (stepWal sys st (.propose p)) rest
          exact ih _
      | crash =>
          show runCompact sys (stepWal sys st .crash)
              (rest.map embedWal)
            = runWal sys (stepWal sys st .crash) rest
          exact ih _
      | recover =>
          show runCompact sys (stepWal sys st .recover)
              (rest.map embedWal)
            = runWal sys (stepWal sys st .recover) rest
          exact ih _

/-- The log never exceeds the number of events: compaction only
    shrinks it, and no event adds more than one entry. -/
theorem runCompact_log_length_le {α P : Type}
    (sys : GateSystem α P) :
    ∀ (evs : List (CompactEvent P)) (st : WalState α P),
    (runCompact sys st evs).log.length
      ≤ st.log.length + evs.length := by
  intro evs
  induction evs with
  | nil => intro st; exact Nat.le_add_right _ _
  | cons ev rest ih =>
      intro st
      have hstep : (stepCompact sys st ev).log.length
          ≤ st.log.length + 1 := by
        cases ev with
        | propose p =>
            show (stepWal sys st (.propose p)).log.length
              ≤ st.log.length + 1
            have h := runWal_log_length_le sys [.propose p] st
            simpa [runWal] using h
        | crash =>
            show (stepWal sys st .crash).log.length
              ≤ st.log.length + 1
            rw [stepWal_crash]; simp
        | recover =>
            show (stepWal sys st .recover).log.length
              ≤ st.log.length + 1
            rw [stepWal_recover]; simp
        | compact =>
            cases hc : st.crashed with
            | false =>
                rw [stepCompact_compact_log sys st hc]; simp
            | true =>
                rw [stepCompact_compact_crashed sys st hc]; simp
      have hrest := ih (stepCompact sys st ev)
      show (runCompact sys (stepCompact sys st ev) rest).log.length
        ≤ st.log.length + (ev :: rest).length
      simp only [List.length_cons] at hrest ⊢
      omega

/-- Work after compaction reaches the same current state as the
    same work without compaction: folding history into the base
    changes no future decision. -/
theorem compact_proposes_current_eq {α P : Type}
    (sys : GateSystem α P) (ps : List P) (st : WalState α P)
    (hup : st.crashed = false) :
    (runCompact sys (stepCompact sys st .compact)
        (ps.map CompactEvent.propose)).current
      = (runCompact sys st (ps.map CompactEvent.propose)).current := by
  have hup' : (stepCompact sys st .compact).crashed = false := by
    rw [stepCompact_compact_crashed_flag]; exact hup
  have hemb : ∀ qs : List P,
      qs.map CompactEvent.propose
        = (qs.map WalEvent.propose).map embedWal := by
    intro qs
    induction qs with
    | nil => rfl
    | cons q rest ih => simp [ih, embedWal]
  rw [hemb, runCompact_embedWal, runCompact_embedWal,
    (runWal_proposes_eq_runGated sys ps _ hup').1,
    (runWal_proposes_eq_runGated sys ps st hup).1,
    stepCompact_compact_current]

/-- After compaction the log holds exactly the new work: the
    Phase 33 accepted trace of the post-compaction stream, with
    the old history folded into the base and not double-counted. -/
theorem compact_proposes_log {α P : Type} (sys : GateSystem α P)
    (ps : List P) (st : WalState α P)
    (hup : st.crashed = false) :
    (runCompact sys (stepCompact sys st .compact)
        (ps.map CompactEvent.propose)).log
      = acceptedTrace sys st.current ps := by
  have hup' : (stepCompact sys st .compact).crashed = false := by
    rw [stepCompact_compact_crashed_flag]; exact hup
  have hemb : ps.map CompactEvent.propose
      = (ps.map WalEvent.propose).map embedWal := by
    induction ps with
    | nil => rfl
    | cons q rest ih => simp [ih, embedWal]
  rw [hemb, runCompact_embedWal,
    (runWal_proposes_eq_runGated sys ps _ hup').2.1,
    stepCompact_compact_log sys st hup,
    stepCompact_compact_current]
  simp

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    restock 5 and sell 4 land and are logged; compact folds them
    into the base (stock 11, log empty); crash/recover restores
    11 from the folded base alone; sell 11 lands; compact again;
    crash/recover restores 0. Checked by `decide`. -/

example :
    runCompact inventorySystem (walInit ⟨10, 0⟩)
      [.propose (.restock 5),   -- lands, stock 15, logged
       .propose (.sell 4),      -- lands, stock 11, logged
       .compact,                -- base 11, log empty
       .crash,
       .recover,                -- folded base alone: stock 11
       .propose (.sell 11),     -- lands, stock 0, logged
       .propose (.sell 1),      -- unsafe: refused, unlogged
       .compact,                -- base 0, log empty
       .crash,
       .recover]                -- stock 0 again
      = ⟨⟨0, 0⟩, ⟨0, 0⟩, [], false⟩ := by
  decide

/-- Compaction while crashed is inert — the log survives until
    recovery — and compacting twice is compacting once. -/
example :
    runCompact inventorySystem (walInit ⟨10, 0⟩)
      [.propose (.sell 10), .crash, .compact, .recover,
       .compact, .compact]
      = ⟨⟨0, 0⟩, ⟨0, 0⟩, [], false⟩ := by
  decide
