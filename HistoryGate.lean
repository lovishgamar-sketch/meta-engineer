import MerkleGate

/-! Phase 71: Append-only history gate — a hash-linked log
whose past cannot be rewritten, with consistency proofs.

Phases 68–70 commit to a *current* set of entries: a proof
shows what an entry is (or is not) right now, and an update
replaces it. Phase 71 commits to a *history*: entries are
only ever appended, and the commitment must let a client who
saw an old root check that the new root extends that exact
history rather than a rewritten one — the consistency check
certificate-transparency logs are built on.

* entries are kept newest-first; `logRoot` folds them into
  an `MHash` chain: genesis is `.leaf 0`, appending `x` to a
  history with root `h` gives `.node h (.leaf x)`, so the
  old root is literally the left child of the new root;
* the root determines the whole history (`logRoot_injective`)
  and its length is the root's depth (`hashDepth_logRoot`),
  so two different histories — a rewrite, a reorder, a
  truncation — never share a root;
* a consistency proof is just the list of newer entries:
  `extendRoot old extra` rebuilds the candidate new root,
  and `verifyConsistency` checks it. Completeness: a genuine
  extension verifies (`consistency_complete`). Soundness:
  if it verifies against roots of real histories, the new
  history really is `extra ++ old` (`consistency_sound`) —
  no entry was changed, dropped, or reordered underneath;
* every entry of a history sits in its root in the same
  shape (`entry_in_root`, via `mem_split_list`): newer
  entries extend the node that committed the entry over the
  older history;
* the gate event `append claimedPrev x` lands only if
  `claimedPrev` is exactly the current root — an append
  built on a stale or forked root is inert
  (`stepLog_stale_inert`), so two writers cannot fork
  the log silently: whichever append lands first moves the
  root, and the other's claim no longer matches. A landed
  append's root has the old root as its left child
  (`stepLog_extends`), grows the size by exactly one,
  and always changes the root (`stepLog_root_ne`:
  depth grows). Two different appends from one root diverge
  (`append_fork_diverges`);
* streams: running appends `xs` (each claiming the root the
  previous append produced — the honest stream, generated
  by `honestEvents`) over a history `ys` lands every append
  and ends at exactly `logRoot (xs.reverse ++ ys)` with size
  grown by `xs.length` (`runLog_honest`). Hence two
  honest streams from genesis reaching the same root are the
  same stream (`honest_stream_unique`): the history is
  unforgeable, not merely tamper-evident. Arbitrary streams
  compose (`runLog_append`) and grow the size by at most
  one per event (`runLog_size_le`).

Honest scope: `MHash` is still the structural hash of
Phase 68, so collision resistance of a real digest remains
a TCB item; entries are `Nat`s and the consistency proof is
the full list of newer entries (no logarithmic-size proof
is claimed — that optimisation and its correctness are not
proved). What is proved is the append-only bookkeeping:
root = history, extension is checkable and sound, and a
stale-root append can never land.
-/

/-- Depth of a structural hash (genesis leaf has depth 0). -/
def hashDepth : MHash -> Nat
  | .leaf _ => 0
  | .node l r => Nat.max (hashDepth l) (hashDepth r) + 1

/-- Root of a history, entries newest-first. Genesis is
    `.leaf 0`; the newest entry sits in the rightmost leaf,
    the whole older history in the left subtree. -/
def logRoot : List Nat -> MHash
  | [] => .leaf 0
  | x :: xs => .node (logRoot xs) (.leaf x)

/-- Extend a root by newer entries (newest-first): exactly
    the shape `logRoot` builds over an older history. -/
def extendRoot (h : MHash) : List Nat -> MHash
  | [] => h
  | x :: xs => .node (extendRoot h xs) (.leaf x)

/-- Check a consistency proof: does `extra` (newest-first)
    extend root `old` to root `new`? -/
def verifyConsistency (old new : MHash) (extra : List Nat) :
    Bool :=
  decide (extendRoot old extra = new)

theorem verifyConsistency_iff {old new : MHash}
    {extra : List Nat} :
    verifyConsistency old new extra = true
      ↔ extendRoot old extra = new := by
  simp [verifyConsistency]

/-- Extending the root of a history is the root of the
    extended history. -/
theorem extendRoot_logRoot (extra ys : List Nat) :
    extendRoot (logRoot ys) extra = logRoot (extra ++ ys) := by
  induction extra with
  | nil => rfl
  | cons x xs ih =>
      simp [extendRoot, logRoot, ih]

/-- The root determines the whole history: no rewrite,
    reorder, or truncation shares a root with the original. -/
theorem logRoot_injective {xs ys : List Nat}
    (h : logRoot xs = logRoot ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [logRoot] at h
  | cons x xs ih =>
      cases ys with
      | nil => simp [logRoot] at h
      | cons y ys =>
          simp [logRoot] at h
          rw [ih h.1, h.2]

/-- History length is root depth: size is committed too. -/
theorem hashDepth_logRoot (xs : List Nat) :
    hashDepth (logRoot xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [logRoot, hashDepth, ih]

/-- Appending always changes the root (depth grows by one),
    so a root can never silently stay put over new entries. -/
theorem logRoot_cons_ne (x : Nat) (xs : List Nat) :
    logRoot (x :: xs) ≠ logRoot xs := by
  intro h
  have hd := congrArg hashDepth h
  rw [hashDepth_logRoot, hashDepth_logRoot] at hd
  simp at hd

/-- Consistency completeness: a genuine extension verifies. -/
theorem consistency_complete (extra ys : List Nat) :
    verifyConsistency (logRoot ys) (logRoot (extra ++ ys))
      extra = true := by
  rw [verifyConsistency_iff, extendRoot_logRoot]

/-- Consistency soundness: if `extra` verifies as extending
    the root of `ys` to the root of `zs`, then `zs` really
    is `extra ++ ys` — the old history is intact underneath,
    entry for entry, in order. -/
theorem consistency_sound {ys zs extra : List Nat}
    (h : verifyConsistency (logRoot ys) (logRoot zs)
      extra = true) :
    zs = extra ++ ys := by
  rw [verifyConsistency_iff, extendRoot_logRoot] at h
  exact logRoot_injective h.symm

/-- Every entry sits in the root in extension shape: newer
    entries extend the node that committed the entry over
    the older history. -/
theorem mem_split_list {x : Nat} {xs : List Nat}
    (h : x ∈ xs) :
    ∃ newer older, xs = newer ++ x :: older := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
      cases List.mem_cons.mp h with
      | inl heq =>
          subst heq
          exact ⟨[], ys, rfl⟩
      | inr htail =>
          obtain ⟨newer, older, rfl⟩ := ih htail
          exact ⟨y :: newer, older, rfl⟩

theorem entry_in_root {x : Nat} {xs : List Nat}
    (h : x ∈ xs) :
    ∃ newer older, xs = newer ++ x :: older
      ∧ logRoot xs
        = extendRoot (.node (logRoot older) (.leaf x))
            newer := by
  obtain ⟨newer, older, rfl⟩ := mem_split_list h
  exact ⟨newer, older, rfl, by
    rw [← extendRoot_logRoot]
    rfl⟩

/-- Gate state: the committed history root and its size. -/
structure LogState where
  root : MHash
  size : Nat
deriving DecidableEq, Repr

/-- The only event: append `x`, claiming the history
    currently ends at root `claimedPrev`. -/
inductive LogEvent where
  | append (claimedPrev : MHash) (x : Nat)
deriving DecidableEq, Repr

/-- The history gate, one event. The append lands only if
    the claimed previous root is exactly the current root;
    a stale or forked claim leaves the state untouched. -/
def stepLog (st : LogState) :
    LogEvent -> LogState
  | .append claimedPrev x =>
      if claimedPrev = st.root then
        ⟨.node st.root (.leaf x), st.size + 1⟩
      else
        st

/-- Run a stream of history events. -/
def runLog (st : LogState)
    (evs : List LogEvent) : LogState :=
  evs.foldl stepLog st

/-- An append claiming a stale or forked root is inert:
    root and size both unchanged. -/
theorem stepLog_stale_inert {st : LogState}
    {claimedPrev : MHash} {x : Nat}
    (h : claimedPrev ≠ st.root) :
    stepLog st (.append claimedPrev x) = st := by
  simp [stepLog, h]

/-- An append claiming the current root lands exactly as
    specified. -/
theorem stepLog_good {st : LogState} {x : Nat} :
    stepLog st (.append st.root x)
      = ⟨.node st.root (.leaf x), st.size + 1⟩ := by
  simp [stepLog]

/-- A landed append extends the old root: the old root is
    the left child of the new root, and the consistency
    proof `[x]` verifies old against new. -/
theorem stepLog_extends {st : LogState} {x : Nat} :
    verifyConsistency st.root
      (stepLog st (.append st.root x)).root [x] = true := by
  rw [stepLog_good]
  simp [verifyConsistency, extendRoot]

/-- A landed append always changes the root: the new root
    has the old root as a proper subtree, so depth grows. -/
theorem stepLog_root_ne {st : LogState} {x : Nat} :
    (stepLog st (.append st.root x)).root ≠ st.root := by
  rw [stepLog_good]
  intro h
  have hd := congrArg hashDepth h
  simp [hashDepth] at hd

/-- Two different appends from one root diverge: forks are
    visible in the root, never silently merged. -/
theorem append_fork_diverges {st : LogState}
    {x y : Nat} (h : x ≠ y) :
    (stepLog st (.append st.root x)).root
      ≠ (stepLog st (.append st.root y)).root := by
  rw [stepLog_good, stepLog_good]
  simp [h]

/-- One event grows the size by at most one. -/
theorem stepLog_size_le (st : LogState)
    (ev : LogEvent) :
    (stepLog st ev).size ≤ st.size + 1 := by
  cases ev with
  | append claimedPrev x =>
      by_cases h : claimedPrev = st.root
      · subst h
        rw [stepLog_good]
        simp
      · rw [stepLog_stale_inert h]
        omega

/-- Streams compose. -/
theorem runLog_append (st : LogState)
    (evs₁ evs₂ : List LogEvent) :
    runLog st (evs₁ ++ evs₂)
      = runLog (runLog st evs₁) evs₂ := by
  simp [runLog, List.foldl_append]

/-- A stream of `k` events appends at most `k` entries. -/
theorem runLog_size_le (st : LogState)
    (evs : List LogEvent) :
    (runLog st evs).size ≤ st.size + evs.length := by
  induction evs generalizing st with
  | nil => simp [runLog]
  | cons ev rest ih =>
      have h1 := stepLog_size_le st ev
      have h2 := ih (st := stepLog st ev)
      simp [runLog] at h2 ⊢
      omega

/-- The honest event stream for appending `xs` (in append
    order) over history `ys`: each event claims the root the
    previous append produced. -/
def honestEvents (ys : List Nat) : List Nat -> List LogEvent
  | [] => []
  | x :: xs =>
      .append (logRoot ys) x :: honestEvents (x :: ys) xs

theorem honestEvents_length (ys xs : List Nat) :
    (honestEvents ys xs).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => simp [honestEvents, ih]

/-- Every honest append lands: running `xs` over history
    `ys` ends at exactly the extended history's root, size
    grown by exactly `xs.length` — no honest append is ever
    refused, and none is double-counted. -/
theorem runLog_honest (ys xs : List Nat) :
    runLog ⟨logRoot ys, ys.length⟩ (honestEvents ys xs)
      = ⟨logRoot (xs.reverse ++ ys),
          ys.length + xs.length⟩ := by
  induction xs generalizing ys with
  | nil => simp [runLog, honestEvents]
  | cons x xs ih =>
      have hstep : stepLog ⟨logRoot ys, ys.length⟩
            (.append (logRoot ys) x)
          = ⟨logRoot (x :: ys), (x :: ys).length⟩ := by
        rw [stepLog_good]
        rfl
      simp only [honestEvents, runLog, List.foldl_cons,
        hstep]
      have := ih (ys := x :: ys)
      rw [runLog] at this
      rw [this]
      congr 1
      · congr 1
        simp [List.reverse_cons, List.append_assoc]
      · simp
        omega

/-- Two honest streams from genesis reaching the same root
    are the same stream: the committed history cannot be
    forged by a different sequence of appends. -/
theorem honest_stream_unique {xs zs : List Nat}
    (h : (runLog ⟨logRoot [], 0⟩
            (honestEvents [] xs)).root
          = (runLog ⟨logRoot [], 0⟩
            (honestEvents [] zs)).root) :
    xs = zs := by
  have hx := runLog_honest [] xs
  have hz := runLog_honest [] zs
  simp only [List.length_nil, List.append_nil] at hx hz
  rw [hx, hz] at h
  simp only at h
  have hrev := logRoot_injective h
  have := congrArg List.reverse hrev
  simpa using this

/-- Concrete instance: append 10, then 20, then 30. The
    root is the chain over genesis; consistency from the
    `[10]` root with newer entries `[30, 20]` verifies,
    while a rewritten history (`99` in place of `20`) fails
    that check and has a different root. An append claiming
    the stale `[10]` root after `20` landed is inert, and
    the honest stream lands whole with size 3. -/
example : logRoot [30, 20, 10]
    = .node (.node (.node (.leaf 0) (.leaf 10))
      (.leaf 20)) (.leaf 30) := by decide

example : verifyConsistency (logRoot [10])
    (logRoot [30, 20, 10]) [30, 20] = true := by decide

example : verifyConsistency (logRoot [10])
    (logRoot [30, 99, 10]) [30, 20] = false := by decide

example : logRoot [30, 99, 10] ≠ logRoot [30, 20, 10] := by
  decide

example :
    let st : LogState := ⟨logRoot [20, 10], 2⟩
    stepLog st (.append (logRoot [10]) 30) = st := by
  decide

example :
    runLog ⟨logRoot [], 0⟩ (honestEvents [] [10, 20, 30])
      = ⟨logRoot [30, 20, 10], 3⟩ := by decide
