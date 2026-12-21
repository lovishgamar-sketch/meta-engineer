import HistoryGate

/-! Phase 72: Inclusion gate — prove one entry sits in the
committed history, without holding the whole history.

Phase 71 commits to an append-only history and can check
that a new root extends an old one, but a client still
cannot check the basic transparency-log question: "is entry
`x` actually in the history this root commits to?" Phase 72
adds inclusion proofs over the Phase 71 chain root.

* an inclusion proof for `x` is the root of the history
  older than `x` plus the list of entries newer than `x`
  (newest-first). `verifyInclusion` rebuilds the candidate
  root — the node committing `x` over the older root,
  extended by the newer entries — and checks it against the
  committed root;
* completeness (`inclusion_complete`): every entry of a
  history has a verifying proof, extracted from the Phase 71
  `entry_in_root` split;
* soundness (`inclusion_sound`): if a proof verifies
  against the root of a real history `zs` and its older root
  is the root of a real history `ys`, then `zs` really is
  `newer ++ x :: ys` — so `x` is in `zs`
  (`inclusion_mem`), at exactly the claimed position, with
  exactly the claimed newer entries above it and older
  history below it. The proof length is therefore bounded
  by the history (`inclusion_newer_length_lt`);
* tamper-evidence: for a fixed root and a fixed newer list,
  at most one entry value verifies
  (`inclusion_entry_unique`) and at most one older root
  verifies (`inclusion_olderRoot_unique`), because extending
  a root is injective in the base (`extendRoot_injective`);
* proofs survive appends (`inclusion_extend`): when the
  history grows by newer entries `extra`, the same entry's
  proof is just `extra` prepended to its newer list — an old
  inclusion proof never has to be re-derived from scratch,
  only extended, and the extended proof still pins the same
  decomposition (`inclusion_extend_sound`);
* the gate wraps the Phase 71 log with a counter of verified
  claims. `claim x proof` increments the counter only if the
  proof verifies against the current root; a bad claim is a
  total no-op (`stepInclusion_bad_claim_inert`), a good claim
  never touches the log (`stepInclusion_claim_log`), appends
  are exactly Phase 71 appends on the log component
  (`stepInclusion_append_log`) and never change the counter.
  Streams compose (`runInclusion_append`) and the counter
  grows by at most one per event
  (`runInclusion_verified_le`). A claim the gate accepted
  against a real history really was in that history
  (`claim_accepted_mem`).

Honest scope: `MHash` is still the structural hash of
Phase 68, so collision resistance of a real digest remains
a TCB item; entries are `Nat`s; the proof carries the full
list of newer entries, so no logarithmic-size proof is
claimed (the chain root of Phase 71 does not support one —
that needs a balanced tree over the history, not proved
here). The older root in a proof is taken as given: soundness
is stated relative to it being the root of a real older
history, exactly as Phase 71 consistency soundness is
relative to the old root. What is proved is the inclusion
bookkeeping: completeness, exact-position soundness,
uniqueness, extension across appends, and a gate that counts
only genuinely included entries.
-/

/-- An inclusion proof for one entry: the root of the
    history older than the entry, and the entries newer
    than it, newest-first. -/
structure InclusionProof where
  olderRoot : MHash
  newer : List Nat
deriving DecidableEq, Repr

/-- Check an inclusion proof: does rebuilding the node that
    commits `x` over the older root, extended by the newer
    entries, give the committed root? -/
def verifyInclusion (root : MHash) (x : Nat)
    (p : InclusionProof) : Bool :=
  decide (extendRoot (.node p.olderRoot (.leaf x)) p.newer
    = root)

theorem verifyInclusion_iff {root : MHash} {x : Nat}
    {p : InclusionProof} :
    verifyInclusion root x p = true
      ↔ extendRoot (.node p.olderRoot (.leaf x)) p.newer
        = root := by
  simp [verifyInclusion]

/-- Extending a root is injective in the base root: the
    newer entries cannot hide a different history
    underneath. -/
theorem extendRoot_injective {h₁ h₂ : MHash}
    {extra : List Nat}
    (h : extendRoot h₁ extra = extendRoot h₂ extra) :
    h₁ = h₂ := by
  induction extra with
  | nil => exact h
  | cons x xs ih =>
      simp only [extendRoot] at h
      exact ih (MHash.node.inj h).1

/-- Extending by two batches of newer entries is extending
    by their concatenation (newest batch first). -/
theorem extendRoot_append (h : MHash)
    (extra newer : List Nat) :
    extendRoot h (extra ++ newer)
      = extendRoot (extendRoot h newer) extra := by
  induction extra with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, extendRoot, ih]

/-- Completeness: every entry of a history has an inclusion
    proof that verifies against the history's root. -/
theorem inclusion_complete {x : Nat} {xs : List Nat}
    (h : x ∈ xs) :
    ∃ p : InclusionProof,
      verifyInclusion (logRoot xs) x p = true
      ∧ ∃ older, xs = p.newer ++ x :: older
        ∧ p.olderRoot = logRoot older := by
  obtain ⟨newer, older, hsplit, hroot⟩ := entry_in_root h
  exact ⟨⟨logRoot older, newer⟩, by
    rw [verifyInclusion_iff, ← hroot], older, hsplit, rfl⟩

/-- Soundness: a proof verifying against the root of a real
    history `zs`, whose older root is the root of a real
    history `ys`, pins the decomposition exactly:
    `zs = newer ++ x :: ys`. -/
theorem inclusion_sound {zs ys : List Nat} {x : Nat}
    {p : InclusionProof}
    (hverify : verifyInclusion (logRoot zs) x p = true)
    (holder : p.olderRoot = logRoot ys) :
    zs = p.newer ++ x :: ys := by
  rw [verifyInclusion_iff, holder] at hverify
  have hbase : MHash.node (logRoot ys) (.leaf x)
      = logRoot (x :: ys) := rfl
  rw [hbase, extendRoot_logRoot] at hverify
  exact logRoot_injective hverify.symm

/-- Soundness, membership form: a verifying proof means the
    entry really is in the committed history. -/
theorem inclusion_mem {zs ys : List Nat} {x : Nat}
    {p : InclusionProof}
    (hverify : verifyInclusion (logRoot zs) x p = true)
    (holder : p.olderRoot = logRoot ys) :
    x ∈ zs := by
  rw [inclusion_sound hverify holder]
  simp

/-- The newer list of a verifying proof is shorter than the
    history: the entry itself and the older history account
    for the rest. -/
theorem inclusion_newer_length_lt {zs ys : List Nat}
    {x : Nat} {p : InclusionProof}
    (hverify : verifyInclusion (logRoot zs) x p = true)
    (holder : p.olderRoot = logRoot ys) :
    p.newer.length < zs.length := by
  have h := inclusion_sound hverify holder
  rw [h]
  simp

/-- Tamper-evidence for the entry: for a fixed root, older
    root, and newer list, at most one entry value verifies. -/
theorem inclusion_entry_unique {root : MHash}
    {x y : Nat} {olderRoot : MHash} {newer : List Nat}
    (hx : verifyInclusion root x ⟨olderRoot, newer⟩ = true)
    (hy : verifyInclusion root y ⟨olderRoot, newer⟩ = true) :
    x = y := by
  rw [verifyInclusion_iff] at hx hy
  have h := extendRoot_injective (hx.trans hy.symm)
  exact MHash.leaf.inj (MHash.node.inj h).2

/-- Tamper-evidence for the older history: for a fixed
    root, entry, and newer list, at most one older root
    verifies. -/
theorem inclusion_olderRoot_unique {root : MHash}
    {x : Nat} {h₁ h₂ : MHash} {newer : List Nat}
    (h₁v : verifyInclusion root x ⟨h₁, newer⟩ = true)
    (h₂v : verifyInclusion root x ⟨h₂, newer⟩ = true) :
    h₁ = h₂ := by
  rw [verifyInclusion_iff] at h₁v h₂v
  have h := extendRoot_injective (h₁v.trans h₂v.symm)
  exact (MHash.node.inj h).1

/-- Proofs survive appends: if `p` proves `x` in `root`,
    then prepending the newly appended entries (newest-first)
    to the newer list proves `x` in the extended root. -/
theorem inclusion_extend {root : MHash} {x : Nat}
    {p : InclusionProof} {extra : List Nat}
    (h : verifyInclusion root x p = true) :
    verifyInclusion (extendRoot root extra) x
      ⟨p.olderRoot, extra ++ p.newer⟩ = true := by
  rw [verifyInclusion_iff] at h ⊢
  rw [extendRoot_append, h]

/-- The extended proof still pins the same decomposition,
    with the appended entries on top: soundness is not lost
    by extending. -/
theorem inclusion_extend_sound {zs ys : List Nat} {x : Nat}
    {p : InclusionProof} {extra : List Nat}
    (hverify : verifyInclusion (logRoot zs) x p = true)
    (holder : p.olderRoot = logRoot ys) :
    extra ++ zs = (extra ++ p.newer) ++ x :: ys := by
  rw [inclusion_sound hverify holder, List.append_assoc]

/-- Gate state: the Phase 71 log plus a counter of claims
    whose inclusion proof verified. -/
structure InclusionState where
  log : LogState
  verified : Nat
deriving DecidableEq, Repr

/-- Events: append to the log (Phase 71), or claim that an
    entry is in the committed history, with a proof. -/
inductive InclusionEvent where
  | append (claimedPrev : MHash) (x : Nat)
  | claim (x : Nat) (p : InclusionProof)
deriving DecidableEq, Repr

/-- The inclusion gate, one event. Appends delegate to the
    Phase 71 gate; a claim increments the counter only if
    its proof verifies against the current root, and never
    touches the log. -/
def stepInclusion (st : InclusionState) :
    InclusionEvent -> InclusionState
  | .append claimedPrev x =>
      ⟨stepLog st.log (.append claimedPrev x), st.verified⟩
  | .claim x p =>
      if verifyInclusion st.log.root x p then
        ⟨st.log, st.verified + 1⟩
      else
        st

/-- Run a stream of inclusion events. -/
def runInclusion (st : InclusionState)
    (evs : List InclusionEvent) : InclusionState :=
  evs.foldl stepInclusion st

/-- A claim whose proof does not verify is a total no-op:
    log and counter both unchanged. -/
theorem stepInclusion_bad_claim_inert
    {st : InclusionState} {x : Nat} {p : InclusionProof}
    (h : verifyInclusion st.log.root x p = false) :
    stepInclusion st (.claim x p) = st := by
  simp [stepInclusion, h]

/-- A claim whose proof verifies increments the counter by
    exactly one and leaves the log untouched. -/
theorem stepInclusion_good_claim
    {st : InclusionState} {x : Nat} {p : InclusionProof}
    (h : verifyInclusion st.log.root x p = true) :
    stepInclusion st (.claim x p)
      = ⟨st.log, st.verified + 1⟩ := by
  simp [stepInclusion, h]

/-- Claims never touch the log, good or bad. -/
theorem stepInclusion_claim_log (st : InclusionState)
    (x : Nat) (p : InclusionProof) :
    (stepInclusion st (.claim x p)).log = st.log := by
  by_cases h : verifyInclusion st.log.root x p = true
  · rw [stepInclusion_good_claim h]
  · rw [stepInclusion_bad_claim_inert
      (Bool.eq_false_iff.mpr h)]

/-- Appends are exactly Phase 71 appends on the log
    component — including stale-root inertness — and never
    change the verified counter. -/
theorem stepInclusion_append_log (st : InclusionState)
    (claimedPrev : MHash) (x : Nat) :
    stepInclusion st (.append claimedPrev x)
      = ⟨stepLog st.log (.append claimedPrev x),
          st.verified⟩ := rfl

/-- A claim the gate accepted against a real history really
    was in that history: the counter only counts genuinely
    included entries. -/
theorem claim_accepted_mem {st : InclusionState}
    {zs ys : List Nat} {x : Nat} {p : InclusionProof}
    (hroot : st.log.root = logRoot zs)
    (holder : p.olderRoot = logRoot ys)
    (haccepted : (stepInclusion st (.claim x p)).verified
      = st.verified + 1) :
    x ∈ zs := by
  by_cases h : verifyInclusion st.log.root x p = true
  · rw [hroot] at h
    exact inclusion_mem h holder
  · rw [stepInclusion_bad_claim_inert
      (Bool.eq_false_iff.mpr h)] at haccepted
    omega

/-- One event grows the verified counter by at most one. -/
theorem stepInclusion_verified_le (st : InclusionState)
    (ev : InclusionEvent) :
    (stepInclusion st ev).verified ≤ st.verified + 1 := by
  cases ev with
  | append claimedPrev x => simp [stepInclusion]
  | claim x p =>
      by_cases h : verifyInclusion st.log.root x p = true
      · rw [stepInclusion_good_claim h]
        simp
      · rw [stepInclusion_bad_claim_inert
          (Bool.eq_false_iff.mpr h)]
        omega


/-- Streams compose. -/

theorem runInclusion_append (st : InclusionState)
    (evs₁ evs₂ : List InclusionEvent) :
    runInclusion st (evs₁ ++ evs₂)
      = runInclusion (runInclusion st evs₁) evs₂ := by
  simp [runInclusion, List.foldl_append]

/-- A stream of `k` events verifies at most `k` claims. -/
theorem runInclusion_verified_le (st : InclusionState)
    (evs : List InclusionEvent) :
    (runInclusion st evs).verified
      ≤ st.verified + evs.length := by
  induction evs generalizing st with
  | nil => simp [runInclusion]
  | cons ev rest ih =>
      have h1 := stepInclusion_verified_le st ev
      have h2 := ih (st := stepInclusion st ev)
      simp [runInclusion] at h2 ⊢
      omega

/-- Concrete instance: history `[30, 20, 10]` (30 newest).
    Entry 20 is proved by older root `logRoot [10]` and
    newer list `[30]`; entry 21 with the same proof fails,
    as does 20 with a tampered newer list. The gate counts
    the good claim, ignores the bad one, and after appending
    40 the extended proof (newer `[40, 30]`) verifies
    against the new root while the old proof no longer
    does. -/
example :
    verifyInclusion (logRoot [30, 20, 10]) 20
      ⟨logRoot [10], [30]⟩ = true := by decide

example :
    verifyInclusion (logRoot [30, 20, 10]) 21
      ⟨logRoot [10], [30]⟩ = false := by decide

example :
    verifyInclusion (logRoot [30, 20, 10]) 20
      ⟨logRoot [10], [31]⟩ = false := by decide

example :
    let st : InclusionState :=
      ⟨⟨logRoot [30, 20, 10], 3⟩, 0⟩
    runInclusion st
        [.claim 20 ⟨logRoot [10], [30]⟩,
         .claim 21 ⟨logRoot [10], [30]⟩]
      = ⟨⟨logRoot [30, 20, 10], 3⟩, 1⟩ := by decide

example :
    verifyInclusion (logRoot [40, 30, 20, 10]) 20
      ⟨logRoot [10], [40, 30]⟩ = true := by decide

example :
    verifyInclusion (logRoot [40, 30, 20, 10]) 20
      ⟨logRoot [10], [30]⟩ = false := by decide
