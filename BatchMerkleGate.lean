import MerkleGate

/-! Phase 69: Batch Merkle gate — atomic multi-entry updates
to a committed root.

Phase 68 accepts one proof-carrying update at a time, so a
client changing two entries can land the first and fail the
second, leaving the committed root half-updated. Phase 69 is
the atomic version, in the spirit of the Phase 39 transaction
gate but for proof-carrying updates:

* `applyMerkleBatch` walks a batch of Phase 68 update events,
  checking each proof against the root produced by the
  previous updates in the batch (sibling hashes must be
  refreshed as the root evolves). It returns `some` final
  state only if every proof verifies, and `none` at the
  first bad proof;
* `stepMerkleBatch` is the gate: a fully verifying batch
  lands whole, a batch with any bad proof is inert — root
  and counter exactly as before, even if a prefix of the
  batch verified (`stepMerkleBatch_rollback`). No partial
  application, ever;
* a landed batch is exactly the sequential Phase 68 run
  (`applyMerkleBatch_some_eq_runMerkle`), and conversely a
  sequential run that accepted every event is exactly a
  landed batch (`applyMerkleBatch_of_runMerkle_full`), so
  atomicity changes nothing when all proofs are good — it
  only removes the half-updated outcome;
* exact accounting: a landed batch grows the counter by
  exactly its length (`applyMerkleBatch_some_updates`), a
  rolled-back batch by zero, and any batch by at most its
  length (`stepMerkleBatch_updates_le`); streams of batches
  compose (`runMerkleBatches_append`) and singleton batches
  are exactly the Phase 68 stream
  (`runMerkleBatches_singletons_eq_runMerkle`).

Honest scope: proofs inside a batch are checked against the
evolving root, so the proposer must refresh sibling hashes
for later updates whose subtrees changed — the gate does not
repair stale paths (Phase 34's repair idea is not applied
here). `MHash` is still the structural hash of Phase 68, not
a cryptographic digest; collision resistance remains a TCB
item. Atomicity is about this gate's state transition, not
about durability or concurrent writers (Phases 54/56 cover
those separately; they are not composed here).
-/

/-- Walk a batch of proof-carrying updates, checking each
    proof against the root the previous updates produced.
    `some` final state iff every proof verifies; `none` at
    the first bad proof. -/
def applyMerkleBatch : MerkleState -> List MerkleEvent ->
    Option MerkleState
  | st, [] => some st
  | st, .update old new path :: rest =>
      if verifyProof old path st.root then
        applyMerkleBatch
          ⟨foldPath (.leaf new) path, st.updates + 1⟩ rest
      else
        none

/-- The batch gate, one batch: land whole or not at all. -/
def stepMerkleBatch (st : MerkleState)
    (batch : List MerkleEvent) : MerkleState :=
  (applyMerkleBatch st batch).getD st

/-- Run a stream of batches. -/
def runMerkleBatches (st : MerkleState)
    (batches : List (List MerkleEvent)) : MerkleState :=
  batches.foldl stepMerkleBatch st

theorem applyMerkleBatch_nil (st : MerkleState) :
    applyMerkleBatch st [] = some st := rfl

/-- A bad proof anywhere the walk reaches kills the batch. -/
theorem applyMerkleBatch_cons_bad {st : MerkleState}
    {old new : Nat} {path : MPath} {rest : List MerkleEvent}
    (h : verifyProof old path st.root = false) :
    applyMerkleBatch st (.update old new path :: rest)
      = none := by
  simp [applyMerkleBatch, h]

/-- A good first proof continues the walk from the updated
    root. -/
theorem applyMerkleBatch_cons_good {st : MerkleState}
    {old new : Nat} {path : MPath} {rest : List MerkleEvent}
    (h : verifyProof old path st.root = true) :
    applyMerkleBatch st (.update old new path :: rest)
      = applyMerkleBatch
          ⟨foldPath (.leaf new) path, st.updates + 1⟩ rest := by
  simp [applyMerkleBatch, h]

/-- Atomicity / rollback: if the batch does not fully verify,
    the gate state is exactly the pre-batch state — root and
    counter untouched, however much of the prefix verified. -/
theorem stepMerkleBatch_rollback {st : MerkleState}
    {batch : List MerkleEvent}
    (h : applyMerkleBatch st batch = none) :
    stepMerkleBatch st batch = st := by
  simp [stepMerkleBatch, h]

/-- A fully verifying batch lands as the walk's final state. -/
theorem stepMerkleBatch_of_some {st st' : MerkleState}
    {batch : List MerkleEvent}
    (h : applyMerkleBatch st batch = some st') :
    stepMerkleBatch st batch = st' := by
  simp [stepMerkleBatch, h]

theorem stepMerkleBatch_nil (st : MerkleState) :
    stepMerkleBatch st [] = st := rfl

/-- A singleton batch is exactly the Phase 68 gate. -/
theorem stepMerkleBatch_singleton (st : MerkleState)
    (ev : MerkleEvent) :
    stepMerkleBatch st [ev] = stepMerkle st ev := by
  cases ev with
  | update old new path =>
      by_cases h : verifyProof old path st.root = true
      · rw [stepMerkle_good_proof h]
        simp [stepMerkleBatch, applyMerkleBatch, h]
      · have hf : verifyProof old path st.root = false := by
          cases hv : verifyProof old path st.root with
          | false => rfl
          | true => exact absurd hv h
        rw [stepMerkle_bad_proof_inert hf]
        simp [stepMerkleBatch, applyMerkleBatch, hf]

/-- Exact accounting for a landed batch: the counter grows by
    exactly the batch length — every update counted once. -/
theorem applyMerkleBatch_some_updates {st st' : MerkleState}
    {batch : List MerkleEvent}
    (h : applyMerkleBatch st batch = some st') :
    st'.updates = st.updates + batch.length := by
  induction batch generalizing st with
  | nil =>
      simp [applyMerkleBatch] at h
      rw [← h]
      simp
  | cons ev rest ih =>
      cases ev with
      | update old new path =>
          by_cases hv : verifyProof old path st.root = true
          · rw [applyMerkleBatch_cons_good hv] at h
            have := ih h
            simp at this ⊢
            omega
          · have hf : verifyProof old path st.root = false := by
              cases hvv : verifyProof old path st.root with
              | false => rfl
              | true => exact absurd hvv hv
            rw [applyMerkleBatch_cons_bad hf] at h
            cases h

/-- A landed batch is exactly the sequential Phase 68 run:
    atomicity removes the half-updated outcome, nothing
    else. -/
theorem applyMerkleBatch_some_eq_runMerkle
    {st st' : MerkleState} {batch : List MerkleEvent}
    (h : applyMerkleBatch st batch = some st') :
    st' = runMerkle st batch := by
  induction batch generalizing st with
  | nil =>
      simp [applyMerkleBatch] at h
      rw [← h]
      rfl
  | cons ev rest ih =>
      cases ev with
      | update old new path =>
          by_cases hv : verifyProof old path st.root = true
          · rw [applyMerkleBatch_cons_good hv] at h
            rw [ih h]
            show _ = runMerkle (stepMerkle st
                (.update old new path)) rest
            rw [stepMerkle_good_proof hv]
          · have hf : verifyProof old path st.root = false := by
              cases hvv : verifyProof old path st.root with
              | false => rfl
              | true => exact absurd hvv hv
            rw [applyMerkleBatch_cons_bad hf] at h
            cases h

/-- Converse: a sequential run that accepted every event is
    exactly a landed batch — no good batch is refused. -/
theorem applyMerkleBatch_of_runMerkle_full
    {st : MerkleState} {batch : List MerkleEvent}
    (h : (runMerkle st batch).updates
      = st.updates + batch.length) :
    applyMerkleBatch st batch = some (runMerkle st batch) := by
  induction batch generalizing st with
  | nil => rfl
  | cons ev rest ih =>
      cases ev with
      | update old new path =>
          by_cases hv : verifyProof old path st.root = true
          · have hunfold : runMerkle st
                (.update old new path :: rest)
                = runMerkle
                    ⟨foldPath (.leaf new) path,
                      st.updates + 1⟩ rest := by
              show runMerkle (stepMerkle st
                  (.update old new path)) rest = _
              rw [stepMerkle_good_proof hv]
            rw [applyMerkleBatch_cons_good hv, hunfold]
            apply ih
            rw [hunfold] at h
            simp only [List.length_cons] at h
            simp
            omega
          · exfalso
            have hf : verifyProof old path st.root = false := by
              cases hvv : verifyProof old path st.root with
              | false => rfl
              | true => exact absurd hvv hv
            have hle := runMerkle_updates_le
              (stepMerkle st (.update old new path)) rest
            rw [stepMerkle_bad_proof_inert hf] at hle
            have hunfold : runMerkle st
                (.update old new path :: rest)
                = runMerkle st rest := by
              show runMerkle (stepMerkle st
                  (.update old new path)) rest = _
              rw [stepMerkle_bad_proof_inert hf]
            rw [hunfold] at h
            simp only [List.length_cons] at h
            omega

/-- Batches split: walking `a ++ b` is walking `b` from
    wherever `a` landed, when `a` lands. -/
theorem applyMerkleBatch_append_of_some
    {st mid : MerkleState} {a b : List MerkleEvent}
    (h : applyMerkleBatch st a = some mid) :
    applyMerkleBatch st (a ++ b) = applyMerkleBatch mid b := by
  induction a generalizing st with
  | nil =>
      simp [applyMerkleBatch] at h
      rw [← h]
      simp
  | cons ev rest ih =>
      cases ev with
      | update old new path =>
          by_cases hv : verifyProof old path st.root = true
          · rw [applyMerkleBatch_cons_good hv] at h
            simp only [List.cons_append]
            rw [applyMerkleBatch_cons_good hv]
            exact ih h
          · have hf : verifyProof old path st.root = false := by
              cases hvv : verifyProof old path st.root with
              | false => rfl
              | true => exact absurd hvv hv
            rw [applyMerkleBatch_cons_bad hf] at h
            cases h

/-- A failing prefix poisons the whole concatenated batch:
    appending more updates cannot rescue a bad proof. -/
theorem applyMerkleBatch_append_of_none
    {st : MerkleState} {a b : List MerkleEvent}
    (h : applyMerkleBatch st a = none) :
    applyMerkleBatch st (a ++ b) = none := by
  induction a generalizing st with
  | nil => simp [applyMerkleBatch] at h
  | cons ev rest ih =>
      cases ev with
      | update old new path =>
          by_cases hv : verifyProof old path st.root = true
          · rw [applyMerkleBatch_cons_good hv] at h
            simp only [List.cons_append]
            rw [applyMerkleBatch_cons_good hv]
            exact ih h
          · have hf : verifyProof old path st.root = false := by
              cases hvv : verifyProof old path st.root with
              | false => rfl
              | true => exact absurd hvv hv
            simp only [List.cons_append]
            exact applyMerkleBatch_cons_bad hf

/-- One batch grows the counter by at most its length. -/
theorem stepMerkleBatch_updates_le (st : MerkleState)
    (batch : List MerkleEvent) :
    (stepMerkleBatch st batch).updates
      ≤ st.updates + batch.length := by
  cases h : applyMerkleBatch st batch with
  | none =>
      rw [stepMerkleBatch_rollback h]
      omega
  | some st' =>
      simp [stepMerkleBatch_of_some h,
        applyMerkleBatch_some_updates h]

/-- Streams of batches compose. -/
theorem runMerkleBatches_append (st : MerkleState)
    (bs cs : List (List MerkleEvent)) :
    runMerkleBatches st (bs ++ cs)
      = runMerkleBatches (runMerkleBatches st bs) cs := by
  simp [runMerkleBatches, List.foldl_append]

/-- A stream of batches accepts at most the total number of
    updates across all batches. -/
theorem runMerkleBatches_updates_le (st : MerkleState)
    (batches : List (List MerkleEvent)) :
    (runMerkleBatches st batches).updates
      ≤ st.updates
        + (batches.map List.length).sum := by
  induction batches generalizing st with
  | nil => simp [runMerkleBatches]
  | cons batch rest ih =>
      have h1 := stepMerkleBatch_updates_le st batch
      have h2 := ih (st := stepMerkleBatch st batch)
      simp [runMerkleBatches] at h2 ⊢
      omega

/-- Singleton batches are exactly the Phase 68 stream: the
    batch gate is a strict generalisation, not a new
    semantics. -/
theorem runMerkleBatches_singletons_eq_runMerkle
    (st : MerkleState) (evs : List MerkleEvent) :
    runMerkleBatches st (evs.map fun ev => [ev])
      = runMerkle st evs := by
  induction evs generalizing st with
  | nil => rfl
  | cons ev rest ih =>
      simp only [List.map_cons]
      show runMerkleBatches (stepMerkleBatch st [ev])
          (rest.map fun ev => [ev]) = _
      rw [stepMerkleBatch_singleton, ih]
      rfl

/-- Concrete instance on the Phase 68 demo tree (leaves
    10, 20, 30, 40). The path for 10 against the initial
    root, and the same path refreshed after 30 → 99 changed
    the right subtree. -/
def demoPath10 : MPath :=
  [(false, .leaf 20),
   (false, .node (.leaf 30) (.leaf 40))]

def demoPath10' : MPath :=
  [(false, .leaf 20),
   (false, .node (.leaf 99) (.leaf 40))]

def demoPath99' : MPath :=
  [(false, .leaf 40),
   (true, .node (.leaf 11) (.leaf 20))]

/-- A two-entry batch with refreshed sibling hashes lands
    whole: both new leaves verify (on their refreshed
    paths), the counter grows by exactly 2. -/
example :
    let st : MerkleState := ⟨treeHash demoTree, 0⟩
    let st' := stepMerkleBatch st
      [.update 30 99 demoPath, .update 10 11 demoPath10']
    verifyProof 99 demoPath99' st'.root = true
      ∧ verifyProof 11 demoPath10' st'.root = true
      ∧ st'.updates = 2 := by decide

/-- The same batch with a stale (unrefreshed) second path
    rolls back entirely — root and counter untouched — even
    though its first update verifies; the sequential Phase
    68 run of the same events half-lands (counter 1, root
    changed). That half-updated outcome is what atomicity
    removes. -/
example :
    let st : MerkleState := ⟨treeHash demoTree, 0⟩
    stepMerkleBatch st
        [.update 30 99 demoPath, .update 10 11 demoPath10]
      = st
    ∧ (runMerkle st
        [.update 30 99 demoPath,
          .update 10 11 demoPath10]).updates = 1
    ∧ (runMerkle st
        [.update 30 99 demoPath,
          .update 10 11 demoPath10]).root ≠ st.root := by
  decide
