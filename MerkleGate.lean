/-! Phase 68: Merkle gate — proof-carrying updates to a
committed root.

Earlier phases commit to state by replaying logs (Phases
58–67); a client who does not hold the log still needs a way
to check one entry against a published commitment, and the
gate needs a way to accept an update to one entry without
trusting the proposer. Phase 68 is that mechanism:

* a binary tree of `Nat` leaves hashes to a structural
  `MHash` root (`treeHash`). A Merkle path is the list of
  sibling hashes from the leaf upward, each tagged with the
  side the sibling sits on; `foldPath` rebuilds a candidate
  root from a claimed leaf and path, and `verifyProof`
  checks it against the committed root;
* completeness: the path `genPath` extracts for a real leaf
  always verifies against the tree's root
  (`genPath_verifies`), and its length is exactly the
  direction-list length (`genPath_length`);
* tamper-evidence: for a fixed path, at most one leaf value
  can verify against a given root (`tamper_leaf`), and at
  most one sibling hash can sit in any path position
  (`tamper_sibling`). The root determines the whole tree
  (`treeHash_injective`), so any change anywhere changes
  the root (`treeHash_ne_of_ne`);
* the gate: `update old new path` lands only if `old`
  verifies against the current root; a bad proof is inert
  (`stepMerkle_bad_proof_inert`). A landed update's new root
  verifies `new` on the same path
  (`stepMerkle_new_verifies`) and no longer verifies `old`
  when `old ≠ new` (`stepMerkle_old_evicted`). The proof
  update is exactly leaf replacement in the tree: replacing
  the leaf at the same directions yields a tree whose root
  is the gate's new root (`replaceAt_root`), with the same
  depth (`replaceAt_depth`) and the same path now proving
  the new leaf (`genPath_replaceAt`);
* streams compose (`runMerkle_append`) and accepted updates
  are counted exactly: the counter grows by at most one per
  event (`runMerkle_updates_le`).

Honest scope: `MHash` is a *structural* hash — the root is
the tree's shape with leaf values, not a fixed-size
cryptographic digest. What is proved is the Merkle
bookkeeping (path reconstruction, uniqueness of the leaf
and of each sibling for a fixed path/root, proof-gated
update = leaf replacement). Collision resistance of a real
hash function, and compressing `MHash` to a digest, are
trusted-computing-base items, not proved here; with a real
hash the tamper theorems would hold only up to collisions.
-/

/-- Structural hash of a tree: leaf values and node shape. -/
inductive MHash where
  | leaf (n : Nat)
  | node (l r : MHash)
deriving DecidableEq, Repr

/-- A binary tree of `Nat` leaves (the committed entries). -/
inductive MTree where
  | leaf (n : Nat)
  | node (l r : MTree)
deriving DecidableEq, Repr

/-- Hash a tree to its root. -/
def treeHash : MTree -> MHash
  | .leaf n => .leaf n
  | .node l r => .node (treeHash l) (treeHash r)

/-- Depth of a tree (a lone leaf has depth 0). -/
def treeDepth : MTree -> Nat
  | .leaf _ => 0
  | .node l r => Nat.max (treeDepth l) (treeDepth r) + 1

/-- A Merkle path: sibling hashes from the leaf upward.
    `(true, s)` means the sibling `s` sits on the left (the
    current node is the right child); `(false, s)` means the
    sibling sits on the right. -/
abbrev MPath := List (Bool × MHash)

/-- One path step: combine the current hash with a sibling. -/
def pathStep (h : MHash) : Bool × MHash -> MHash
  | (true, s) => .node s h
  | (false, s) => .node h s

/-- Rebuild a candidate root from a starting hash and a path,
    innermost step first. -/
def foldPath (h : MHash) : MPath -> MHash
  | [] => h
  | step :: rest => foldPath (pathStep h step) rest

/-- Paths compose: folding a concatenated path is folding
    the second part from where the first part ended. -/
theorem foldPath_append (h : MHash) (p q : MPath) :
    foldPath h (p ++ q) = foldPath (foldPath h p) q := by
  induction p generalizing h with
  | nil => rfl
  | cons step rest ih => exact ih (h := pathStep h step)

/-- Check a claimed leaf and path against a committed root. -/
def verifyProof (leaf : Nat) (path : MPath) (root : MHash) :
    Bool :=
  decide (foldPath (.leaf leaf) path = root)

theorem verifyProof_iff {leaf : Nat} {path : MPath}
    {root : MHash} :
    verifyProof leaf path root = true
      ↔ foldPath (.leaf leaf) path = root := by
  simp [verifyProof]

/-- Extract the leaf and its Merkle path at a direction list
    (`false` = go left, `true` = go right). `none` if the
    directions do not end exactly at a leaf. -/
def genPath : MTree -> List Bool -> Option (Nat × MPath)
  | .leaf n, [] => some (n, [])
  | .leaf _, _ :: _ => none
  | .node _ _, [] => none
  | .node l r, false :: ds =>
      (genPath l ds).map
        (fun np => (np.1, np.2 ++ [(false, treeHash r)]))
  | .node l r, true :: ds =>
      (genPath r ds).map
        (fun np => (np.1, np.2 ++ [(true, treeHash l)]))

/-- Completeness: a genuine path always verifies. -/
theorem genPath_verifies {t : MTree} {ds : List Bool}
    {n : Nat} {p : MPath} (h : genPath t ds = some (n, p)) :
    foldPath (.leaf n) p = treeHash t := by
  induction t generalizing ds n p with
  | leaf m =>
      cases ds with
      | nil =>
          simp [genPath] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
      | cons d ds => simp [genPath] at h
  | node l r ihl ihr =>
      cases ds with
      | nil => simp [genPath] at h
      | cons d ds =>
          cases d with
          | false =>
              cases hg : genPath l ds with
              | none => simp [genPath, hg] at h
              | some np =>
                  obtain ⟨m, q⟩ := np
                  simp [genPath, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  rw [foldPath_append]
                  simp [foldPath, pathStep, treeHash,
                    ihl hg]
          | true =>
              cases hg : genPath r ds with
              | none => simp [genPath, hg] at h
              | some np =>
                  obtain ⟨m, q⟩ := np
                  simp [genPath, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  rw [foldPath_append]
                  simp [foldPath, pathStep, treeHash,
                    ihr hg]

/-- A genuine path has one step per direction taken. -/
theorem genPath_length {t : MTree} {ds : List Bool}
    {n : Nat} {p : MPath} (h : genPath t ds = some (n, p)) :
    p.length = ds.length := by
  induction t generalizing ds n p with
  | leaf m =>
      cases ds with
      | nil =>
          simp [genPath] at h
          obtain ⟨-, rfl⟩ := h
          rfl
      | cons d ds => simp [genPath] at h
  | node l r ihl ihr =>
      cases ds with
      | nil => simp [genPath] at h
      | cons d ds =>
          cases d with
          | false =>
              cases hg : genPath l ds with
              | none => simp [genPath, hg] at h
              | some np =>
                  obtain ⟨m, q⟩ := np
                  simp [genPath, hg] at h
                  obtain ⟨-, rfl⟩ := h
                  simp [ihl hg]
          | true =>
              cases hg : genPath r ds with
              | none => simp [genPath, hg] at h
              | some np =>
                  obtain ⟨m, q⟩ := np
                  simp [genPath, hg] at h
                  obtain ⟨-, rfl⟩ := h
                  simp [ihr hg]

/-- Folding a fixed path is injective in the starting hash:
    two different starting hashes can never reach the same
    root along the same path. -/
theorem foldPath_injective {a b : MHash} {p : MPath}
    (h : foldPath a p = foldPath b p) : a = b := by
  induction p generalizing a b with
  | nil => exact h
  | cons step rest ih =>
      obtain ⟨side, s⟩ := step
      have h' := ih (a := pathStep a (side, s))
        (b := pathStep b (side, s)) h
      cases side with
      | false =>
          simp [pathStep] at h'
          exact h'
      | true =>
          simp [pathStep] at h'
          exact h'

/-- Tamper-evidence for the leaf: at most one leaf value
    verifies against a given root along a given path. -/
theorem tamper_leaf {a b : Nat} {p : MPath} {root : MHash}
    (ha : verifyProof a p root = true)
    (hb : verifyProof b p root = true) : a = b := by
  rw [verifyProof_iff] at ha hb
  have h := foldPath_injective (p := p) (ha.trans hb.symm)
  exact MHash.leaf.inj h

/-- Tamper-evidence for siblings: at most one sibling hash
    can occupy a given path position for a given leaf, side,
    remaining path, and root. -/
theorem tamper_sibling {n : Nat} {side : Bool}
    {x y : MHash} {p : MPath} {root : MHash}
    (hx : verifyProof n ((side, x) :: p) root = true)
    (hy : verifyProof n ((side, y) :: p) root = true) :
    x = y := by
  rw [verifyProof_iff] at hx hy
  have h := foldPath_injective (p := p) (hx.trans hy.symm)
  cases side with
  | false =>
      simp [pathStep] at h
      exact h
  | true =>
      simp [pathStep] at h
      exact h

/-- The root determines the whole tree. -/
theorem treeHash_injective {t₁ t₂ : MTree}
    (h : treeHash t₁ = treeHash t₂) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | leaf n =>
      cases t₂ with
      | leaf m =>
          simp [treeHash] at h
          rw [h]
      | node l r => simp [treeHash] at h
  | node l r ihl ihr =>
      cases t₂ with
      | leaf m => simp [treeHash] at h
      | node l' r' =>
          simp [treeHash] at h
          rw [ihl h.1, ihr h.2]

/-- Any change to the tree changes the root. -/
theorem treeHash_ne_of_ne {t₁ t₂ : MTree} (h : t₁ ≠ t₂) :
    treeHash t₁ ≠ treeHash t₂ :=
  fun he => h (treeHash_injective he)

/-- Replace the leaf at a direction list, if it ends exactly
    at a leaf. -/
def replaceAt : MTree -> List Bool -> Nat -> Option MTree
  | .leaf _, [], new => some (.leaf new)
  | .leaf _, _ :: _, _ => none
  | .node _ _, [], _ => none
  | .node l r, false :: ds, new =>
      (replaceAt l ds new).map (fun l' => .node l' r)
  | .node l r, true :: ds, new =>
      (replaceAt r ds new).map (fun r' => .node l r')

/-- Replacement preserves depth (shape is untouched). -/
theorem replaceAt_depth {t t' : MTree} {ds : List Bool}
    {new : Nat} (h : replaceAt t ds new = some t') :
    treeDepth t' = treeDepth t := by
  induction t generalizing ds t' with
  | leaf m =>
      cases ds with
      | nil =>
          simp [replaceAt] at h
          rw [← h]
          rfl
      | cons d ds => simp [replaceAt] at h
  | node l r ihl ihr =>
      cases ds with
      | nil => simp [replaceAt] at h
      | cons d ds =>
          cases d with
          | false =>
              cases hr : replaceAt l ds new with
              | none => simp [replaceAt, hr] at h
              | some l' =>
                  simp [replaceAt, hr] at h
                  rw [← h]
                  simp [treeDepth, ihl hr]
          | true =>
              cases hr : replaceAt r ds new with
              | none => simp [replaceAt, hr] at h
              | some r' =>
                  simp [replaceAt, hr] at h
                  rw [← h]
                  simp [treeDepth, ihr hr]

/-- The gate's proof update is exactly leaf replacement:
    the replaced tree's root is the new leaf folded along
    the old leaf's path. -/
theorem replaceAt_root {t t' : MTree} {ds : List Bool}
    {old new : Nat} {p : MPath}
    (hg : genPath t ds = some (old, p))
    (hr : replaceAt t ds new = some t') :
    treeHash t' = foldPath (.leaf new) p := by
  induction t generalizing ds t' old p with
  | leaf m =>
      cases ds with
      | nil =>
          simp [genPath] at hg
          obtain ⟨-, rfl⟩ := hg
          simp [replaceAt] at hr
          rw [← hr]
          rfl
      | cons d ds => simp [genPath] at hg
  | node l r ihl ihr =>
      cases ds with
      | nil => simp [genPath] at hg
      | cons d ds =>
          cases d with
          | false =>
              cases hgl : genPath l ds with
              | none => simp [genPath, hgl] at hg
              | some np =>
                  obtain ⟨m, q⟩ := np
                  simp [genPath, hgl] at hg
                  obtain ⟨rfl, rfl⟩ := hg
                  cases hrl : replaceAt l ds new with
                  | none => simp [replaceAt, hrl] at hr
                  | some l' =>
                      simp [replaceAt, hrl] at hr
                      rw [← hr, foldPath_append]
                      simp [foldPath, pathStep, treeHash,
                        ihl hgl hrl]
          | true =>
              cases hgr : genPath r ds with
              | none => simp [genPath, hgr] at hg
              | some np =>
                  obtain ⟨m, q⟩ := np
                  simp [genPath, hgr] at hg
                  obtain ⟨rfl, rfl⟩ := hg
                  cases hrr : replaceAt r ds new with
                  | none => simp [replaceAt, hrr] at hr
                  | some r' =>
                      simp [replaceAt, hrr] at hr
                      rw [← hr, foldPath_append]
                      simp [foldPath, pathStep, treeHash,
                        ihr hgr hrr]

/-- After replacement, the same path proves the new leaf:
    sibling subtrees are unchanged, so the path is too. -/
theorem genPath_replaceAt {t t' : MTree} {ds : List Bool}
    {old new : Nat} {p : MPath}
    (hg : genPath t ds = some (old, p))
    (hr : replaceAt t ds new = some t') :
    genPath t' ds = some (new, p) := by
  induction t generalizing ds t' old p with
  | leaf m =>
      cases ds with
      | nil =>
          simp [genPath] at hg
          obtain ⟨-, rfl⟩ := hg
          simp [replaceAt] at hr
          rw [← hr]
          rfl
      | cons d ds => simp [genPath] at hg
  | node l r ihl ihr =>
      cases ds with
      | nil => simp [genPath] at hg
      | cons d ds =>
          cases d with
          | false =>
              cases hgl : genPath l ds with
              | none => simp [genPath, hgl] at hg
              | some np =>
                  obtain ⟨m, q⟩ := np
                  simp [genPath, hgl] at hg
                  obtain ⟨rfl, rfl⟩ := hg
                  cases hrl : replaceAt l ds new with
                  | none => simp [replaceAt, hrl] at hr
                  | some l' =>
                      simp [replaceAt, hrl] at hr
                      rw [← hr]
                      simp [genPath, ihl hgl hrl]
          | true =>
              cases hgr : genPath r ds with
              | none => simp [genPath, hgr] at hg
              | some np =>
                  obtain ⟨m, q⟩ := np
                  simp [genPath, hgr] at hg
                  obtain ⟨rfl, rfl⟩ := hg
                  cases hrr : replaceAt r ds new with
                  | none => simp [replaceAt, hrr] at hr
                  | some r' =>
                      simp [replaceAt, hrr] at hr
                      rw [← hr]
                      simp [genPath, ihr hgr hrr]

/-- Gate state: the committed root and the count of accepted
    proof-carrying updates. -/
structure MerkleState where
  root : MHash
  updates : Nat
deriving DecidableEq, Repr

/-- The only event: replace `old` by `new`, carrying the
    Merkle path that is claimed to prove `old`. -/
inductive MerkleEvent where
  | update (old new : Nat) (path : MPath)
deriving DecidableEq, Repr

/-- The Merkle gate, one event. The update lands only if the
    proof verifies `old` against the current root; the new
    root is `new` folded along the same path. A bad proof
    leaves the state untouched. -/
def stepMerkle (st : MerkleState) : MerkleEvent -> MerkleState
  | .update old new path =>
      if verifyProof old path st.root then
        ⟨foldPath (.leaf new) path, st.updates + 1⟩
      else
        st

/-- Run a stream of Merkle events. -/
def runMerkle (st : MerkleState) (evs : List MerkleEvent) :
    MerkleState :=
  evs.foldl stepMerkle st

/-- A bad proof is inert: root and counter both unchanged. -/
theorem stepMerkle_bad_proof_inert {st : MerkleState}
    {old new : Nat} {path : MPath}
    (h : verifyProof old path st.root = false) :
    stepMerkle st (.update old new path) = st := by
  simp [stepMerkle, h]

/-- A good proof lands exactly as specified. -/
theorem stepMerkle_good_proof {st : MerkleState}
    {old new : Nat} {path : MPath}
    (h : verifyProof old path st.root = true) :
    stepMerkle st (.update old new path)
      = ⟨foldPath (.leaf new) path, st.updates + 1⟩ := by
  simp [stepMerkle, h]

/-- After a landed update, the new leaf verifies against the
    new root on the same path. -/
theorem stepMerkle_new_verifies {st : MerkleState}
    {old new : Nat} {path : MPath}
    (h : verifyProof old path st.root = true) :
    verifyProof new path
      (stepMerkle st (.update old new path)).root = true := by
  rw [stepMerkle_good_proof h]
  simp [verifyProof]

/-- After a landed update to a different value, the old leaf
    no longer verifies: the old proof is evicted, not merely
    superseded. -/
theorem stepMerkle_old_evicted {st : MerkleState}
    {old new : Nat} {path : MPath}
    (h : verifyProof old path st.root = true)
    (hne : old ≠ new) :
    verifyProof old path
      (stepMerkle st (.update old new path)).root = false := by
  cases hv : verifyProof old path
      (stepMerkle st (.update old new path)).root with
  | false => rfl
  | true =>
      exfalso
      exact hne (tamper_leaf hv
        (stepMerkle_new_verifies h))

/-- Updating a leaf to its own value keeps the root (the
    counter still records the accepted update). -/
theorem stepMerkle_same_value_root {st : MerkleState}
    {old : Nat} {path : MPath}
    (h : verifyProof old path st.root = true) :
    (stepMerkle st (.update old old path)).root = st.root := by
  rw [stepMerkle_good_proof h]
  simp
  exact verifyProof_iff.mp h

/-- One event grows the accepted-update counter by at most
    one. -/
theorem stepMerkle_updates_le (st : MerkleState)
    (ev : MerkleEvent) :
    (stepMerkle st ev).updates ≤ st.updates + 1 := by
  cases ev with
  | update old new path =>
      by_cases h : verifyProof old path st.root = true
      · rw [stepMerkle_good_proof h]
        simp
      · have hf : verifyProof old path st.root = false := by
          cases hv : verifyProof old path st.root with
          | false => rfl
          | true => exact absurd hv h
        rw [stepMerkle_bad_proof_inert hf]
        omega

/-- Streams compose. -/
theorem runMerkle_append (st : MerkleState)
    (evs₁ evs₂ : List MerkleEvent) :
    runMerkle st (evs₁ ++ evs₂)
      = runMerkle (runMerkle st evs₁) evs₂ := by
  simp [runMerkle, List.foldl_append]

/-- A stream of `k` events accepts at most `k` updates. -/
theorem runMerkle_updates_le (st : MerkleState)
    (evs : List MerkleEvent) :
    (runMerkle st evs).updates ≤ st.updates + evs.length := by
  induction evs generalizing st with
  | nil => simp [runMerkle]
  | cons ev rest ih =>
      have h1 := stepMerkle_updates_le st ev
      have h2 := ih (st := stepMerkle st ev)
      simp [runMerkle] at h2 ⊢
      omega

/-- Concrete instance: leaves 10, 20, 30, 40. The path for
    30 (right subtree, left leaf) verifies; a tampered leaf,
    a tampered sibling, and the old leaf after a proof-gated
    update to 99 all fail; the new leaf verifies; a bad
    proof leaves the gate state untouched. -/
def demoTree : MTree :=
  .node (.node (.leaf 10) (.leaf 20))
    (.node (.leaf 30) (.leaf 40))

def demoPath : MPath :=
  [(false, .leaf 40),
   (true, .node (.leaf 10) (.leaf 20))]

example : genPath demoTree [true, false]
    = some (30, demoPath) := by decide

example : verifyProof 30 demoPath (treeHash demoTree)
    = true := by decide

example : verifyProof 31 demoPath (treeHash demoTree)
    = false := by decide

example : verifyProof 30
    [(false, .leaf 41),
     (true, .node (.leaf 10) (.leaf 20))]
    (treeHash demoTree) = false := by decide

example :
    let st : MerkleState := ⟨treeHash demoTree, 0⟩
    let st' := stepMerkle st (.update 30 99 demoPath)
    verifyProof 99 demoPath st'.root = true
      ∧ verifyProof 30 demoPath st'.root = false
      ∧ st'.updates = 1 := by decide

example :
    stepMerkle ⟨treeHash demoTree, 0⟩
        (.update 31 99 demoPath)
      = ⟨treeHash demoTree, 0⟩ := by decide
