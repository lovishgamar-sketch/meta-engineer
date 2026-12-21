import MerkleGate

/-! Phase 70: Sparse Merkle gate — keyed entries with
proofs of absence.

Phases 68–69 commit to a fixed list of entries: every leaf
holds a value, so a client can prove what an entry *is* but
never that an entry *does not exist*. Phase 70 is the sparse
version, the shape real authenticated dictionaries use:

* a key is a direction list (`List Bool`); the leaf at that
  key holds `enc v`, where `enc none = 0` (absent) and
  `enc (some v) = v + 1`, so absence is a concrete leaf
  value a Merkle path can prove, not a missing slot;
* `getAt` reads a key as `Option (Option Nat)`: outer `none`
  means the key does not end at a leaf of this tree, inner
  `none` means the key is genuinely absent, `some (some v)`
  means present with value `v`;
* absence is provable and sound: a genuine path for an
  absent key verifies leaf `0` and no value verifies along
  it (`absence_proof_sound`, `absence_no_value_verifies`),
  and if leaf `0` verifies along a genuine path the key
  really is absent (`absence_of_verify`);
* `setAt` (insert/update/delete, delete = set to `none`)
  changes exactly one key: the set key reads back the new
  value (`getAt_setAt_self`), every other key keeps its old
  reading (`getAt_setAt_other`, via
  `genPath_replaceAt_ne` — the other key's *path* may change
  because a sibling hash changed, its value cannot), depth
  is preserved, and overwriting is just replacing
  (`replaceAt_overwrite`);
* the empty tree of any depth has every key of that depth
  absent (`getAt_emptyTree`);
* the gate reuses Phase 68 wholesale: a `set old new path`
  event is the Phase 68 update of `enc old` to `enc new`, so
  insert-into-absence and delete-to-absence are proof-gated
  exactly like updates — a bad proof is inert
  (`stepSparse_bad_proof_inert`), a landed insert evicts the
  absence proof (`stepSparse_insert_evicts_absence`), a
  landed delete evicts the value proof
  (`stepSparse_delete_evicts_value`), streams are exactly
  Phase 68 streams of the encoded events
  (`runSparse_eq_runMerkle`), and the counter grows by at
  most one per event (`runSparse_updates_le`).

Honest scope: keys are raw direction lists of fixed depth —
no key hashing, no variable-depth compression of empty
subtrees (a depth-`d` tree really has `2^d` leaves here;
production sparse trees compress, that optimisation and its
correctness are not proved). `MHash` is still the structural
hash of Phase 68, so collision resistance remains a TCB
item. What is proved is the sparse bookkeeping: absence is
a provable, sound, unique leaf state, and proof-gated
insert/delete touch exactly the claimed key.
-/

/-- Encode an optional value as a leaf: absent is `0`,
    present values shift up by one so they never collide
    with absence. -/
def enc : Option Nat -> Nat
  | none => 0
  | some v => v + 1

/-- Decode a leaf back to an optional value. -/
def dec : Nat -> Option Nat
  | 0 => none
  | v + 1 => some v

theorem dec_enc (v : Option Nat) : dec (enc v) = v := by
  cases v with
  | none => rfl
  | some v => rfl

theorem enc_injective {a b : Option Nat}
    (h : enc a = enc b) : a = b := by
  have := congrArg dec h
  rwa [dec_enc, dec_enc] at this

theorem enc_some_ne_zero (v : Nat) : enc (some v) ≠ 0 := by
  simp [enc]

/-- Read the key `ds`: outer `none` = not a leaf key of this
    tree, `some none` = absent, `some (some v)` = present. -/
def getAt (t : MTree) (ds : List Bool) :
    Option (Option Nat) :=
  (genPath t ds).map (fun np => dec np.1)

/-- Set key `ds` to `v` (`none` deletes). -/
def setAt (t : MTree) (ds : List Bool) (v : Option Nat) :
    Option MTree :=
  replaceAt t ds (enc v)

theorem getAt_of_genPath {t : MTree} {ds : List Bool}
    {n : Nat} {p : MPath} (h : genPath t ds = some (n, p)) :
    getAt t ds = some (dec n) := by
  simp [getAt, h]

/-- Absence, characterised: `getAt` reports absent exactly
    when the genuine path proves leaf `0`. -/
theorem getAt_absent_iff {t : MTree} {ds : List Bool} :
    getAt t ds = some none
      ↔ ∃ p, genPath t ds = some (0, p) := by
  constructor
  · intro h
    cases hg : genPath t ds with
    | none => simp [getAt, hg] at h
    | some np =>
        obtain ⟨n, p⟩ := np
        simp [getAt, hg] at h
        cases n with
        | zero => exact ⟨p, rfl⟩
        | succ v => simp [dec] at h
  · rintro ⟨p, hp⟩
    rw [getAt_of_genPath hp]
    rfl

/-- Presence, characterised likewise. -/
theorem getAt_present_iff {t : MTree} {ds : List Bool}
    {v : Nat} :
    getAt t ds = some (some v)
      ↔ ∃ p, genPath t ds = some (v + 1, p) := by
  constructor
  · intro h
    cases hg : genPath t ds with
    | none => simp [getAt, hg] at h
    | some np =>
        obtain ⟨n, p⟩ := np
        simp [getAt, hg] at h
        cases n with
        | zero => simp [dec] at h
        | succ w =>
            simp [dec] at h
            subst h
            exact ⟨p, rfl⟩
  · rintro ⟨p, hp⟩
    rw [getAt_of_genPath hp]
    rfl

/-- A genuine absence proof verifies leaf `0` against the
    root: non-membership is checkable by a client who holds
    only the root. -/
theorem absence_proof_sound {t : MTree} {ds : List Bool}
    {p : MPath} (h : genPath t ds = some (0, p)) :
    verifyProof 0 p (treeHash t) = true := by
  rw [verifyProof_iff]
  exact genPath_verifies h

/-- Along a genuine absence path, no value verifies: the
    absence proof cannot be repurposed as a presence proof. -/
theorem absence_no_value_verifies {t : MTree}
    {ds : List Bool} {p : MPath} {v : Nat}
    (h : genPath t ds = some (0, p)) :
    verifyProof (v + 1) p (treeHash t) = false := by
  cases hv : verifyProof (v + 1) p (treeHash t) with
  | false => rfl
  | true =>
      exfalso
      have hEq := tamper_leaf hv (absence_proof_sound h)
      omega

/-- Conversely, if leaf `0` verifies along the genuine path
    for a key, that key really is absent. -/
theorem absence_of_verify {t : MTree} {ds : List Bool}
    {n : Nat} {p : MPath} (hg : genPath t ds = some (n, p))
    (hv : verifyProof 0 p (treeHash t) = true) : n = 0 := by
  have hgen : verifyProof n p (treeHash t) = true := by
    rw [verifyProof_iff]
    exact genPath_verifies hg
  exact tamper_leaf hgen hv

/-- Replacing one leaf cannot change another key's leaf
    value. The other key's path may change (a sibling hash
    on it changed); its value cannot. -/
theorem genPath_replaceAt_ne {t t' : MTree}
    {ds ds' : List Bool} {new n : Nat} {p' : MPath}
    (hne : ds' ≠ ds) (hg : genPath t ds' = some (n, p'))
    (hr : replaceAt t ds new = some t') :
    ∃ p'', genPath t' ds' = some (n, p'') := by
  induction t generalizing ds ds' t' n p' with
  | leaf m =>
      cases ds with
      | nil =>
          cases ds' with
          | nil => exact absurd rfl hne
          | cons d rest => simp [genPath] at hg
      | cons d rest => simp [replaceAt] at hr
  | node l r ihl ihr =>
      cases ds with
      | nil => simp [replaceAt] at hr
      | cons d rest =>
          cases ds' with
          | nil => simp [genPath] at hg
          | cons d' rest' =>
              cases d with
              | false =>
                  cases hrl : replaceAt l rest new with
                  | none => simp [replaceAt, hrl] at hr
                  | some l' =>
                      simp [replaceAt, hrl] at hr
                      cases d' with
                      | false =>
                          cases hgl : genPath l rest' with
                          | none => simp [genPath, hgl] at hg
                          | some np =>
                              obtain ⟨m, q⟩ := np
                              simp [genPath, hgl] at hg
                              obtain ⟨rfl, -⟩ := hg
                              have hne' : rest' ≠ rest :=
                                fun hh => hne (by simp [hh])
                              obtain ⟨q', hq'⟩ :=
                                ihl hne' hgl hrl
                              exact ⟨q' ++
                                [(false, treeHash r)], by
                                rw [← hr]
                                simp [genPath, hq']⟩
                      | true =>
                          cases hgr : genPath r rest' with
                          | none => simp [genPath, hgr] at hg
                          | some np =>
                              obtain ⟨m, q⟩ := np
                              simp [genPath, hgr] at hg
                              obtain ⟨rfl, -⟩ := hg
                              exact ⟨q ++
                                [(true, treeHash l')], by
                                rw [← hr]
                                simp [genPath, hgr]⟩
              | true =>
                  cases hrr : replaceAt r rest new with
                  | none => simp [replaceAt, hrr] at hr
                  | some r' =>
                      simp [replaceAt, hrr] at hr
                      cases d' with
                      | true =>
                          cases hgr : genPath r rest' with
                          | none => simp [genPath, hgr] at hg
                          | some np =>
                              obtain ⟨m, q⟩ := np
                              simp [genPath, hgr] at hg
                              obtain ⟨rfl, -⟩ := hg
                              have hne' : rest' ≠ rest :=
                                fun hh => hne (by simp [hh])
                              obtain ⟨q', hq'⟩ :=
                                ihr hne' hgr hrr
                              exact ⟨q' ++
                                [(true, treeHash l)], by
                                rw [← hr]
                                simp [genPath, hq']⟩
                      | false =>
                          cases hgl : genPath l rest' with
                          | none => simp [genPath, hgl] at hg
                          | some np =>
                              obtain ⟨m, q⟩ := np
                              simp [genPath, hgl] at hg
                              obtain ⟨rfl, -⟩ := hg
                              exact ⟨q ++
                                [(false, treeHash r')], by
                                rw [← hr]
                                simp [genPath, hgl]⟩

/-- Setting a key changes that key to exactly the new
    value (insert, update, and delete alike). -/
theorem getAt_setAt_self {t t' : MTree} {ds : List Bool}
    {old : Nat} {p : MPath} {v : Option Nat}
    (hg : genPath t ds = some (old, p))
    (hs : setAt t ds v = some t') :
    getAt t' ds = some v := by
  have h' := genPath_replaceAt hg hs
  rw [getAt_of_genPath h', dec_enc]

/-- Setting one key leaves every other key's reading
    exactly as it was. -/
theorem getAt_setAt_other {t t' : MTree}
    {ds ds' : List Bool} {n : Nat} {p' : MPath}
    {v : Option Nat} (hne : ds' ≠ ds)
    (hg : genPath t ds' = some (n, p'))
    (hs : setAt t ds v = some t') :
    getAt t' ds' = getAt t ds' := by
  obtain ⟨p'', hp''⟩ := genPath_replaceAt_ne hne hg hs
  rw [getAt_of_genPath hp'', getAt_of_genPath hg]

/-- Setting a key preserves the tree's depth. -/
theorem setAt_depth {t t' : MTree} {ds : List Bool}
    {v : Option Nat} (hs : setAt t ds v = some t') :
    treeDepth t' = treeDepth t :=
  replaceAt_depth hs

/-- Overwriting a leaf is just replacing it: setting the
    same key twice equals setting it once to the final
    value, so insert-then-delete and delete-then-insert
    need no special cases. -/
theorem replaceAt_overwrite {t t₁ t₂ : MTree}
    {ds : List Bool} {a b : Nat}
    (h₁ : replaceAt t ds a = some t₁)
    (h₂ : replaceAt t₁ ds b = some t₂) :
    replaceAt t ds b = some t₂ := by
  induction t generalizing ds t₁ t₂ with
  | leaf m =>
      cases ds with
      | nil =>
          simp [replaceAt] at h₁
          rw [← h₁] at h₂
          simpa [replaceAt] using h₂
      | cons d rest => simp [replaceAt] at h₁
  | node l r ihl ihr =>
      cases ds with
      | nil => simp [replaceAt] at h₁
      | cons d rest =>
          cases d with
          | false =>
              cases hrl : replaceAt l rest a with
              | none => simp [replaceAt, hrl] at h₁
              | some l' =>
                  simp [replaceAt, hrl] at h₁
                  rw [← h₁] at h₂
                  cases hrl2 : replaceAt l' rest b with
                  | none => simp [replaceAt, hrl2] at h₂
                  | some l'' =>
                      simp [replaceAt, hrl2] at h₂
                      rw [← h₂]
                      simp [replaceAt, ihl hrl hrl2]
          | true =>
              cases hrr : replaceAt r rest a with
              | none => simp [replaceAt, hrr] at h₁
              | some r' =>
                  simp [replaceAt, hrr] at h₁
                  rw [← h₁] at h₂
                  cases hrr2 : replaceAt r' rest b with
                  | none => simp [replaceAt, hrr2] at h₂
                  | some r'' =>
                      simp [replaceAt, hrr2] at h₂
                      rw [← h₂]
                      simp [replaceAt, ihr hrr hrr2]

/-- The empty sparse tree of depth `d`: every leaf absent. -/
def emptyTree : Nat -> MTree
  | 0 => .leaf 0
  | d + 1 => .node (emptyTree d) (emptyTree d)

theorem treeDepth_emptyTree (d : Nat) :
    treeDepth (emptyTree d) = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [emptyTree, treeDepth, ih]

/-- Every key of the right depth in the empty tree has a
    genuine absence path. -/
theorem genPath_emptyTree {d : Nat} {ds : List Bool}
    (h : ds.length = d) :
    ∃ p, genPath (emptyTree d) ds = some (0, p) := by
  induction d generalizing ds with
  | zero =>
      have : ds = [] := by
        cases ds with
        | nil => rfl
        | cons b rest => simp at h
      rw [this]
      exact ⟨[], rfl⟩
  | succ d ih =>
      cases ds with
      | nil => simp at h
      | cons b rest =>
          have hlen : rest.length = d := by
            simp at h
            omega
          obtain ⟨p, hp⟩ := ih hlen
          cases b with
          | false =>
              exact ⟨p ++ [(false, treeHash (emptyTree d))],
                by simp [emptyTree, genPath, hp]⟩
          | true =>
              exact ⟨p ++ [(true, treeHash (emptyTree d))],
                by simp [emptyTree, genPath, hp]⟩

/-- Every key of the right depth reads absent in the empty
    tree. -/
theorem getAt_emptyTree {d : Nat} {ds : List Bool}
    (h : ds.length = d) :
    getAt (emptyTree d) ds = some none := by
  obtain ⟨p, hp⟩ := genPath_emptyTree h
  exact getAt_absent_iff.mpr ⟨p, hp⟩

/-- Sparse gate event: set a key from `old` to `new`
    (`none` = absent on either side), carrying the Merkle
    path claimed to prove `old`. -/
inductive SparseEvent where
  | set (old new : Option Nat) (path : MPath)
deriving DecidableEq, Repr

/-- A sparse event is a Phase 68 update of the encodings. -/
def SparseEvent.toMerkle : SparseEvent -> MerkleEvent
  | .set old new path => .update (enc old) (enc new) path

/-- The sparse gate, one event: exactly the Phase 68 gate
    on encoded values, so insert and delete inherit its
    proof-checking unchanged. -/
def stepSparse (st : MerkleState) (ev : SparseEvent) :
    MerkleState :=
  stepMerkle st ev.toMerkle

/-- Run a stream of sparse events. -/
def runSparse (st : MerkleState) (evs : List SparseEvent) :
    MerkleState :=
  evs.foldl stepSparse st

theorem stepSparse_bad_proof_inert {st : MerkleState}
    {old new : Option Nat} {path : MPath}
    (h : verifyProof (enc old) path st.root = false) :
    stepSparse st (.set old new path) = st :=
  stepMerkle_bad_proof_inert h

theorem stepSparse_good_proof {st : MerkleState}
    {old new : Option Nat} {path : MPath}
    (h : verifyProof (enc old) path st.root = true) :
    stepSparse st (.set old new path)
      = ⟨foldPath (.leaf (enc new)) path, st.updates + 1⟩ :=
  stepMerkle_good_proof h

/-- After a landed set, the new value (or absence, when
    deleting) verifies against the new root. -/
theorem stepSparse_new_verifies {st : MerkleState}
    {old new : Option Nat} {path : MPath}
    (h : verifyProof (enc old) path st.root = true) :
    verifyProof (enc new) path
      (stepSparse st (.set old new path)).root = true :=
  stepMerkle_new_verifies h

/-- A landed insert evicts the absence proof: leaf `0` no
    longer verifies along that path. -/
theorem stepSparse_insert_evicts_absence {st : MerkleState}
    {v : Nat} {path : MPath}
    (h : verifyProof 0 path st.root = true) :
    verifyProof 0 path
      (stepSparse st (.set none (some v) path)).root
        = false := by
  have h' : verifyProof (enc none) path st.root = true := h
  have := stepMerkle_old_evicted (st := st)
    (old := enc none) (new := enc (some v)) (path := path)
    h' (by simp [enc])
  exact this

/-- A landed delete evicts the value proof and installs a
    verifiable absence. -/
theorem stepSparse_delete_evicts_value {st : MerkleState}
    {v : Nat} {path : MPath}
    (h : verifyProof (v + 1) path st.root = true) :
    verifyProof (v + 1) path
        (stepSparse st (.set (some v) none path)).root
          = false
      ∧ verifyProof 0 path
          (stepSparse st (.set (some v) none path)).root
            = true := by
  have h' : verifyProof (enc (some v)) path st.root
      = true := h
  constructor
  · exact stepMerkle_old_evicted h' (by simp [enc])
  · exact stepSparse_new_verifies (new := none) h'

/-- Sparse streams are exactly Phase 68 streams of the
    encoded events: no new gate semantics to trust. -/
theorem runSparse_eq_runMerkle (st : MerkleState)
    (evs : List SparseEvent) :
    runSparse st evs
      = runMerkle st (evs.map SparseEvent.toMerkle) := by
  induction evs generalizing st with
  | nil => rfl
  | cons ev rest ih =>
      exact ih (st := stepSparse st ev)

/-- Streams compose. -/
theorem runSparse_append (st : MerkleState)
    (evs₁ evs₂ : List SparseEvent) :
    runSparse st (evs₁ ++ evs₂)
      = runSparse (runSparse st evs₁) evs₂ := by
  simp [runSparse, List.foldl_append]

/-- A stream of `k` sparse events accepts at most `k`
    sets. -/
theorem runSparse_updates_le (st : MerkleState)
    (evs : List SparseEvent) :
    (runSparse st evs).updates ≤ st.updates + evs.length := by
  rw [runSparse_eq_runMerkle]
  have := runMerkle_updates_le st
    (evs.map SparseEvent.toMerkle)
  simpa using this

/-- Concrete instance: the depth-2 empty tree. Key
    `[true, false]` is absent and its absence path verifies
    leaf `0` but no value; a proof-gated insert of `7`
    lands (absence evicted, `7` verifies), the neighbouring
    key stays absent, and a proof-gated delete returns the
    root to the empty tree's root. A forged insert claiming
    the key already holds `9` is inert. -/
def sparseDemoPath : MPath :=
  [(false, .leaf 0), (true, .node (.leaf 0) (.leaf 0))]

example : getAt (emptyTree 2) [true, false] = some none := by
  decide

example : genPath (emptyTree 2) [true, false]
    = some (0, sparseDemoPath) := by decide

example : verifyProof 0 sparseDemoPath
    (treeHash (emptyTree 2)) = true := by decide

example : verifyProof 8 sparseDemoPath
    (treeHash (emptyTree 2)) = false := by decide

example :
    let st : MerkleState := ⟨treeHash (emptyTree 2), 0⟩
    let st' := stepSparse st (.set none (some 7)
      sparseDemoPath)
    verifyProof 8 sparseDemoPath st'.root = true
      ∧ verifyProof 0 sparseDemoPath st'.root = false
      ∧ st'.updates = 1 := by decide

example :
    (setAt (emptyTree 2) [true, false] (some 7)).map
        (fun t => getAt t [true, true])
      = some (some none) := by decide

example :
    let st : MerkleState := ⟨treeHash (emptyTree 2), 0⟩
    let st' := stepSparse st (.set none (some 7)
      sparseDemoPath)
    let st'' := stepSparse st' (.set (some 7) none
      sparseDemoPath)
    st''.root = treeHash (emptyTree 2)
      ∧ st''.updates = 2 := by decide

example :
    stepSparse ⟨treeHash (emptyTree 2), 0⟩
        (.set (some 9) (some 7) sparseDemoPath)
      = ⟨treeHash (emptyTree 2), 0⟩ := by decide
