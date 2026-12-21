import AccountabilityGate

/-! Phase 78: Gossip gate — culprit records merge without
loss or fabrication.

Phase 77 left one deployment gap explicitly in its TCB:
both conflicting certificates have to reach *one* gate
before anybody is named. In a real deployment different
witnesses see different evidence first, so their
accountability states have to be merged by gossip. Phase
78 is that merge rule and its convergence guarantees.

Two accountability states merge by taking the union of
their culprit lists (`unionCulprits`: the left list, then
the right list's entries not already present) and the
maximum of their alarm counters; roster and threshold come
from the left state, so merging is meant for states of the
same deployment (same roster and threshold).

What is proved:

* No culprit is lost and none is fabricated: membership in
  the merged culprit list is exactly membership in one of
  the two source lists (`mem_merge_culprits`), so every
  culprit either side had named stays named
  (`merge_culprits_left`, `merge_culprits_right`) and the
  merge names nobody new (`merge_culprits_sound`).
* Merging a state with itself is the identity, exactly,
  not just up to ordering (`merge_self`): re-receiving
  your own gossip changes nothing.
* Merge is commutative and associative at the level that
  matters — the culprit *set* (`merge_comm_culprits`,
  `merge_assoc_culprits`) — and two states of the same
  deployment converge: merging in either order gives the
  same roster, threshold, alarm count, and culprit set
  (`gossip_converges`). List order may differ; who is
  named may not.
* Gossip stabilises: once `x` has merged `y`, merging `y`
  (or `x`) again adds nobody (`merge_absorbs_right`,
  `merge_absorbs_left`), so repeated gossip rounds reach
  a fixed culprit set instead of growing it.
* Merged culprits survive all later evidence processing
  (`merge_then_run_mono`), alarms never decrease and
  never exceed the larger source counter
  (`merge_alarms_bounds`), and duplicate-free culprit
  lists stay duplicate-free under merge
  (`merge_culprits_nodup`).

Honest scope: this is the merge rule for states that have
already been produced by the Phase 77 gate. That gossip
messages are actually delivered, that a peer's state was
honestly produced by verified evidence rather than
invented, and that peers really share a roster/threshold
are transport/deployment (TCB) items, as are signature
binding and collision resistance of a real digest. What
is proved is that *if* two states are merged by this rule,
the result names exactly the union of who they named.
-/

/-- Union of two culprit lists: everything in `a`, then
    the entries of `b` not already in `a`. -/
def unionCulprits (a b : List Nat) : List Nat :=
  a ++ b.filter (fun w => w ∉ a)

/-- Membership in the union is membership in either side:
    nobody is lost, nobody is invented. -/
theorem mem_unionCulprits {a b : List Nat} {w : Nat} :
    w ∈ unionCulprits a b ↔ w ∈ a ∨ w ∈ b := by
  simp only [unionCulprits, List.mem_append, List.mem_filter]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hw : w ∈ a
      · exact Or.inl hw
      · exact Or.inr ⟨h, by simp [hw]⟩

/-- Merging a culprit list with itself changes nothing,
    exactly: every entry of the right copy is already in
    the left one, so the filtered tail is empty. -/
theorem unionCulprits_self (a : List Nat) :
    unionCulprits a a = a := by
  have h : a.filter (fun w => w ∉ a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro w hw
    simp [hw]
  simp [unionCulprits]

/-- Duplicate-free culprit lists merge to a duplicate-free
    list: the appended tail is disjoint from the head. -/
theorem unionCulprits_nodup {a b : List Nat}
    (ha : a.Nodup) (hb : b.Nodup) :
    (unionCulprits a b).Nodup := by
  apply nodup_append_of_disjoint ha
  · exact List.filter_sublist.nodup hb
  · intro w hw hmem
    rw [List.mem_filter] at hmem
    exact (of_decide_eq_true hmem.2) hw

/-- The gossip merge of two accountability states: culprit
    union, alarm maximum, roster and threshold from the
    left state. -/
def mergeAccountability (x y : AccountabilityState) :
    AccountabilityState :=
  ⟨x.roster, x.threshold,
    unionCulprits x.culprits y.culprits,
    max x.alarms y.alarms⟩

/-- The merged culprit set is exactly the union of the two
    source culprit sets. -/
theorem mem_merge_culprits {x y : AccountabilityState}
    {w : Nat} :
    w ∈ (mergeAccountability x y).culprits
      ↔ w ∈ x.culprits ∨ w ∈ y.culprits :=
  mem_unionCulprits

/-- No culprit named by the left state is lost in a merge. -/
theorem merge_culprits_left {x y : AccountabilityState}
    {w : Nat} (hw : w ∈ x.culprits) :
    w ∈ (mergeAccountability x y).culprits :=
  mem_merge_culprits.mpr (Or.inl hw)

/-- No culprit named by the right state is lost in a merge. -/
theorem merge_culprits_right {x y : AccountabilityState}
    {w : Nat} (hw : w ∈ y.culprits) :
    w ∈ (mergeAccountability x y).culprits :=
  mem_merge_culprits.mpr (Or.inr hw)

/-- The merge fabricates nobody: every merged culprit was
    already named by one of the two source states. -/
theorem merge_culprits_sound {x y : AccountabilityState}
    {w : Nat}
    (hw : w ∈ (mergeAccountability x y).culprits) :
    w ∈ x.culprits ∨ w ∈ y.culprits :=
  mem_merge_culprits.mp hw

/-- Merging a state with itself is the identity: receiving
    your own gossip back changes nothing at all. -/
theorem merge_self (x : AccountabilityState) :
    mergeAccountability x x = x := by
  cases x with
  | mk roster threshold culprits alarms =>
      simp [mergeAccountability, unionCulprits_self]

/-- Merge keeps the left roster and threshold. -/
theorem merge_roster_threshold
    {x y : AccountabilityState} :
    (mergeAccountability x y).roster = x.roster
      ∧ (mergeAccountability x y).threshold
        = x.threshold :=
  ⟨rfl, rfl⟩

/-- Alarms never decrease under merge and never exceed the
    larger source counter: gossip cannot manufacture
    alarms beyond what some peer already raised. -/
theorem merge_alarms_bounds {x y : AccountabilityState} :
    x.alarms ≤ (mergeAccountability x y).alarms
      ∧ y.alarms ≤ (mergeAccountability x y).alarms
      ∧ (mergeAccountability x y).alarms
        = max x.alarms y.alarms :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, rfl⟩

/-- Merge is commutative on culprit sets: gossip order
    does not change who is named. -/
theorem merge_comm_culprits {x y : AccountabilityState}
    {w : Nat} :
    w ∈ (mergeAccountability x y).culprits
      ↔ w ∈ (mergeAccountability y x).culprits := by
  rw [mem_merge_culprits, mem_merge_culprits]
  exact or_comm

/-- Merge is associative on culprit sets: grouping of
    gossip rounds does not change who is named. -/
theorem merge_assoc_culprits
    {x y z : AccountabilityState} {w : Nat} :
    w ∈ (mergeAccountability
          (mergeAccountability x y) z).culprits
      ↔ w ∈ (mergeAccountability x
          (mergeAccountability y z)).culprits := by
  rw [mem_merge_culprits, mem_merge_culprits,
    mem_merge_culprits, mem_merge_culprits]
  exact or_assoc

/-- Convergence: two states of the same deployment (same
    roster and threshold) merged in either order agree on
    roster, threshold, alarm count, and culprit set. -/
theorem gossip_converges {x y : AccountabilityState}
    (hroster : x.roster = y.roster)
    (hthreshold : x.threshold = y.threshold) :
    (mergeAccountability x y).roster
        = (mergeAccountability y x).roster
      ∧ (mergeAccountability x y).threshold
        = (mergeAccountability y x).threshold
      ∧ (mergeAccountability x y).alarms
        = (mergeAccountability y x).alarms
      ∧ ∀ w, w ∈ (mergeAccountability x y).culprits
          ↔ w ∈ (mergeAccountability y x).culprits :=
  ⟨hroster, hthreshold, Nat.max_comm _ _,
    fun _ => merge_comm_culprits⟩

/-- Gossip stabilises on the right: after merging `y` once,
    merging `y` again names nobody new. -/
theorem merge_absorbs_right {x y : AccountabilityState}
    {w : Nat} :
    w ∈ (mergeAccountability
          (mergeAccountability x y) y).culprits
      ↔ w ∈ (mergeAccountability x y).culprits := by
  rw [mem_merge_culprits, mem_merge_culprits]
  constructor
  · rintro (h | h)
    · exact h
    · exact Or.inr h
  · intro h
    exact Or.inl h

/-- Gossip stabilises on the left: after merging, merging
    the original left state again names nobody new. -/
theorem merge_absorbs_left {x y : AccountabilityState}
    {w : Nat} :
    w ∈ (mergeAccountability
          (mergeAccountability x y) x).culprits
      ↔ w ∈ (mergeAccountability x y).culprits := by
  rw [mem_merge_culprits, mem_merge_culprits]
  constructor
  · rintro (h | h)
    · exact h
    · exact Or.inl h
  · intro h
    exact Or.inl h

/-- Duplicate-free culprit lists stay duplicate-free after
    a gossip merge. -/
theorem merge_culprits_nodup {x y : AccountabilityState}
    (hx : x.culprits.Nodup) (hy : y.culprits.Nodup) :
    (mergeAccountability x y).culprits.Nodup :=
  unionCulprits_nodup hx hy

/-- Culprits from either source survive the merge and all
    later evidence processing: gossip-then-run never
    un-names anybody either peer had named. -/
theorem merge_then_run_mono {x y : AccountabilityState}
    {evs : List AccountabilityEvent} {w : Nat}
    (hw : w ∈ x.culprits ∨ w ∈ y.culprits) :
    w ∈ (runAccountability
          (mergeAccountability x y) evs).culprits :=
  runAccountability_culprits_mono
    (mem_merge_culprits.mpr hw)

/-- Concrete instance: roster `[1, 2, 3, 4]`, threshold 3.
    One peer's evidence named culprits `[1, 2]` (the Phase
    77 fork), another peer named `[2, 4]`; the merge names
    exactly `[1, 2, 4]` — 2 is not duplicated — takes the
    larger alarm count, and merging the result with either
    peer again changes nothing. -/
example :
    mergeAccountability ⟨[1, 2, 3, 4], 3, [1, 2], 1⟩
        ⟨[1, 2, 3, 4], 3, [2, 4], 2⟩
      = ⟨[1, 2, 3, 4], 3, [1, 2, 4], 2⟩
    ∧ mergeAccountability
        (mergeAccountability ⟨[1, 2, 3, 4], 3, [1, 2], 1⟩
          ⟨[1, 2, 3, 4], 3, [2, 4], 2⟩)
        ⟨[1, 2, 3, 4], 3, [2, 4], 2⟩
      = ⟨[1, 2, 3, 4], 3, [1, 2, 4], 2⟩ := by
  decide
