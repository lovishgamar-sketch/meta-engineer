import FencingGate

/-! Phase 57: dependency gate — dependent work lands only after
its prerequisites have actually been accepted.

The ProofGate claim is about *dependent* changes: change 2 builds
on change 1, change 3 on change 2, and so on. Earlier gates judge
each proposal against the invariant alone, so a dependent proposal
that arrives early — its prerequisite still in flight, rejected, or
never sent — can land on a state it was never written for, as long
as the result happens to satisfy the invariant. Phase 57 puts the
dependency check inside the gate:

* every proposal carries an `id` and a list of prerequisite ids
  (`deps`); the gate remembers the ids of proposals it has
  *accepted* (`done`) — acceptance, not arrival, is what unlocks
  dependents;
* a proposal whose prerequisites are not all in `done` is a total
  no-op (`stepDep_missing_dep`), however safe it would have been,
  and it is not recorded, so the identical proposal can be retried
  once its prerequisites land;
* a proposal whose id is already in `done` is a total no-op
  (`stepDep_duplicate`): an accepted change cannot land twice
  under the same identity. A self-dependency can therefore never
  land (`stepDep_self_dep`) — before acceptance its prerequisite
  (itself) is missing, after acceptance it is a duplicate;
* ready work is judged by exactly the Phase 29 invariant check:
  safe ready work lands verbatim and records its id
  (`stepDep_accepts`), unsafe ready work is refused whole and
  records nothing (`stepDep_rejects_unsafe`) — so a rejected
  prerequisite does not unlock its dependents, and the same id may
  be retried with a fixed proposal;
* an id enters `done` only in the step that accepts it, and only
  when every prerequisite was already done and the result was safe
  (`stepDep_added_only_if_ready`); `done` only grows
  (`runDep_done_mono`), never gains a duplicate
  (`runDep_done_nodup`), and grows by at most the stream length
  (`runDep_done_length_le`);
* a prerequisite that no proposal in the stream carries can never
  become done (`runDep_never_done_of_no_proposal`), so dependents
  on it stay inert for the whole stream;
* a stream whose prerequisites are all already satisfied and whose
  ids are fresh and pairwise distinct is exactly the Phase 29
  gated run on state (`runDep_eq_runGated_of_ready`) — dependency
  bookkeeping costs honest, in-order work nothing;
* any proposal stream preserves the invariant
  (`runDep_preserves`) and streams compose over concatenation
  (`runDep_append` — the checkpoint must carry `done`, or resume
  would forget which prerequisites have landed).

Honest scope: ids and dependency lists are caller-supplied numbers.
This proves the gate's bookkeeping over them — a dependent lands
only after its declared prerequisites were accepted — not that the
declared dependencies are the true semantic dependencies of the
change, that ids are issued to the right proposer, or that a
prerequisite will ever arrive: a dependent whose prerequisite never
lands is inert forever, and no liveness or scheduling fairness is
claimed. Cycles other than self-dependency are handled by the same
rule (no member of a cycle can be first, so none lands), but no
separate cycle-detection theorem is stated.
-/

/-- A proposal carrying its identity and the ids of the accepted
    changes it depends on. -/
structure DepProposal (P : Type) where
  id : Nat
  deps : List Nat
  proposal : P
deriving Repr, DecidableEq

/-- Dependency-gated state: the current state and the ids of the
    proposals accepted so far (most recent first). -/
structure DepState (α : Type) where
  current : α
  done : List Nat
deriving DecidableEq

/-- The dependency gate, one step. A duplicate id or a missing
    prerequisite is a total no-op and records nothing; ready work
    lands (and records its id) iff the resulting state satisfies
    the invariant. -/
def stepDep {α P : Type} (sys : GateSystem α P)
    (st : DepState α) (q : DepProposal P) : DepState α :=
  if q.id ∈ st.done then
    st
  else if ∀ d ∈ q.deps, d ∈ st.done then
    if sys.invariant (sys.step st.current q.proposal) then
      ⟨sys.step st.current q.proposal, q.id :: st.done⟩
    else
      st
  else
    st

/-- Classical bridge: prerequisites not all done means some
    prerequisite is missing. -/
theorem not_ready_exists_missing {deps done : List Nat}
    (h : ¬ (∀ d ∈ deps, d ∈ done)) :
    ∃ d ∈ deps, d ∉ done :=
  Classical.byContradiction fun hcon =>
    h fun d hd =>
      Classical.byContradiction fun hdnot => hcon ⟨d, hd, hdnot⟩

/-- An already-accepted id is a total no-op, whatever the proposal
    would do: the same change cannot land twice. -/
theorem stepDep_duplicate {α P : Type} (sys : GateSystem α P)
    (st : DepState α) (q : DepProposal P)
    (hdone : q.id ∈ st.done) :
    stepDep sys st q = st := by
  simp [stepDep, hdone]

/-- A proposal with a missing prerequisite is a total no-op,
    however safe it would have been, and records nothing — so it
    can be retried verbatim once the prerequisite lands. -/
theorem stepDep_missing_dep {α P : Type} (sys : GateSystem α P)
    (st : DepState α) (q : DepProposal P)
    (hmissing : ∃ d ∈ q.deps, d ∉ st.done) :
    stepDep sys st q = st := by
  have hnot : ¬ (∀ d ∈ q.deps, d ∈ st.done) := by
    rintro hall
    obtain ⟨d, hd, hnotdone⟩ := hmissing
    exact hnotdone (hall d hd)
  by_cases hdone : q.id ∈ st.done
  · exact stepDep_duplicate sys st q hdone
  · simp [stepDep, hdone, hnot]

/-- A self-dependent proposal can never land: before acceptance
    its prerequisite (itself) is missing, after acceptance it is a
    duplicate. -/
theorem stepDep_self_dep {α P : Type} (sys : GateSystem α P)
    (st : DepState α) (q : DepProposal P)
    (hself : q.id ∈ q.deps) :
    stepDep sys st q = st := by
  by_cases hdone : q.id ∈ st.done
  · exact stepDep_duplicate sys st q hdone
  · exact stepDep_missing_dep sys st q ⟨q.id, hself, hdone⟩

/-- Ready, safe work lands verbatim and records its id, unlocking
    its dependents. -/
theorem stepDep_accepts {α P : Type} (sys : GateSystem α P)
    (st : DepState α) (q : DepProposal P)
    (hfresh : q.id ∉ st.done)
    (hready : ∀ d ∈ q.deps, d ∈ st.done)
    (hsafe : sys.invariant (sys.step st.current q.proposal) = true) :
    stepDep sys st q
      = ⟨sys.step st.current q.proposal, q.id :: st.done⟩ := by
  unfold stepDep
  rw [ite_eq_right hfresh, ite_eq_left hready]
  simp [hsafe]

/-- Ready but unsafe work is refused whole and records nothing:
    a rejected prerequisite does not unlock its dependents, and
    the same id may be retried with a fixed proposal. -/
theorem stepDep_rejects_unsafe {α P : Type} (sys : GateSystem α P)
    (st : DepState α) (q : DepProposal P)
    (hfresh : q.id ∉ st.done)
    (hready : ∀ d ∈ q.deps, d ∈ st.done)
    (hunsafe : sys.invariant (sys.step st.current q.proposal) = false) :
    stepDep sys st q = st := by
  unfold stepDep
  rw [ite_eq_right hfresh, ite_eq_left hready]
  simp [hunsafe]

/-- The only way an id enters `done`: it was fresh, every
    prerequisite was already done, and the accepted result was
    safe. Nothing is recorded on arrival, on rejection, or on a
    missing prerequisite. -/
theorem stepDep_added_only_if_ready {α P : Type}
    (sys : GateSystem α P) (st : DepState α) (q : DepProposal P)
    (hfresh : q.id ∉ st.done)
    (hadded : q.id ∈ (stepDep sys st q).done) :
    (∀ d ∈ q.deps, d ∈ st.done)
      ∧ sys.invariant (sys.step st.current q.proposal) = true := by
  by_cases hready : ∀ d ∈ q.deps, d ∈ st.done
  · refine ⟨hready, ?_⟩
    by_cases hsafe :
        sys.invariant (sys.step st.current q.proposal) = true
    · exact hsafe
    · rw [stepDep_rejects_unsafe sys st q hfresh hready
        (by simpa [Bool.not_eq_true] using hsafe)] at hadded
      exact absurd hadded hfresh
  · exfalso
    have hmissing : ∃ d ∈ q.deps, d ∉ st.done :=
      not_ready_exists_missing hready
    rw [stepDep_missing_dep sys st q hmissing] at hadded
    exact hfresh hadded

/-- One dependency step never breaks the invariant. -/
theorem stepDep_preserves {α P : Type} (sys : GateSystem α P)
    (st : DepState α) (q : DepProposal P)
    (h : sys.invariant st.current = true) :
    sys.invariant (stepDep sys st q).current = true := by
  by_cases hdone : q.id ∈ st.done
  · rw [stepDep_duplicate sys st q hdone]; exact h
  · by_cases hready : ∀ d ∈ q.deps, d ∈ st.done
    · by_cases hsafe :
          sys.invariant (sys.step st.current q.proposal) = true
      · rw [stepDep_accepts sys st q hdone hready hsafe]
        exact hsafe
      · rw [stepDep_rejects_unsafe sys st q hdone hready
          (by simpa [Bool.not_eq_true] using hsafe)]
        exact h
    · have hmissing : ∃ d ∈ q.deps, d ∉ st.done :=
   not_ready_exists_missing hready
      rw [stepDep_missing_dep sys st q hmissing]; exact h

/-- One step only ever adds the proposal's own id to `done`. -/
theorem stepDep_done_cases {α P : Type} (sys : GateSystem α P)
    (st : DepState α) (q : DepProposal P) (n : Nat)
    (hn : n ∈ (stepDep sys st q).done) :
    n = q.id ∨ n ∈ st.done := by
  by_cases hdone : q.id ∈ st.done
  · rw [stepDep_duplicate sys st q hdone] at hn
    exact Or.inr hn
  · by_cases hready : ∀ d ∈ q.deps, d ∈ st.done
    · by_cases hsafe :
          sys.invariant (sys.step st.current q.proposal) = true
      · rw [stepDep_accepts sys st q hdone hready hsafe] at hn
        exact List.mem_cons.mp hn
      · rw [stepDep_rejects_unsafe sys st q hdone hready
          (by simpa [Bool.not_eq_true] using hsafe)] at hn
        exact Or.inr hn
    · have hmissing : ∃ d ∈ q.deps, d ∉ st.done :=
   not_ready_exists_missing hready
      rw [stepDep_missing_dep sys st q hmissing] at hn
      exact Or.inr hn

/-- `done` never shrinks in one step: an accepted prerequisite
    stays accepted. -/
theorem stepDep_done_mono {α P : Type} (sys : GateSystem α P)
    (st : DepState α) (q : DepProposal P) (n : Nat)
    (hn : n ∈ st.done) :
    n ∈ (stepDep sys st q).done := by
  by_cases hdone : q.id ∈ st.done
  · rw [stepDep_duplicate sys st q hdone]; exact hn
  · by_cases hready : ∀ d ∈ q.deps, d ∈ st.done
    · by_cases hsafe :
          sys.invariant (sys.step st.current q.proposal) = true
      · rw [stepDep_accepts sys st q hdone hready hsafe]
        exact List.mem_cons_of_mem _ hn
      · rw [stepDep_rejects_unsafe sys st q hdone hready
          (by simpa [Bool.not_eq_true] using hsafe)]
        exact hn
    · have hmissing : ∃ d ∈ q.deps, d ∉ st.done :=
   not_ready_exists_missing hready
      rw [stepDep_missing_dep sys st q hmissing]; exact hn

/-- Run a whole dependency proposal list through the gate. -/
def runDep {α P : Type} (sys : GateSystem α P) :
    DepState α -> List (DepProposal P) -> DepState α
  | st, [] => st
  | st, q :: rest => runDep sys (stepDep sys st q) rest

/-- Headline: ANY proposal stream, however adversarial or
    out-of-order, preserves the invariant. -/
theorem runDep_preserves {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (DepProposal P)) (st : DepState α),
    sys.invariant st.current = true ->
    sys.invariant (runDep sys st qs).current = true := by
  intro qs
  induction qs with
  | nil => intro st h; exact h
  | cons q rest ih =>
      intro st h
      exact ih _ (stepDep_preserves sys st q h)

/-- `done` only grows over a stream: once a prerequisite has
    landed, no later proposal can un-land it. -/
theorem runDep_done_mono {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (DepProposal P)) (st : DepState α) (n : Nat),
    n ∈ st.done -> n ∈ (runDep sys st qs).done := by
  intro qs
  induction qs with
  | nil => intro st n hn; exact hn
  | cons q rest ih =>
      intro st n hn
      exact ih _ n (stepDep_done_mono sys st q n hn)

/-- `done` never gains a duplicate: starting duplicate-free, it
    stays duplicate-free however the stream repeats ids. -/
theorem runDep_done_nodup {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (DepProposal P)) (st : DepState α),
    st.done.Nodup -> (runDep sys st qs).done.Nodup := by
  intro qs
  induction qs with
  | nil => intro st h; exact h
  | cons q rest ih =>
      intro st h
      apply ih
      by_cases hdone : q.id ∈ st.done
      · rw [stepDep_duplicate sys st q hdone]; exact h
      · by_cases hready : ∀ d ∈ q.deps, d ∈ st.done
        · by_cases hsafe :
              sys.invariant (sys.step st.current q.proposal) = true
          · rw [stepDep_accepts sys st q hdone hready hsafe]
            exact List.nodup_cons.mpr ⟨hdone, h⟩
          · rw [stepDep_rejects_unsafe sys st q hdone hready
              (by simpa [Bool.not_eq_true] using hsafe)]
            exact h
        · have hmissing : ∃ d ∈ q.deps, d ∉ st.done :=
   not_ready_exists_missing hready
          rw [stepDep_missing_dep sys st q hmissing]; exact h

/-- `done` grows by at most one per proposal. -/
theorem runDep_done_length_le {α P : Type} (sys : GateSystem α P) :
    ∀ (qs : List (DepProposal P)) (st : DepState α),
    (runDep sys st qs).done.length ≤ st.done.length + qs.length := by
  intro qs
  induction qs with
  | nil => intro st; exact Nat.le_add_right _ _
  | cons q rest ih =>
      intro st
      show (runDep sys (stepDep sys st q) rest).done.length
        ≤ st.done.length + (q :: rest).length
      have hstep : (stepDep sys st q).done.length
          ≤ st.done.length + 1 := by
        by_cases hdone : q.id ∈ st.done
        · rw [stepDep_duplicate sys st q hdone]; simp
        · by_cases hready : ∀ d ∈ q.deps, d ∈ st.done
          · by_cases hsafe :
                sys.invariant (sys.step st.current q.proposal) = true
            · rw [stepDep_accepts sys st q hdone hready hsafe]
              simp
            · rw [stepDep_rejects_unsafe sys st q hdone hready
                (by simpa [Bool.not_eq_true] using hsafe)]
              simp
          · have hmissing : ∃ d ∈ q.deps, d ∉ st.done :=
   not_ready_exists_missing hready
            rw [stepDep_missing_dep sys st q hmissing]; simp
      have hrest := ih (stepDep sys st q)
      simp only [List.length_cons] at hrest ⊢
      omega

/-- A prerequisite that no proposal in the stream carries can
    never become done: ids enter `done` only by being accepted,
    and acceptance requires a proposal carrying that id. Hence
    every dependent on such a prerequisite stays inert for the
    whole stream. -/
theorem runDep_never_done_of_no_proposal {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (DepProposal P)) (st : DepState α) (d : Nat),
    d ∉ st.done -> (∀ q ∈ qs, q.id ≠ d) ->
    d ∉ (runDep sys st qs).done := by
  intro qs
  induction qs with
  | nil => intro st d hd _; exact hd
  | cons q rest ih =>
      intro st d hd hnone
      apply ih _ d _ (fun q' hq' => hnone q' (by simp [hq']))
      intro hmem
      rcases stepDep_done_cases sys st q d hmem with heq | hmem'
      · exact hnone q (by simp) heq.symm
      · exact hd hmem'

/-- When every prerequisite is already satisfied, ids are fresh
    and pairwise distinct, the dependency gate is exactly the
    Phase 29 gate on state: honest in-order work costs nothing.
    (Unsafe proposals are refused by both and record no id, which
    the distinctness hypothesis makes harmless.) -/
theorem runDep_eq_runGated_of_ready {α P : Type}
    (sys : GateSystem α P) :
    ∀ (qs : List (DepProposal P)) (st : DepState α),
    (qs.map DepProposal.id).Nodup ->
    (∀ q ∈ qs, q.id ∉ st.done) ->
    (∀ q ∈ qs, ∀ d ∈ q.deps, d ∈ st.done) ->
    (runDep sys st qs).current
      = runGated sys st.current (qs.map DepProposal.proposal) := by
  intro qs
  induction qs with
  | nil => intro st _ _ _; rfl
  | cons q rest ih =>
      intro st hnodup hfresh hready
      have hq_fresh : q.id ∉ st.done := hfresh q (by simp)
      have hq_ready : ∀ d ∈ q.deps, d ∈ st.done :=
        hready q (by simp)
      rw [List.map_cons, List.nodup_cons] at hnodup
      have hrest_nodup : (rest.map DepProposal.id).Nodup := hnodup.2
      by_cases hsafe :
          sys.invariant (sys.step st.current q.proposal) = true
      · have hstep : stepDep sys st q
            = ⟨sys.step st.current q.proposal, q.id :: st.done⟩ :=
          stepDep_accepts sys st q hq_fresh hq_ready hsafe
        show (runDep sys (stepDep sys st q) rest).current
          = runGated sys (stepGated sys st.current q.proposal)
              (rest.map DepProposal.proposal)
        rw [hstep, stepGated_accepts_safe sys st.current q.proposal hsafe]
        apply ih _ hrest_nodup
        · intro q' hq' hmem
          rw [List.mem_cons] at hmem
          rcases hmem with heq | hmem
          · exact hnodup.1 (List.mem_map.mpr ⟨q', hq', heq⟩)
          · exact hfresh q' (by simp [hq']) hmem
        · intro q' hq' d hd
          exact List.mem_cons_of_mem _
            (hready q' (by simp [hq']) d hd)
      · have hunsafe :
            sys.invariant (sys.step st.current q.proposal) = false :=
          by simpa [Bool.not_eq_true] using hsafe
        have hstep : stepDep sys st q = st :=
          stepDep_rejects_unsafe sys st q hq_fresh hq_ready hunsafe
        show (runDep sys (stepDep sys st q) rest).current
          = runGated sys (stepGated sys st.current q.proposal)
              (rest.map DepProposal.proposal)
        rw [hstep, stepGated_rejects_unsafe sys st.current q.proposal hunsafe]
        apply ih _ hrest_nodup
        · intro q' hq'
          exact hfresh q' (by simp [hq'])
        · intro q' hq'
          exact hready q' (by simp [hq'])

/-- Streams compose over concatenation (checkpoint shape). The
    checkpoint carries `done`, so resuming neither forgets a
    landed prerequisite nor invents one. -/
theorem runDep_append {α P : Type} (sys : GateSystem α P) :
    ∀ (qs₁ qs₂ : List (DepProposal P)) (st : DepState α),
    runDep sys st (qs₁ ++ qs₂)
      = runDep sys (runDep sys st qs₁) qs₂ := by
  intro qs₁
  induction qs₁ with
  | nil => intro qs₂ st; rfl
  | cons q rest ih =>
      intro qs₂ st
      show runDep sys (stepDep sys st q) (rest ++ qs₂)
        = runDep sys (runDep sys (stepDep sys st q) rest) qs₂
      exact ih qs₂ (stepDep sys st q)

/-! Concrete instance on the Phase 29 inventory domain, stock 10:
    a sale of 12 depends on a restock (id 1) and arrives first —
    inert; the restock lands; the same sale retried verbatim now
    lands; a duplicate id, a self-dependent proposal, an unsafe
    proposal (id 4, records nothing), a dependent on that rejected
    id, and finally id 4 retried with a fixed sale. Ends at
    stock 0 with done = [4, 2, 1], checked by `decide`. -/

example :
    runDep inventorySystem ⟨⟨10, 0⟩, []⟩
      [⟨2, [1], InvOp.sell 12⟩,        -- dep 1 missing: inert
       ⟨1, [], InvOp.restock 5⟩,       -- lands, stock 15
       ⟨2, [1], InvOp.sell 12⟩,        -- retry: lands, stock 3
       ⟨2, [], InvOp.sell 1⟩,          -- duplicate id: inert
       ⟨3, [3], InvOp.sell 1⟩,         -- self-dependent: inert
       ⟨4, [], InvOp.sell 999⟩,        -- unsafe: refused, no record
       ⟨5, [4], InvOp.sell 1⟩,         -- dep 4 never landed: inert
       ⟨4, [], InvOp.sell 3⟩]          -- fixed retry: lands, stock 0
      = ⟨⟨0, 0⟩, [4, 2, 1]⟩ := by decide

/-- A dependency chain submitted in reverse order lands nothing
    until the head of the chain arrives; resubmitting the chain
    in order then lands every link. -/
example :
    runDep inventorySystem ⟨⟨10, 0⟩, []⟩
      [⟨3, [2], InvOp.sell 3⟩,
       ⟨2, [1], InvOp.sell 3⟩,
       ⟨1, [], InvOp.sell 4⟩,
       ⟨2, [1], InvOp.sell 3⟩,
       ⟨3, [2], InvOp.sell 3⟩]
      = ⟨⟨0, 0⟩, [3, 2, 1]⟩ := by decide
