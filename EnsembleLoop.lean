import ProofGateBench

/-! Phase 31: Ensemble loop — many proposers, one gate, no voting.

Phase 29 proved `gated_ensemble` for one interleaving shape. This
phase makes the ensemble a first-class loop with the properties a
multi-model team actually needs:

1. **Fair scheduling by construction**: each round, every proposer
   gets exactly one slot (`roundTagged_tags`: the tags in a round are
   exactly `0, 1, …, k-1`), so no proposer can starve another by
   flooding the stream — the schedule is fixed before any proposal
   is seen.
2. **Exact accounting**: accepted + rejected = rounds × proposers
   (`ensemble_counted_total`). No proposal is silently dropped or
   double-counted, whoever sent it.
3. **Bad-proposer isolation** (`ensemble_bad_proposer_isolated`): a
   proposer whose every proposal would break the invariant changes
   *nothing* — the final state is identical to running the ensemble
   without it. One broken or adversarial model cannot corrupt,
   block, or even perturb the others' accepted work; it only wastes
   its own slots.
4. **Preservation**: the invariant holds after any number of rounds
   with any proposers (`ensemble_preserves`).

Honest scope: this proves safety, fairness of slots, and isolation.
It does not prove the ensemble proposes *good* changes, that
accepted changes are useful, or anything about real LLM proposers —
proposal quality is measured by ProofGate-Bench, not proved here.
-/

/-- A proposal tagged with which proposer sent it. -/
structure Tagged (P : Type) where
  proposer : Nat
  proposal : P
deriving Repr, DecidableEq

/-- One round: each proposer, in order, contributes one tagged
    proposal for round index `i`. Tags start at `start`. -/
def roundTagged {P : Type} : List (Nat -> P) -> Nat -> Nat -> List (Tagged P)
  | [], _, _ => []
  | f :: fs, i, j => ⟨j, f i⟩ :: roundTagged fs i (j + 1)

/-- The full ensemble stream: `rounds` rounds of the whole team. -/
def ensembleStream {P : Type} (fs : List (Nat -> P)) : Nat -> List (Tagged P)
  | 0 => []
  | n + 1 => roundTagged fs n 0 ++ ensembleStream fs n

theorem roundTagged_length {P : Type} :
    ∀ (fs : List (Nat -> P)) (i j : Nat),
    (roundTagged fs i j).length = fs.length := by
  intro fs
  induction fs with
  | nil => intro i j; rfl
  | cons f fs ih => intro i j; simp [roundTagged, ih]

/-- Fairness: in every round the tags are exactly `j, j+1, …, j+k-1`
    — each proposer appears exactly once, in order. -/
theorem roundTagged_tags {P : Type} :
    ∀ (fs : List (Nat -> P)) (i j : Nat),
    (roundTagged fs i j).map Tagged.proposer =
      List.range' j fs.length := by
  intro fs
  induction fs with
  | nil => intro i j; rfl
  | cons f fs ih =>
      intro i j
      simp only [roundTagged, List.map_cons, List.length_cons]
      rw [ih i (j + 1), List.range'_succ]

theorem roundTagged_proposals {P : Type} :
    ∀ (fs : List (Nat -> P)) (i j : Nat),
    (roundTagged fs i j).map Tagged.proposal = fs.map (fun f => f i) := by
  intro fs
  induction fs with
  | nil => intro i j; rfl
  | cons f fs ih => intro i j; simp [roundTagged, ih]

/-- Total stream size: rounds × proposers, exactly. -/
theorem ensembleStream_length {P : Type} (fs : List (Nat -> P)) :
    ∀ n : Nat, (ensembleStream fs n).length = n * fs.length := by
  intro n
  induction n with
  | zero => simp [ensembleStream]
  | succ n ih =>
      simp [ensembleStream, List.length_append, roundTagged_length, ih,
        Nat.succ_mul]
      omega

/-- Run the ensemble through the Phase 29 gate. Tags are accounting
    metadata; the gate itself judges proposals only. -/
def runEnsemble {α P : Type} (sys : GateSystem α P)
    (fs : List (Nat -> P)) (rounds : Nat) (s : α) : α :=
  runGated sys s ((ensembleStream fs rounds).map Tagged.proposal)

def runEnsembleCounted {α P : Type} (sys : GateSystem α P)
    (fs : List (Nat -> P)) (rounds : Nat) (s : α) : α × GateStats :=
  runGatedCounted sys s ((ensembleStream fs rounds).map Tagged.proposal)

/-- Preservation: any team, any number of rounds, invariant holds. -/
theorem ensemble_preserves {α P : Type} (sys : GateSystem α P)
    (fs : List (Nat -> P)) (rounds : Nat) (s : α)
    (h : sys.invariant s = true) :
    sys.invariant (runEnsemble sys fs rounds s) = true :=
  runGated_preserves sys _ s h

/-- Exact accounting: every slot of every proposer in every round is
    either accepted or rejected — accepted + rejected =
    rounds × proposers. -/
theorem ensemble_counted_total {α P : Type} (sys : GateSystem α P)
    (fs : List (Nat -> P)) (rounds : Nat) (s : α) :
    (runEnsembleCounted sys fs rounds s).2.accepted +
    (runEnsembleCounted sys fs rounds s).2.rejected =
      rounds * fs.length := by
  unfold runEnsembleCounted
  rw [runGatedCounted_total, List.length_map, ensembleStream_length]

/-- Gated runs compose over stream concatenation (used below). -/
theorem runGated_append {α P : Type} (sys : GateSystem α P) :
    ∀ (ps qs : List P) (s : α),
    runGated sys s (ps ++ qs) = runGated sys (runGated sys s ps) qs := by
  intro ps
  induction ps with
  | nil => intro qs s; rfl
  | cons p ps ih =>
      intro qs s
      simp only [List.cons_append, runGated]
      exact ih qs (stepGated sys s p)

/-- Bad-proposer isolation: if `g`'s every proposal would break the
    invariant from any valid state, adding `g` to the team changes
    the final state not at all. The rest of the ensemble's work is
    bit-for-bit unaffected. -/
theorem ensemble_bad_proposer_isolated {α P : Type} (sys : GateSystem α P)
    (g : Nat -> P) (fs : List (Nat -> P))
    (hbad : ∀ (i : Nat) (t : α), sys.invariant t = true ->
      sys.invariant (sys.step t (g i)) = false) :
    ∀ (rounds : Nat) (s : α), sys.invariant s = true ->
    runEnsemble sys (g :: fs) rounds s = runEnsemble sys fs rounds s := by
  intro rounds
  induction rounds with
  | zero => intro s _; rfl
  | succ n ih =>
      intro s hs
      unfold runEnsemble ensembleStream
      rw [List.map_append, List.map_append, roundTagged_proposals,
        roundTagged_proposals]
      simp only [List.map_cons]
      rw [runGated_append, runGated_append]
      show runGated sys (runGated sys s (g n :: fs.map (fun f => f n)))
          ((ensembleStream (g :: fs) n).map Tagged.proposal) = _
      simp only [runGated]
      rw [stepGated_rejects_unsafe sys s (g n) (hbad n s hs)]
      exact ih _ (runGated_preserves sys _ s hs)

/-- No proposers or no rounds: the state is untouched. -/
theorem ensembleStream_nil {P : Type} :
    ∀ rounds : Nat, ensembleStream ([] : List (Nat -> P)) rounds = [] := by
  intro rounds
  induction rounds with
  | zero => rfl
  | succ n ih => simp [ensembleStream, roundTagged, ih]

theorem ensemble_empty {α P : Type} (sys : GateSystem α P)
    (rounds : Nat) (s : α) :
    runEnsemble sys ([] : List (Nat -> P)) rounds s = s := by
  simp [runEnsemble, ensembleStream_nil, runGated]

theorem ensemble_zero_rounds {α P : Type} (sys : GateSystem α P)
    (fs : List (Nat -> P)) (s : α) :
    runEnsemble sys fs 0 s = s := rfl

/-! ### Concrete team on the held-out inventory domain

Three proposers: a restocker, an adversary that always tries to
oversell, and a seller. Four rounds. The adversary's slots are all
rejected; the other two do real work every round. -/

def teamInventory : List (Nat -> InvOp) :=
  [fun _ => .restock 5, fun _ => .sell 999, fun _ => .sell 3]

example :
    runEnsembleCounted inventorySystem teamInventory 4 ⟨10, 0⟩ =
      (⟨18, 0⟩, ⟨8, 4⟩) := by
  decide

/-- The adversary alone in the team changes nothing, for any rounds. -/
example (rounds : Nat) :
    runEnsemble queueSystem [fun _ => QueueOp.resize 0] rounds ⟨0, 100⟩ =
      ⟨0, 100⟩ := by
  have h := ensemble_bad_proposer_isolated queueSystem
    (fun _ => QueueOp.resize 0) []
    (by intro i t ht
        simp [queueSystem, queueInvariant, stepQueue] at ht ⊢) rounds ⟨0, 100⟩ (by decide)
  rwa [ensemble_empty] at h

#check ensemble_preserves
#check ensemble_counted_total
#check ensemble_bad_proposer_isolated
#check roundTagged_tags
