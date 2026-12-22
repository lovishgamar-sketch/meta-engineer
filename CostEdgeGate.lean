import PartyCutGate

/-! Phase 190: Cost edge gate — the strict
lower-cost-per-accepted claim, stated exactly, and
the zero-spend hole in reading it off Phase 125.

The measurable claim is comparative: lower cost per
accepted change than a frontier agent held out, on
the same tasks and the same budget. Phase 125
formalised dominance and a strict edge in accepted
work or spend (`strictlyBeats`), and Phase 130 made
every paired trial strictly beat its baseline. But a
strict edge is not by itself a strict cost-per-
accepted edge: if both sides spent zero, the system
can accept strictly more while cost per accepted
change is 0 on both sides — equal, not lower. Quoting
"lower cost" from `strictlyBeats` alone would
overclaim exactly there.

This phase names the claim itself. `costBeats a b`
is the exact cross-multiplied strict inequality
`a.spent * b.accepted < b.spent * a.accepted`, no
division and no rounding. It is irreflexive and
asymmetric (`costBeats_irrefl`, `costBeats_asymm`),
and it can only hold when the winner accepted
something and the baseline spent something
(`costBeats_accepted_pos`,
`costBeats_baseline_spent_pos`) — the two positivity
conditions are necessary, not bureaucratic. Under
exactly those conditions a Phase 125 strict win
does give the strict cost edge
(`strictlyBeats_costBeats_of_pos`), and conversely a
cost edge on top of dominance forces a strict edge
somewhere (`costBeats_strictlyBeats_of_dominates`),
so under dominance plus positivity the two notions
coincide (`strictlyBeats_iff_costBeats_of_dominates_pos`).
The headline corollary ties it to Phase 130: in a
passing paired claim at a positive floor, every
trial whose baseline spent anything is a strict
cost-per-accepted win (`paired_trial_costBeats`).
In aggregate the paired totals always satisfy the
weak cost inequality (`paired_batch_cost_le`), and
the strict aggregate inequality whenever the totals
themselves carry a strict edge and the same two
positivity conditions hold
(`paired_batch_costBeats_of_edge`). Concretely
(`cost_edge_concrete`) a zero-spend strict win is
not a cost win, while the Phase 130 concrete scores
(spent 4 vs 6, accepted 2 vs 2) are.

Honest scope: this is still bookkeeping over score
records. That a trial's two scores really came from
the same tasks under the same budget, that spend is
measured in one honest unit on both sides, that
accepted counts faithfully record completed held-out
work, that the baseline is a real frontier agent
rather than a strawman, and that the trial list
contains every trial actually run, all remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost or superiority
claim is made — this is the exact shape such a claim
would have to take, with the zero-spend case fenced
off instead of silently absorbed.
-/

/-- Strictly lower cost per accepted change, exact
    cross-multiplied form: `a.spent / a.accepted`
    below `b.spent / b.accepted` with no division,
    no rounding, and no hidden convention at zero. -/
def costBeats (a b : BenchScore) : Prop :=
  a.spent * b.accepted < b.spent * a.accepted

/-- Nothing has strictly lower cost per accepted
    change than itself. -/
theorem costBeats_irrefl (a : BenchScore) :
    ¬ costBeats a a :=
  fun h => Nat.lt_irrefl _ h

/-- The cost edge cannot run both ways: "A cheaper
    per accepted change than B and B cheaper than A"
    is unprovable from these scores. -/
theorem costBeats_asymm {a b : BenchScore}
    (h : costBeats a b) : ¬ costBeats b a :=
  fun h' => by
    unfold costBeats at h h'
    omega

/-- A cost win needs accepted work: with zero
    accepted the right-hand side is zero and no
    spend column can go below it. Reject-all cannot
    be "cheaper per accepted change". -/
theorem costBeats_accepted_pos {a b : BenchScore}
    (h : costBeats a b) : 0 < a.accepted := by
  unfold costBeats at h
  cases ha : a.accepted with
  | zero => simp [ha] at h
  | succ n => omega

/-- A cost win needs a baseline that spent
    something: against a zero-spend baseline there
    is no positive cost per accepted change to come
    in under. -/
theorem costBeats_baseline_spent_pos
    {a b : BenchScore}
    (h : costBeats a b) : 0 < b.spent := by
  unfold costBeats at h
  cases hb : b.spent with
  | zero => simp [hb] at h
  | succ n => omega

/-- Headline: a Phase 125 strict win is a strict
    cost-per-accepted win under exactly the two
    necessary positivity conditions — the winner
    accepted something and the baseline spent
    something. Either strict edge (more accepted, or
    less spent) then moves the cross-multiplied
    inequality strictly. -/
theorem strictlyBeats_costBeats_of_pos
    {a b : BenchScore}
    (h : strictlyBeats a b)
    (ha : 0 < a.accepted) (hb : 0 < b.spent) :
    costBeats a b := by
  obtain ⟨hdom, hedge⟩ := h
  have hacc := hdom.2.2.1
  have hsp := hdom.2.2.2.1
  unfold costBeats
  rcases hedge with hacc' | hsp'
  · exact Nat.mul_lt_mul_of_le_of_lt hsp hacc' hb
  · exact Nat.mul_lt_mul_of_lt_of_le hsp' hacc ha

/-- Converse: dominance plus a strict cost edge
    forces a strict edge in accepted work or spend.
    If both columns were equal the cross products
    would be equal, so the strict inequality has to
    come from somewhere real. -/
theorem costBeats_strictlyBeats_of_dominates
    {a b : BenchScore}
    (hdom : dominates a b) (h : costBeats a b) :
    strictlyBeats a b := by
  refine ⟨hdom, ?_⟩
  by_cases hacc : b.accepted < a.accepted
  · exact Or.inl hacc
  · by_cases hsp : a.spent < b.spent
    · exact Or.inr hsp
    · exfalso
      have e1 : b.accepted = a.accepted := by
        have := hdom.2.2.1
        omega
      have e2 : a.spent = b.spent := by
        have := hdom.2.2.2.1
        omega
      have heq : a.spent * b.accepted
          = b.spent * a.accepted := by
        rw [e1, e2]
      unfold costBeats at h
      omega

/-- Under dominance and the two positivity
    conditions, "strictly beats" and "strictly
    cheaper per accepted change" are the same claim.
    Outside those conditions they are not, and the
    concrete case below shows the gap is real. -/
theorem strictlyBeats_iff_costBeats_of_dominates_pos
    {a b : BenchScore}
    (hdom : dominates a b)
    (ha : 0 < a.accepted) (hb : 0 < b.spent) :
    strictlyBeats a b ↔ costBeats a b :=
  ⟨fun h => strictlyBeats_costBeats_of_pos h ha hb,
   fun h => costBeats_strictlyBeats_of_dominates
     hdom h⟩

/-- Headline corollary for Phase 130: in a passing
    paired claim at a positive floor, every trial
    whose baseline spent anything is a strict
    cost-per-accepted win for the system. The floor
    supplies the accepted-work positivity; only the
    baseline-spend condition remains to check, and
    it cannot be waived. -/
theorem paired_trial_costBeats {k : Nat}
    (hk : 0 < k)
    {tuning heldout : List Nat}
    {trials : List Trial} {tr : Trial}
    (h : pairedVerdict k tuning heldout trials)
    (hm : tr ∈ trials)
    (hb : 0 < tr.baseline.spent) :
    costBeats tr.system tr.baseline := by
  have hmember := paired_member h hm
  have ha : 0 < tr.system.accepted := by
    have := hmember.1.1.1
    omega
  exact strictlyBeats_costBeats_of_pos
    hmember.2 ha hb

/-- Aggregate weak cost inequality: over all trials
    of a passing paired claim, total system spend
    times total baseline accepted work never exceeds
    total baseline spend times total system accepted
    work. Earned per trial, quoted in aggregate. -/
theorem paired_batch_cost_le {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    batchSpent (systemRuns trials)
        * batchAccepted (baselineRuns trials)
      ≤ batchSpent (baselineRuns trials)
        * batchAccepted (systemRuns trials) :=
  Nat.mul_le_mul
    (paired_batchSpent_le_baseline h)
    (paired_batchAccepted_baseline_le h)

/-- Aggregate strict cost inequality, conditional
    form: if the paired totals themselves carry a
    strict edge (more total accepted work, or less
    total spend) and the two positivity conditions
    hold at the total level, the aggregate cost per
    accepted change is strictly lower. The edge is
    stated as a hypothesis rather than derived, so
    no aggregate strictness is claimed from per-trial
    edges alone without checking the totals. -/
theorem paired_batch_costBeats_of_edge {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials)
    (hedge :
      batchAccepted (baselineRuns trials)
          < batchAccepted (systemRuns trials)
        ∨ batchSpent (systemRuns trials)
          < batchSpent (baselineRuns trials))
    (ha : 0 < batchAccepted (systemRuns trials))
    (hb : 0 < batchSpent (baselineRuns trials)) :
    batchSpent (systemRuns trials)
        * batchAccepted (baselineRuns trials)
      < batchSpent (baselineRuns trials)
        * batchAccepted (systemRuns trials) := by
  rcases hedge with hacc | hsp
  · exact Nat.mul_lt_mul_of_le_of_lt
      (paired_batchSpent_le_baseline h) hacc hb
  · exact Nat.mul_lt_mul_of_lt_of_le
      hsp (paired_batchAccepted_baseline_le h) ha

/-- Concretely: accepting 2 against 1 with zero
    spend on both sides is a Phase 125 strict win
    but not a cost win — 0 per accepted change on
    both sides is equal, not lower — while the
    Phase 130 concrete scores, spent 4 against 6 at
    accepted 2 against 2, are a strict cost win.
    The positivity conditions are exactly what
    separates the two. -/
theorem cost_edge_concrete :
    strictlyBeats ⟨2, 2, 0, 0, 10, 10, 15⟩
        ⟨1, 2, 0, 0, 10, 10, 14⟩
      ∧ ¬ costBeats ⟨2, 2, 0, 0, 10, 10, 15⟩
        ⟨1, 2, 0, 0, 10, 10, 14⟩
      ∧ costBeats ⟨2, 2, 0, 4, 10, 10, 15⟩
        ⟨2, 2, 0, 6, 10, 10, 14⟩ := by
  refine ⟨⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩,
    Or.inl ?_⟩, ?_, ?_⟩ <;> simp [costBeats]

#print axioms costBeats_irrefl
#print axioms costBeats_asymm
#print axioms costBeats_accepted_pos
#print axioms costBeats_baseline_spent_pos
#print axioms strictlyBeats_costBeats_of_pos
#print axioms costBeats_strictlyBeats_of_dominates
#print axioms strictlyBeats_iff_costBeats_of_dominates_pos
#print axioms paired_trial_costBeats
#print axioms paired_batch_cost_le
#print axioms paired_batch_costBeats_of_edge
#print axioms cost_edge_concrete
