import CostEdgeGate

/-! Phase 191: Aggregate cost gate — the strict
aggregate cost claim, unconditional, and the
Simpson fence showing why dominance is load-bearing.

Phase 190 left the aggregate strict cost inequality
conditional: `paired_batch_costBeats_of_edge`
assumed the paired totals themselves carry a strict
edge, rather than deriving it. That assumption is
in fact derivable. Every trial of a passing paired
claim strictly beats its baseline, so each column
is weak in every trial and strict in at least the
head trial; summing, the totals carry a strict
edge in accepted work or in spend
(`paired_batch_edge`). The two positivity
conditions also come from the claim itself: a
positive floor makes total system accepted work
positive (`paired_batchAccepted_pos`), and one
baseline that spent anything makes total baseline
spend positive
(`paired_batchSpent_baseline_pos_of_mem`). So the
headline (`paired_batch_costBeats`) needs only a
positive floor and one baseline with positive
spend — no totals hypothesis to check by hand.

The conditions are also necessary at the aggregate
level (`aggregate_cost_accepted_pos`,
`aggregate_cost_baseline_spent_pos`): a strict
aggregate cost inequality cannot hold with zero
total system accepted work or zero total baseline
spend, so a zero-spend baseline batch can never be
quoted as a strict aggregate cost win
(`aggregate_cost_impossible_of_baseline_spent_zero`).

Why the dominance clause in `pairedVerdict` cannot
be dropped: per-trial `costBeats` alone does not
aggregate. `simpson_cost_concrete` gives two pairs
where the system is strictly cheaper per accepted
change in each pair, yet strictly more expensive
in aggregate — the system does most of its work in
the expensive pair, the baseline most of its work
in the cheap pair (Simpson's paradox). Neither
pair dominates, which is exactly the clause that
blocks this. Quoting per-trial cost wins without
dominance, or quoting the aggregate of a
non-dominating pairing, would overclaim; inside a
passing paired claim the aggregate strict cost
inequality is now a theorem, not a hypothesis.

Honest scope: bookkeeping over score records, as
in Phase 190. Same tasks and budget in practice,
one honest spend unit on both sides, faithful
accepted counts, a real frontier baseline rather
than a strawman, a complete trial list, sealing,
and the independent oracle all remain benchmark
TCB. The v1 proposer is still synthetic, not a
frontier LLM, no trial of this shape has been run
against one, and no lower-cost or superiority
claim is made; this removes a hypothesis from the
exact shape such a claim would have to take, and
fences the aggregation step that shape relies on.
-/

/-- A member with positive accepted work makes the
    batch total positive: totals cannot hide a
    positive member. -/
theorem batchAccepted_pos_of_mem
    {runs : List BenchScore} {sc : BenchScore}
    (hm : sc ∈ runs) (h : 0 < sc.accepted) :
    0 < batchAccepted runs := by
  induction runs with
  | nil => simp at hm
  | cons a l ih =>
    simp only [batchAccepted, List.map_cons,
      List.sum_cons]
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · omega
    · have := ih hm
      simp only [batchAccepted] at this
      omega

/-- A member with positive spend makes the batch
    spend total positive. -/
theorem batchSpent_pos_of_mem
    {runs : List BenchScore} {sc : BenchScore}
    (hm : sc ∈ runs) (h : 0 < sc.spent) :
    0 < batchSpent runs := by
  induction runs with
  | nil => simp at hm
  | cons a l ih =>
    simp only [batchSpent, List.map_cons,
      List.sum_cons]
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · omega
    · have := ih hm
      simp only [batchSpent] at this
      omega

/-- Positive floor, positive total: in a passing
    paired claim at a positive floor the system
    accepted something in aggregate. The first
    Phase 190 positivity condition, derived. -/
theorem paired_batchAccepted_pos {k : Nat}
    (hk : 0 < k)
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    0 < batchAccepted (systemRuns trials) := by
  cases trials with
  | nil => exact absurd rfl h.1
  | cons a l =>
    apply batchAccepted_pos_of_mem
      (sc := a.system)
    · simp [systemRuns]
    · have := (paired_member (tr := a) h (by simp)).1.1.1
      omega

/-- One baseline that spent anything makes total
    baseline spend positive. The second Phase 190
    positivity condition, derived from one trial. -/
theorem paired_batchSpent_baseline_pos_of_mem
    {trials : List Trial} {tr : Trial}
    (hm : tr ∈ trials)
    (hb : 0 < tr.baseline.spent) :
    0 < batchSpent (baselineRuns trials) := by
  apply batchSpent_pos_of_mem (sc := tr.baseline)
  · simp only [baselineRuns, List.mem_map]
    exact ⟨tr, hm, rfl⟩
  · exact hb

/-- The totals carry a strict edge: every trial is
    weak in both columns and the head trial is
    strict in one of them, so the summed columns
    are strict in accepted work or in spend. This
    is the hypothesis Phase 190 had to assume,
    now derived from the claim itself. -/
theorem paired_batch_edge {k : Nat}
    {tuning heldout : List Nat}
    {trials : List Trial}
    (h : pairedVerdict k tuning heldout trials) :
    batchAccepted (baselineRuns trials)
        < batchAccepted (systemRuns trials)
      ∨ batchSpent (systemRuns trials)
        < batchSpent (baselineRuns trials) := by
  induction trials with
  | nil => exact absurd rfl h.1
  | cons a l ih =>
    have ha := (h.2.2.1 a (by simp)).2
    have hacc := ha.1.2.2.1
    have hsp := ha.1.2.2.2.1
    have htail :
        batchAccepted (baselineRuns l)
            ≤ batchAccepted (systemRuns l)
          ∧ batchSpent (systemRuns l)
            ≤ batchSpent (baselineRuns l) := by
      by_cases hlne : l = []
      · subst hlne
        simp [baselineRuns, systemRuns,
          batchAccepted, batchSpent]
      · have hl : pairedVerdict k tuning heldout l :=
          ⟨hlne, h.2.1,
            fun tr hm => h.2.2.1 tr (by simp [hm]),
            (List.nodup_append.mp (by
              simpa [List.flatMap_cons] using
                h.2.2.2)).2.1⟩
        exact ⟨paired_batchAccepted_baseline_le hl,
          paired_batchSpent_le_baseline hl⟩
    simp only [baselineRuns, systemRuns,
      batchAccepted, batchSpent, List.map_cons,
      List.sum_cons] at htail ⊢
    rcases ha.2 with hedge | hedge
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- Headline: a passing paired claim at a positive
    floor, with at least one baseline that spent
    anything, is a strict aggregate cost-per-
    accepted win. No totals hypothesis: the edge
    and both positivity conditions are derived
    from the claim. The one remaining hypothesis
    is necessary (see below), not bureaucratic. -/
theorem paired_batch_costBeats {k : Nat}
    (hk : 0 < k)
    {tuning heldout : List Nat}
    {trials : List Trial} {tr : Trial}
    (h : pairedVerdict k tuning heldout trials)
    (hm : tr ∈ trials)
    (hb : 0 < tr.baseline.spent) :
    batchSpent (systemRuns trials)
        * batchAccepted (baselineRuns trials)
      < batchSpent (baselineRuns trials)
        * batchAccepted (systemRuns trials) :=
  paired_batch_costBeats_of_edge h
    (paired_batch_edge h)
    (paired_batchAccepted_pos hk h)
    (paired_batchSpent_baseline_pos_of_mem hm hb)

/-- Necessity, accepted side: a strict aggregate
    cost inequality needs positive total system
    accepted work. Reject-all in aggregate cannot
    be cheaper per accepted change. -/
theorem aggregate_cost_accepted_pos
    {trials : List Trial}
    (h : batchSpent (systemRuns trials)
        * batchAccepted (baselineRuns trials)
      < batchSpent (baselineRuns trials)
        * batchAccepted (systemRuns trials)) :
    0 < batchAccepted (systemRuns trials) := by
  cases ha : batchAccepted (systemRuns trials) with
  | zero => simp [ha] at h
  | succ n => omega

/-- Necessity, spend side: a strict aggregate cost
    inequality needs positive total baseline spend.
    There is no coming in under a zero-spend
    baseline batch. -/
theorem aggregate_cost_baseline_spent_pos
    {trials : List Trial}
    (h : batchSpent (systemRuns trials)
        * batchAccepted (baselineRuns trials)
      < batchSpent (baselineRuns trials)
        * batchAccepted (systemRuns trials)) :
    0 < batchSpent (baselineRuns trials) := by
  cases hb : batchSpent (baselineRuns trials) with
  | zero => simp [hb] at h
  | succ n => omega

/-- Zero total baseline spend kills the strict
    aggregate cost claim outright, however much
    the system accepted. -/
theorem aggregate_cost_impossible_of_baseline_spent_zero
    {trials : List Trial}
    (hb : batchSpent (baselineRuns trials) = 0) :
    ¬ batchSpent (systemRuns trials)
        * batchAccepted (baselineRuns trials)
      < batchSpent (baselineRuns trials)
        * batchAccepted (systemRuns trials) :=
  fun h => by
    have := aggregate_cost_baseline_spent_pos h
    omega

/-- One trial: the aggregate inequality is exactly
    the per-trial cost edge, nothing gained or
    lost by summing a singleton. -/
theorem singleton_batch_cost_iff (tr : Trial) :
    batchSpent (systemRuns [tr])
        * batchAccepted (baselineRuns [tr])
      < batchSpent (baselineRuns [tr])
        * batchAccepted (systemRuns [tr])
    ↔ costBeats tr.system tr.baseline := by
  simp [systemRuns, baselineRuns, batchSpent,
    batchAccepted, costBeats]

/-- Simpson fence, concretely: the system is
    strictly cheaper per accepted change in each
    pair (1 spent / 10 accepted against 20 / 100,
    then 900 / 100 against 10 / 1), yet strictly
    more expensive in aggregate (901 / 110 against
    30 / 101). Neither pair dominates — the system
    accepts less in the first pair and spends more
    in the second — so a passing paired claim,
    whose dominance clause excludes exactly this
    shape, is what makes the headline aggregation
    sound. Per-trial cost wins alone do not add up
    to an aggregate cost win. -/
theorem simpson_cost_concrete :
    costBeats ⟨10, 10, 0, 1, 1000, 10, 15⟩
        ⟨100, 100, 0, 20, 1000, 10, 14⟩
      ∧ costBeats ⟨100, 100, 0, 900, 1000, 10, 15⟩
        ⟨1, 1, 0, 10, 1000, 10, 14⟩
      ∧ ¬ dominates ⟨10, 10, 0, 1, 1000, 10, 15⟩
        ⟨100, 100, 0, 20, 1000, 10, 14⟩
      ∧ ¬ dominates ⟨100, 100, 0, 900, 1000, 10, 15⟩
        ⟨1, 1, 0, 10, 1000, 10, 14⟩
      ∧ ¬ (901 * 101 < 30 * 110)
      ∧ 30 * 110 < 901 * 101 := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩ <;>
    simp [costBeats, dominates]

#print axioms batchAccepted_pos_of_mem
#print axioms batchSpent_pos_of_mem
#print axioms paired_batchAccepted_pos
#print axioms paired_batchSpent_baseline_pos_of_mem
#print axioms paired_batch_edge
#print axioms paired_batch_costBeats
#print axioms aggregate_cost_accepted_pos
#print axioms aggregate_cost_baseline_spent_pos
#print axioms aggregate_cost_impossible_of_baseline_spent_zero
#print axioms singleton_batch_cost_iff
#print axioms simpson_cost_concrete
