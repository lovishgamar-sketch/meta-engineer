import MarginPoolGate

/-! Phase 203: Margin subset gate — cherry-picking a
subset can inflate a margin, and the inflation itself
proves the dropped remainder was below the line.

Phase 202 trapped a pooled margin between its
components, but left the dual reporting move open:
do not pool everything — report only the cheap part
of a run and quietly drop the expensive remainder.
Unlike pooling, subsetting really can manufacture a
headline: the concrete case below passes the checker
at margin 7 on the kept part while the whole run
fails even margin 0 (`marginSubset_concrete`). So a
subset margin is never sound on its own. What this
phase proves is the audit that catches it. If the
kept part passes at `m` and the whole fails at `m`,
the dropped part must fail at `m`
(`dropped_fails_of_kept_pass_whole_fail`): an inflated
subset is proof the remainder was below the line, not
a free win. The only way a subset quote is honest is
completeness — if both parts pass, the whole passes
(`whole_pass_of_both_pass`), and if the whole passes,
at least one part already did
(`part_pass_of_whole_pass`). At exact-margin level the
whole still lies between kept and dropped
(`exactMargin_whole_between`), so a kept margin above
the whole forces the dropped margin at or below the
whole (`dropped_le_whole_of_kept_gt_whole`), and a
kept margin below the whole forces the dropped margin
at or above it (`whole_le_dropped_of_kept_lt_whole`).
The same trap holds cherry-picking the baseline:
passing against a kept baseline part while failing
against the whole baseline proves the dropped baseline
part was the harder target
(`dropped_baseline_fails_of_kept_pass_whole_fail`).

Honest scope: bookkeeping over score records, as in
Phases 190-202. This phase does not stop anyone
reporting a subset; it proves such a report cannot be
quoted as the whole run's margin without the dropped
part failing the same line, so a complete trial list
remains required. Same sealed tasks, one honest spend
unit, faithful counts, a real frontier baseline rather
than a strawman, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this shape
has been run against one, and no lower-cost, margin,
or superiority claim is made. -/

/-- Completeness is the honest route: if both the kept
    and the dropped part pass at `m`, the whole run
    passes at `m`, so nothing was hidden by splitting. -/
theorem whole_pass_of_both_pass
    {m : Nat} {kept dropped c : BenchScore}
    (hk : marginFactorCheck m kept c = true)
    (hd : marginFactorCheck m dropped c = true) :
    marginFactorCheck m (poolScore kept dropped) c
      = true :=
  marginFactorCheck_pool_of_both hk hd

/-- If the whole run passes at `m`, at least one part
    already passed it: splitting cannot create a pass
    neither part had. -/
theorem part_pass_of_whole_pass
    {m : Nat} {kept dropped c : BenchScore}
    (hwhole : marginFactorCheck m
        (poolScore kept dropped) c = true) :
    marginFactorCheck m kept c = true
      ∨ marginFactorCheck m dropped c = true :=
  marginFactorCheck_pool_imp hwhole

/-- The cherry-pick trap: if the kept part passes at
    `m` but the whole run fails at `m`, the dropped
    part must fail at `m`. An inflated subset margin
    is proof the remainder was below the line. -/
theorem dropped_fails_of_kept_pass_whole_fail
    {m : Nat} {kept dropped c : BenchScore}
    (hk : marginFactorCheck m kept c = true)
    (hwhole : marginFactorCheck m
        (poolScore kept dropped) c = false) :
    marginFactorCheck m dropped c = false := by
  by_cases hd : marginFactorCheck m dropped c = true
  · rw [whole_pass_of_both_pass hk hd] at hwhole
    exact absurd hwhole (by simp)
  · cases h : marginFactorCheck m dropped c with
    | true => exact absurd h hd
    | false => rfl

/-- The whole run's exact margin lies between the kept
    and dropped margins: subsetting moves the quote
    only by hiding the other side of the trap. -/
theorem exactMargin_whole_between
    {kept dropped c : BenchScore}
    (hk : 0 < kept.spent) (hd : 0 < dropped.spent)
    (hc : 0 < c.accepted) :
    min (exactMargin kept c) (exactMargin dropped c)
        ≤ exactMargin (poolScore kept dropped) c
      ∧ exactMargin (poolScore kept dropped) c
        ≤ max (exactMargin kept c)
            (exactMargin dropped c) :=
  ⟨exactMargin_min_le_pool hk hd hc,
   exactMargin_pool_le_max hk hd hc⟩

/-- If the kept margin beats the whole margin, the
    dropped margin is at or below the whole: the
    inflation came from hiding a weaker remainder. -/
theorem dropped_le_whole_of_kept_gt_whole
    {kept dropped c : BenchScore}
    (hk : 0 < kept.spent) (hd : 0 < dropped.spent)
    (hc : 0 < c.accepted)
    (hgt : exactMargin (poolScore kept dropped) c
        < exactMargin kept c) :
    exactMargin dropped c
      ≤ exactMargin (poolScore kept dropped) c := by
  have hmin := (exactMargin_whole_between hk hd hc).1
  omega

/-- Dually, if the kept margin is below the whole
    margin, the dropped margin is at or above the
    whole: a deflated subset hides a stronger part. -/
theorem whole_le_dropped_of_kept_lt_whole
    {kept dropped c : BenchScore}
    (hk : 0 < kept.spent) (hd : 0 < dropped.spent)
    (hc : 0 < c.accepted)
    (hlt : exactMargin kept c
        < exactMargin (poolScore kept dropped) c) :
    exactMargin (poolScore kept dropped) c
      ≤ exactMargin dropped c := by
  have hmax := (exactMargin_whole_between hk hd hc).2
  omega

/-- Cherry-picking the baseline is trapped the same
    way: passing against a kept baseline part while
    failing against the whole baseline proves the
    dropped baseline part was the harder target. -/
theorem dropped_baseline_fails_of_kept_pass_whole_fail
    {m : Nat} {a kept dropped : BenchScore}
    (hk : marginFactorCheck m a kept = true)
    (hwhole : marginFactorCheck m a
        (poolScore kept dropped) = false) :
    marginFactorCheck m a dropped = false := by
  by_cases hd : marginFactorCheck m a dropped = true
  · rw [marginFactorCheck_pool_baseline_of_both hk hd]
      at hwhole
    exact absurd hwhole (by simp)
  · cases h : marginFactorCheck m a dropped with
    | true => exact absurd h hd
    | false => rfl

/-- Concretely, subsetting really can inflate: the
    kept part (cost 1 per accepted change) passes at
    margin 7 against the cost-8 baseline, but pooled
    with the dropped remainder (cost 100) the whole
    run fails even margin 0, and the dropped part
    fails margin 7 as the trap requires. A subset
    quote without a complete trial list is unsound. -/
theorem marginSubset_concrete :
    marginFactorCheck 7 ⟨8, 8, 0, 8, 100, 10, 18⟩
        ⟨1, 1, 0, 8, 100, 10, 11⟩ = true
      ∧ marginFactorCheck 0
          (poolScore ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨1, 1, 0, 100, 100, 10, 11⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = false
      ∧ marginFactorCheck 7 ⟨1, 1, 0, 100, 100, 10, 11⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = false
      ∧ exactMargin ⟨8, 8, 0, 8, 100, 10, 18⟩
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 7
      ∧ exactMargin
          (poolScore ⟨8, 8, 0, 8, 100, 10, 18⟩
            ⟨1, 1, 0, 100, 100, 10, 11⟩)
          ⟨1, 1, 0, 8, 100, 10, 11⟩ = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms whole_pass_of_both_pass
#print axioms part_pass_of_whole_pass
#print axioms dropped_fails_of_kept_pass_whole_fail
#print axioms exactMargin_whole_between
#print axioms dropped_le_whole_of_kept_gt_whole
#print axioms whole_le_dropped_of_kept_lt_whole
#print axioms dropped_baseline_fails_of_kept_pass_whole_fail
#print axioms marginSubset_concrete
