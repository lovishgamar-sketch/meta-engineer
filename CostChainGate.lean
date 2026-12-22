import AggregateCostGate

/-! Phase 192: Cost chain gate — the cost edge
chains, cannot cycle, and cannot be manufactured
by rescaling or by weakening the comparison.

Phases 190-191 named the strict lower-cost-per-
accepted claim (`costBeats`) and derived it in
aggregate from a passing paired claim. But a
comparative claim will be quoted in chains: the
system cheaper than baseline B, B cheaper than an
older baseline C, so the system cheaper than C.
That inference is only sound if `costBeats` is
transitive, and transitivity is not automatic for
cross-multiplied inequalities over `Nat` with
zeroes allowed — the middle score's accepted and
spent columns are exactly where a zero could
break the chain. It does not: a cost win forces
the winner's accepted column and the baseline's
spent column positive (Phase 190), so the middle
score of a chain has both columns positive and
the cancellation goes through (`costBeats_trans`).
Chains of any length therefore collapse to their
endpoints (`costBeats_chain4` for four), and no
cycle of "cheaper than" claims can close
(`costBeats_no_cycle3`): A cheaper than B cheaper
than C cheaper than A is unprovable from scores,
so a cyclic quotation is necessarily quoting at
least one edge the scores do not support.

Two manufacturing routes are fenced. Improving
the winner (less spend, more accepted) or
worsening the baseline preserves a real edge
(`costBeats_mono_left`, `costBeats_mono_right`,
`costBeats_mono`) — monotonicity, so the edge
cannot be lost by genuine improvement — and
rescaling either side's spent and accepted
columns by the same positive factor neither
creates nor destroys an edge
(`costBeats_scale_left_iff`,
`costBeats_scale_right_iff`): duplicating a
trial, or changing the spend unit on one side
only in both columns, does not manufacture a
cost win. The factor must be positive; scaling
by zero zeroes both columns and the resulting
record supports no cost claim at all, which is
the Phase 190 zero fence again.

Honest scope: bookkeeping over score records, as
in Phases 190-191. Same tasks and budget in
practice, one honest spend unit on both sides,
faithful accepted counts, a real frontier
baseline rather than a strawman, a complete
trial list, sealing, and the independent oracle
all remain benchmark TCB. Transitivity chains
score records, not experiments: if the two edges
were measured on different task sets, the chained
claim inherits that mismatch, which no theorem
here can detect. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost
or superiority claim is made; this is the algebra
such a claim would have to obey when quoted in
chains. -/

/-- Headline: the cost edge is transitive. The
    middle score's accepted column is positive
    (it won against `c`) and its spent column is
    positive (it was the baseline `a` beat), so
    multiplying the two cross-multiplied
    inequalities and cancelling the middle
    accepted column is sound even with zeroes
    allowed in the endpoint columns. -/
theorem costBeats_trans {a b c : BenchScore}
    (hab : costBeats a b) (hbc : costBeats b c) :
    costBeats a c := by
  have ha_acc : 0 < a.accepted :=
    costBeats_accepted_pos hab
  have hb_acc : 0 < b.accepted :=
    costBeats_accepted_pos hbc
  have hc_sp : 0 < c.spent :=
    costBeats_baseline_spent_pos hbc
  unfold costBeats at hab hbc ⊢
  by_cases hc_acc : c.accepted = 0
  · rw [hc_acc, Nat.mul_zero]
    exact Nat.mul_pos hc_sp ha_acc
  · have hc_acc_pos : 0 < c.accepted :=
      Nat.pos_of_ne_zero hc_acc
    have h3 : (a.spent * b.accepted) * c.accepted
        < (b.spent * a.accepted) * c.accepted :=
      Nat.mul_lt_mul_of_lt_of_le hab
        (Nat.le_refl _) hc_acc_pos
    have h4 : (b.spent * c.accepted) * a.accepted
        < (c.spent * b.accepted) * a.accepted :=
      Nat.mul_lt_mul_of_lt_of_le hbc
        (Nat.le_refl _) ha_acc
    have hmid : (b.spent * a.accepted) * c.accepted
        = (b.spent * c.accepted) * a.accepted :=
      Nat.mul_right_comm _ _ _
    have h5 : (a.spent * b.accepted) * c.accepted
        < (c.spent * b.accepted) * a.accepted :=
      Nat.lt_trans h3 (hmid ▸ h4)
    have e1 : (a.spent * b.accepted) * c.accepted
        = b.accepted * (a.spent * c.accepted) := by
      rw [Nat.mul_comm a.spent b.accepted,
        Nat.mul_assoc]
    have e2 : (c.spent * b.accepted) * a.accepted
        = b.accepted * (c.spent * a.accepted) := by
      rw [Nat.mul_comm c.spent b.accepted,
        Nat.mul_assoc]
    rw [e1, e2] at h5
    exact Nat.lt_of_mul_lt_mul_left h5

/-- No cycle: three "cheaper per accepted change"
    claims cannot close into a ring. Any cyclic
    quotation is quoting at least one edge the
    scores do not support. -/
theorem costBeats_no_cycle3 {a b c : BenchScore}
    (hab : costBeats a b) (hbc : costBeats b c) :
    ¬ costBeats c a :=
  fun hca => costBeats_irrefl a
    (costBeats_trans (costBeats_trans hab hbc) hca)

/-- Chains collapse to their endpoints: four
    scores in a cost chain give the endpoint edge
    directly, so quoting the chain adds nothing
    beyond the endpoint comparison. -/
theorem costBeats_chain4 {a b c d : BenchScore}
    (hab : costBeats a b) (hbc : costBeats b c)
    (hcd : costBeats c d) : costBeats a d :=
  costBeats_trans (costBeats_trans hab hbc) hcd

/-- Improving the winner preserves the edge:
    spending no more and accepting no less cannot
    lose a strict cost win. -/
theorem costBeats_mono_left {a a' b : BenchScore}
    (hsp : a'.spent ≤ a.spent)
    (hacc : a.accepted ≤ a'.accepted)
    (h : costBeats a b) : costBeats a' b := by
  unfold costBeats at h ⊢
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ hsp)
    (Nat.lt_of_lt_of_le h
      (Nat.mul_le_mul_left _ hacc))

/-- Worsening the baseline preserves the edge:
    a baseline that spends no less and accepts no
    more is no harder to be cheaper than. -/
theorem costBeats_mono_right {a b b' : BenchScore}
    (hsp : b.spent ≤ b'.spent)
    (hacc : b'.accepted ≤ b.accepted)
    (h : costBeats a b) : costBeats a b' := by
  unfold costBeats at h ⊢
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ hacc)
    (Nat.lt_of_lt_of_le h
      (Nat.mul_le_mul_right _ hsp))

/-- Both moves at once: improve the winner and
    worsen the baseline, the edge survives. -/
theorem costBeats_mono {a a' b b' : BenchScore}
    (hsp : a'.spent ≤ a.spent)
    (hacc : a.accepted ≤ a'.accepted)
    (hsp' : b.spent ≤ b'.spent)
    (hacc' : b'.accepted ≤ b.accepted)
    (h : costBeats a b) : costBeats a' b' :=
  costBeats_mono_right hsp' hacc'
    (costBeats_mono_left hsp hacc h)

/-- Rescaling the winner's spent and accepted
    columns by the same positive factor neither
    creates nor destroys the edge: duplicating a
    trial, or recounting it in a finer unit, does
    not manufacture a cost win. -/
theorem costBeats_scale_left_iff {k : Nat}
    (hk : 0 < k) (a b : BenchScore) :
    costBeats
        ⟨k * a.accepted, a.attempts, a.violations,
          k * a.spent, a.budget, a.sealedStart,
          a.sealedFinal⟩ b
      ↔ costBeats a b := by
  unfold costBeats
  show (k * a.spent) * b.accepted
      < b.spent * (k * a.accepted)
    ↔ a.spent * b.accepted < b.spent * a.accepted
  have e1 : (k * a.spent) * b.accepted
      = k * (a.spent * b.accepted) := by
    rw [Nat.mul_assoc]
  have e2 : b.spent * (k * a.accepted)
      = k * (b.spent * a.accepted) := by
    rw [← Nat.mul_assoc, Nat.mul_comm b.spent k,
      Nat.mul_assoc]
  rw [e1, e2]
  exact Nat.mul_lt_mul_left hk

/-- Rescaling the baseline's columns by the same
    positive factor likewise neither creates nor
    destroys the edge. -/
theorem costBeats_scale_right_iff {k : Nat}
    (hk : 0 < k) (a b : BenchScore) :
    costBeats a
        ⟨k * b.accepted, b.attempts, b.violations,
          k * b.spent, b.budget, b.sealedStart,
          b.sealedFinal⟩
      ↔ costBeats a b := by
  unfold costBeats
  show a.spent * (k * b.accepted)
      < (k * b.spent) * a.accepted
    ↔ a.spent * b.accepted < b.spent * a.accepted
  have e1 : a.spent * (k * b.accepted)
      = k * (a.spent * b.accepted) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a.spent k,
      Nat.mul_assoc]
  have e2 : (k * b.spent) * a.accepted
      = k * (b.spent * a.accepted) := by
    rw [Nat.mul_assoc]
  rw [e1, e2]
  exact Nat.mul_lt_mul_left hk

/-- Scaling by zero destroys the record's ability
    to support any cost claim: both columns zero
    is the Phase 190 zero fence, not a free win. -/
theorem costBeats_scale_zero_left (a b : BenchScore) :
    ¬ costBeats
        ⟨0 * a.accepted, a.attempts, a.violations,
          0 * a.spent, a.budget, a.sealedStart,
          a.sealedFinal⟩ b := by
  unfold costBeats
  simp

/-- Concretely: spent/accepted 1/2 beats 2/2
    beats 3/2, the chain collapses to 1/2 beats
    3/2, and the closing edge of the cycle,
    3/2 beats 1/2, does not hold. -/
theorem cost_chain_concrete :
    costBeats ⟨2, 2, 0, 1, 10, 10, 15⟩
        ⟨2, 2, 0, 2, 10, 10, 14⟩
      ∧ costBeats ⟨2, 2, 0, 2, 10, 10, 14⟩
        ⟨2, 2, 0, 3, 10, 10, 13⟩
      ∧ costBeats ⟨2, 2, 0, 1, 10, 10, 15⟩
        ⟨2, 2, 0, 3, 10, 10, 13⟩
      ∧ ¬ costBeats ⟨2, 2, 0, 3, 10, 10, 13⟩
        ⟨2, 2, 0, 1, 10, 10, 15⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [costBeats]

#print axioms costBeats_trans
#print axioms costBeats_no_cycle3
#print axioms costBeats_chain4
#print axioms costBeats_mono_left
#print axioms costBeats_mono_right
#print axioms costBeats_mono
#print axioms costBeats_scale_left_iff
#print axioms costBeats_scale_right_iff
#print axioms costBeats_scale_zero_left
#print axioms cost_chain_concrete
