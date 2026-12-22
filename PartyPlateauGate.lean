import PartyFrontierJumpGate

/-! Phase 185: Party plateau gate — exactly when
extra budget buys nobody, and how few budget steps
can ever be productive.

Phase 184 measured single budget steps (`jumpAt`).
This phase measures stretches: the admitted count
at budget `b + d` equals the count at budget `b`
iff no count's minimum budget lies in the interval
`(b, b + d]` (`length_eq_iff_no_min_in_interval`),
so a plateau is exactly a budget interval containing
no minimum, and the count is constant on the whole
plateau (`length_eq_of_no_min_in_interval`).
Counting steps: `productiveCount B` counts the first
`B` steps with a positive jump and `idleCount B`
the rest; they sum to `B`
(`productive_add_idle`), the productive steps never
exceed the total jump (`productive_le_jumpSum`) and
hence never exceed the rival count itself
(`productive_le_rivals_length`) — however large the
budget, at most `rivals.length` single-unit steps
ever admit anyone. No productive step in the first
`B` steps iff the count never moved
(`productive_eq_zero_iff_length_eq`). And a plateau
below the full count always ends: if fewer than all
rivals are admitted at budget `b`, some later step
at or before the marginal total is productive
(`exists_productive_of_length_lt`) — there is no
permanent stall short of full admission.
Concretely (`party_plateau_concrete`) the party-1
replay list admits both rivals at budget 0, so its
first three steps are all idle, none productive,
and the multi-core stays at least 1.

Honest scope: plateaus and step counts are over
budgets for the listed rivals in the given order
under the marginal-total price against the listed
seen set — exact step behaviour of this admission
problem, not a claim that an efficient rule finds
the cheapest set, and not a claim that productive
steps are few in wall-clock or token cost.
Off-record or unlisted-family equivocation is not
priced here, ids can be shared or multiplied, and
no real stake is slashed or spent. Real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-184 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority claim
is made.
-/

/-- How many of the first `B` single-unit budget
    steps admit at least one new rival. -/
def productiveCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    Nat → Nat
  | 0 => 0
  | B + 1 => productiveCount f seen rivals B
      + (if jumpAt f seen rivals B = 0 then 0 else 1)

/-- How many of the first `B` single-unit budget
    steps admit nobody new. -/
def idleCount
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation)) :
    Nat → Nat
  | 0 => 0
  | B + 1 => idleCount f seen rivals B
      + (if jumpAt f seen rivals B = 0 then 1 else 0)

/-- Headline: the admitted count is unchanged from
    budget `b` to budget `b + d` iff no count's
    minimum budget lies in `(b, b + d]` — a plateau
    is exactly a budget interval with no minimum
    inside it. -/
theorem length_eq_iff_no_min_in_interval
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (b d : Nat) :
    (optimalAdmit f seen rivals (b + d)).length
        = (optimalAdmit f seen rivals b).length
      ↔ ∀ k : Nat, k < rivals.length
          → ¬ (b < minBudgetForCount f seen rivals
                (k + 1)
              ∧ minBudgetForCount f seen rivals
                (k + 1) ≤ b + d) := by
  constructor
  · intro heq k hk ⟨hlo, hhi⟩
    have h1 : k + 1 ≤ (optimalAdmit f seen rivals
        (b + d)).length :=
      (le_optimalAdmit_length_iff_minBudget_le
        f seen rivals (k := k + 1) (by omega)
        (b + d)).mpr hhi
    have h2 : minBudgetForCount f seen rivals (k + 1)
        ≤ b :=
      (le_optimalAdmit_length_iff_minBudget_le
        f seen rivals (k := k + 1) (by omega) b).mp
        (by omega)
    omega
  · intro hnone
    have hmono : (optimalAdmit f seen rivals b).length
        ≤ (optimalAdmit f seen rivals (b + d)).length :=
      optimalAdmit_length_mono_budget f seen rivals
        (by omega)
    by_cases heq : (optimalAdmit f seen rivals
        (b + d)).length
        = (optimalAdmit f seen rivals b).length
    · exact heq
    · exfalso
      have hlt : (optimalAdmit f seen rivals b).length
          < (optimalAdmit f seen rivals
              (b + d)).length := by omega
      have hk : (optimalAdmit f seen rivals b).length
          < rivals.length :=
        Nat.lt_of_lt_of_le hlt
          (optimalAdmit_length_le f seen rivals _)
      have hhi : minBudgetForCount f seen rivals
            ((optimalAdmit f seen rivals b).length + 1)
          ≤ b + d :=
        (le_optimalAdmit_length_iff_minBudget_le
          f seen rivals
          (k := (optimalAdmit f seen rivals b).length
            + 1) (by omega) (b + d)).mp (by omega)
      have hlo : b < minBudgetForCount f seen rivals
            ((optimalAdmit f seen rivals b).length
              + 1) := by
        by_cases hlt : b < minBudgetForCount f seen
            rivals
            ((optimalAdmit f seen rivals b).length + 1)
        · exact hlt
        · have hle' : minBudgetForCount f seen rivals
                ((optimalAdmit f seen rivals b).length
                  + 1) ≤ b := by omega
          have := (le_optimalAdmit_length_iff_minBudget_le
            f seen rivals
            (k := (optimalAdmit f seen rivals b).length
              + 1) (by omega) b).mpr hle'
          omega
      exact hnone _ hk ⟨hlo, hhi⟩

/-- The count is constant on a whole plateau: if no
    minimum lies in `(b, b + d]`, every intermediate
    budget admits exactly as many as budget `b`. -/
theorem length_eq_of_no_min_in_interval
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {b d : Nat}
    (hnone : ∀ k : Nat, k < rivals.length
      → ¬ (b < minBudgetForCount f seen rivals (k + 1)
          ∧ minBudgetForCount f seen rivals (k + 1)
            ≤ b + d))
    {d' : Nat} (hd' : d' ≤ d) :
    (optimalAdmit f seen rivals (b + d')).length
      = (optimalAdmit f seen rivals b).length := by
  apply (length_eq_iff_no_min_in_interval
    f seen rivals b d').mpr
  intro k hk ⟨hlo, hhi⟩
  exact hnone k hk ⟨hlo, by omega⟩

/-- Every step is either productive or idle. -/
theorem productive_add_idle
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (B : Nat) :
    productiveCount f seen rivals B
        + idleCount f seen rivals B
      = B := by
  induction B with
  | zero => rfl
  | succ B ih =>
      show (productiveCount f seen rivals B
            + (if jumpAt f seen rivals B = 0
                then 0 else 1))
          + (idleCount f seen rivals B
            + (if jumpAt f seen rivals B = 0
                then 1 else 0))
        = B + 1
      by_cases hz : jumpAt f seen rivals B = 0
        <;> simp [hz] <;> omega

/-- Productive steps never exceed the total jump:
    each one contributes at least one admission. -/
theorem productive_le_jumpSum
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (B : Nat) :
    productiveCount f seen rivals B
      ≤ jumpSum f seen rivals B := by
  induction B with
  | zero => exact Nat.zero_le _
  | succ B ih =>
      show productiveCount f seen rivals B
            + (if jumpAt f seen rivals B = 0
                then 0 else 1)
          ≤ jumpSum f seen rivals B
            + jumpAt f seen rivals B
      by_cases hz : jumpAt f seen rivals B = 0
        <;> simp [hz] <;> omega

/-- However large the budget, at most
    `rivals.length` single-unit steps ever admit
    anyone: every other step is idle. -/
theorem productive_le_rivals_length
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (B : Nat) :
    productiveCount f seen rivals B
      ≤ rivals.length := by
  have h1 := productive_le_jumpSum f seen rivals B
  have h2 := jumpSum_add_length_zero f seen rivals B
  have h3 := optimalAdmit_length_le f seen rivals B
  omega

/-- If no step is productive, the total jump is
    zero. -/
theorem jumpSum_eq_zero_of_productive_eq_zero
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (B : Nat) :
    productiveCount f seen rivals B = 0
      → jumpSum f seen rivals B = 0 := by
  induction B with
  | zero => intro _; rfl
  | succ B ih =>
      intro hprod
      have hprod' : productiveCount f seen rivals B
            + (if jumpAt f seen rivals B = 0
                then 0 else 1)
          = 0 := hprod
      have hjump : jumpAt f seen rivals B = 0 := by
        by_cases hne : jumpAt f seen rivals B = 0
        · exact hne
        · rw [if_neg hne] at hprod'
          omega
      have hprev : productiveCount f seen rivals B
          = 0 := by
        rw [if_pos hjump] at hprod'
        omega
      show jumpSum f seen rivals B
          + jumpAt f seen rivals B = 0
      rw [ih hprev, hjump]

/-- No productive step among the first `B` iff the
    admitted count never moved from budget 0. -/
theorem productive_eq_zero_iff_length_eq
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (B : Nat) :
    productiveCount f seen rivals B = 0
      ↔ (optimalAdmit f seen rivals B).length
          = (optimalAdmit f seen rivals 0).length := by
  constructor
  · intro hprod
    have h := jumpSum_add_length_zero f seen rivals B
    rw [jumpSum_eq_zero_of_productive_eq_zero
      f seen rivals B hprod] at h
    omega
  · intro heq
    have h := jumpSum_add_length_zero f seen rivals B
    have hle := productive_le_jumpSum f seen rivals B
    omega

/-- A plateau below full admission always ends: if
    fewer than all rivals are admitted at budget
    `b`, some step from `b` up to the marginal total
    is productive. There is no permanent stall short
    of admitting everyone. -/
theorem exists_productive_of_length_lt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {b : Nat}
    (hb : (optimalAdmit f seen rivals b).length
      < rivals.length) :
    ∃ budget : Nat, b ≤ budget
      ∧ budget < marginalTotal f seen rivals
      ∧ 0 < jumpAt f seen rivals budget := by
  have hmgt : b < minBudgetForCount f seen rivals
      ((optimalAdmit f seen rivals b).length + 1) := by
    by_cases hlt : b < minBudgetForCount f seen rivals
        ((optimalAdmit f seen rivals b).length + 1)
    · exact hlt
    · have hle' : minBudgetForCount f seen rivals
            ((optimalAdmit f seen rivals b).length + 1)
          ≤ b := by omega
      have := (le_optimalAdmit_length_iff_minBudget_le
        f seen rivals
        (k := (optimalAdmit f seen rivals b).length + 1)
        (by omega) b).mpr hle'
      omega
  have hmle : minBudgetForCount f seen rivals
        ((optimalAdmit f seen rivals b).length + 1)
      ≤ marginalTotal f seen rivals :=
    minBudgetForCount_le_total f seen rivals (by omega)
  refine ⟨minBudgetForCount f seen rivals
      ((optimalAdmit f seen rivals b).length + 1) - 1,
    by omega, by omega, ?_⟩
  apply (jumpAt_pos_iff f seen rivals _).mpr
  exact ⟨(optimalAdmit f seen rivals b).length, hb,
    by omega⟩

/-- Concretely: the party-1 replay list admits both
    rivals at budget 0, so its first three steps are
    all idle and none productive, the count at
    budget 3 is still 2, and the multi-core stays at
    least 1. -/
theorem party_plateau_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ productiveCount [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 3 = 0
      ∧ idleCount [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 3 = 3
      ∧ (optimalAdmit [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 3).length = 2
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, hlen0, _, hjumpSum,
    hcore⟩ := party_frontier_jump_concrete
  have hprod : productiveCount [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 3 = 0 := by
    have hle := productive_le_jumpSum
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 3
    omega
  have hidle : idleCount [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 3 = 3 := by
    have h := productive_add_idle
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 3
    omega
  have hlen3 : (optimalAdmit [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 3).length = 2 := by
    have h := (productive_eq_zero_iff_length_eq
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 3).mp
      hprod
    omega
  exact ⟨p, hp, hverdict, hprod, hidle, hlen3, hcore⟩

#print axioms length_eq_iff_no_min_in_interval
#print axioms length_eq_of_no_min_in_interval
#print axioms productive_add_idle
#print axioms productive_le_jumpSum
#print axioms productive_le_rivals_length
#print axioms jumpSum_eq_zero_of_productive_eq_zero
#print axioms productive_eq_zero_iff_length_eq
#print axioms exists_productive_of_length_lt
#print axioms party_plateau_concrete
