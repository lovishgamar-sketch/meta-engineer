import PartyPlateauGate

/-! Phase 186: Party wait gate — the exact extra
budget that must be waited out before the next
rival is admitted.

Phase 185 characterised plateaus. This phase names
their remaining length: `waitToNext f seen rivals b`
is how much more budget, beyond `b`, is needed
before the admitted count moves again (0 once
everyone is already admitted). Below full
admission the wait is positive
(`waitToNext_pos_of_length_lt`), it lands exactly
on the next count's minimum budget
(`budget_add_waitToNext`), every shorter extra
budget admits nobody new
(`length_add_eq_of_lt_wait`), and the wait itself
admits at least one more
(`succ_length_le_length_add_wait`). Hence the
headline least-wait law: the count grows after
extra budget `d` iff `d` is at least the wait
(`lt_length_add_iff_wait_le`) — the wait is the
exact, minimal price of the next admission, with
no slack. A wait of one is exactly a productive
next step (`wait_eq_one_iff_jump_pos`), the wait
never exceeds the remaining marginal total
(`wait_le_total_sub`), zero wait is exactly full
admission (`waitToNext_eq_zero_iff_length_eq`),
and full admission is permanent
(`length_add_eq_full_of_length_eq`).
Concretely (`party_wait_concrete`) the party-1
replay list is already full at budget 3, so its
wait is 0 and it still admits exactly 2 at
budget 8, keeping a multi-core of at least 1.

Honest scope: waits are over budgets for the
listed rivals in the given order under the
marginal-total price against the listed seen
set — exact waiting behaviour of this admission
problem, not a claim that an efficient rule finds
the cheapest set, and not a claim about wall-clock
or token waiting time. Off-record or
unlisted-family equivocation is not priced here,
ids can be shared or multiplied, and no real
stake is slashed or spent. Real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-185 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made.
-/

/-- The exact extra budget beyond `budget` needed
    before the admitted count moves again; 0 once
    every rival is already admitted. -/
def waitToNext
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) : Nat :=
  if (optimalAdmit f seen rivals budget).length
        < rivals.length then
    minBudgetForCount f seen rivals
        ((optimalAdmit f seen rivals budget).length
          + 1)
      - budget
  else 0

/-- Below full admission, the next count's minimum
    budget is still strictly ahead: the current
    budget has not reached it. -/
theorem budget_lt_minBudget_succ_length
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    budget < minBudgetForCount f seen rivals
      ((optimalAdmit f seen rivals budget).length
        + 1) := by
  by_cases hlt : budget
      < minBudgetForCount f seen rivals
        ((optimalAdmit f seen rivals budget).length
          + 1)
  · exact hlt
  · have hle : minBudgetForCount f seen rivals
          ((optimalAdmit f seen rivals budget).length
            + 1)
        ≤ budget := by omega
    have := (le_optimalAdmit_length_iff_minBudget_le
      f seen rivals
      (k := (optimalAdmit f seen rivals
        budget).length + 1) (by omega) budget).mpr hle
    omega

/-- Below full admission the wait is positive:
    some extra budget is always needed for the
    next admission. -/
theorem waitToNext_pos_of_length_lt
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    0 < waitToNext f seen rivals budget := by
  unfold waitToNext
  simp only [hb, ↓reduceIte]
  have h := budget_lt_minBudget_succ_length
    f seen rivals hb
  omega

/-- Zero wait is exactly full admission: nobody
    left to wait for iff everybody is in. -/
theorem waitToNext_eq_zero_iff_length_eq
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    waitToNext f seen rivals budget = 0
      ↔ (optimalAdmit f seen rivals budget).length
          = rivals.length := by
  constructor
  · intro hwait
    by_cases hb : (optimalAdmit f seen rivals
        budget).length < rivals.length
    · have hpos := waitToNext_pos_of_length_lt
        f seen rivals hb
      omega
    · have hle := optimalAdmit_length_le
        f seen rivals budget
      omega
  · intro hfull
    unfold waitToNext
    simp only [show ¬ (optimalAdmit f seen rivals budget).length < rivals.length by omega, ↓reduceIte]

/-- No slack in the wait: the current budget plus
    the wait is exactly the next count's minimum
    budget. -/
theorem budget_add_waitToNext
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    budget + waitToNext f seen rivals budget
      = minBudgetForCount f seen rivals
          ((optimalAdmit f seen rivals budget).length
            + 1) := by
  unfold waitToNext
  simp only [hb, ↓reduceIte]
  have h := budget_lt_minBudget_succ_length
    f seen rivals hb
  omega

/-- Every extra budget shorter than the wait
    admits nobody new: the plateau lasts exactly
    until the wait is paid. -/
theorem length_add_eq_of_lt_wait
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget d : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length)
    (hd : d < waitToNext f seen rivals budget) :
    (optimalAdmit f seen rivals (budget + d)).length
      = (optimalAdmit f seen rivals budget).length := by
  have hmono : (optimalAdmit f seen rivals
        budget).length
      ≤ (optimalAdmit f seen rivals
          (budget + d)).length :=
    optimalAdmit_length_mono_budget f seen rivals
      (by omega)
  have hland := budget_add_waitToNext
    f seen rivals hb
  by_cases heq : (optimalAdmit f seen rivals
        (budget + d)).length
      = (optimalAdmit f seen rivals budget).length
  · exact heq
  · exfalso
    have hsucc : (optimalAdmit f seen rivals
          budget).length + 1
        ≤ (optimalAdmit f seen rivals
            (budget + d)).length := by omega
    have hmin := (le_optimalAdmit_length_iff_minBudget_le
      f seen rivals
      (k := (optimalAdmit f seen rivals
        budget).length + 1) (by omega)
      (budget + d)).mp hsucc
    omega

/-- Paying the full wait admits at least one more
    rival. -/
theorem succ_length_le_length_add_wait
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    (optimalAdmit f seen rivals budget).length + 1
      ≤ (optimalAdmit f seen rivals
          (budget + waitToNext f seen rivals
            budget)).length := by
  rw [budget_add_waitToNext f seen rivals hb]
  exact (le_optimalAdmit_length_iff_minBudget_le
    f seen rivals
    (k := (optimalAdmit f seen rivals
      budget).length + 1) (by omega) _).mpr
    (Nat.le_refl _)

/-- Headline least-wait law: the admitted count
    grows after extra budget `d` iff `d` is at
    least the wait. The wait is the exact minimal
    price of the next admission. -/
theorem lt_length_add_iff_wait_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget d : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    (optimalAdmit f seen rivals budget).length
        < (optimalAdmit f seen rivals
            (budget + d)).length
      ↔ waitToNext f seen rivals budget ≤ d := by
  constructor
  · intro hgrow
    by_cases hle : waitToNext f seen rivals budget
        ≤ d
    · exact hle
    · have heq : (optimalAdmit f seen rivals
            (budget + d)).length
          = (optimalAdmit f seen rivals
              budget).length :=
        length_add_eq_of_lt_wait
          f seen rivals hb (by omega)
      omega
  · intro hle
    have hsucc := succ_length_le_length_add_wait
      f seen rivals hb
    have hmono : (optimalAdmit f seen rivals
          (budget + waitToNext f seen rivals
            budget)).length
        ≤ (optimalAdmit f seen rivals
            (budget + d)).length :=
      optimalAdmit_length_mono_budget f seen rivals
        (by omega)
    omega

/-- A wait of exactly one is exactly a productive
    next budget step. -/
theorem wait_eq_one_iff_jump_pos
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    waitToNext f seen rivals budget = 1
      ↔ 0 < jumpAt f seen rivals budget := by
  constructor
  · intro hwait
    have hsucc := succ_length_le_length_add_wait
      f seen rivals hb
    rw [hwait] at hsucc
    have h := length_add_jumpAt f seen rivals budget
    omega
  · intro hjump
    have h := length_add_jumpAt f seen rivals budget
    have hgrow : (optimalAdmit f seen rivals
          budget).length
        < (optimalAdmit f seen rivals
            (budget + 1)).length := by omega
    have hle := (lt_length_add_iff_wait_le
      f seen rivals hb (d := 1)).mp hgrow
    have hpos := waitToNext_pos_of_length_lt
      f seen rivals hb
    omega

/-- The wait never exceeds the marginal total
    still unspent: the next admission always
    arrives by the time everyone is affordable. -/
theorem wait_le_total_sub
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hb : (optimalAdmit f seen rivals budget).length
      < rivals.length) :
    waitToNext f seen rivals budget
      ≤ marginalTotal f seen rivals - budget := by
  have hland := budget_add_waitToNext
    f seen rivals hb
  have htotal : minBudgetForCount f seen rivals
        ((optimalAdmit f seen rivals budget).length
          + 1)
      ≤ marginalTotal f seen rivals :=
    minBudgetForCount_le_total f seen rivals
      (by omega)
  omega

/-- Full admission is permanent: once everyone is
    in, every larger budget still admits exactly
    everyone. -/
theorem length_add_eq_full_of_length_eq
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget : Nat}
    (hfull : (optimalAdmit f seen rivals
        budget).length = rivals.length)
    (d : Nat) :
    (optimalAdmit f seen rivals (budget + d)).length
      = rivals.length := by
  have hmono : (optimalAdmit f seen rivals
        budget).length
      ≤ (optimalAdmit f seen rivals
          (budget + d)).length :=
    optimalAdmit_length_mono_budget f seen rivals
      (by omega)
  have hle := optimalAdmit_length_le
    f seen rivals (budget + d)
  omega

/-- Concretely: the party-1 replay list is already
    full at budget 3, so its wait there is 0, it
    still admits exactly 2 at budget 8, and the
    multi-core stays at least 1. -/
theorem party_wait_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ waitToNext [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 3 = 0
      ∧ (optimalAdmit [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 8).length = 2
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, _, _, hlen3, hcore⟩ :=
    party_plateau_concrete
  have hwait : waitToNext [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 3 = 0 :=
    (waitToNext_eq_zero_iff_length_eq
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]] 3).mpr
      hlen3
  have hlen8 : (optimalAdmit [p, p] [[p, p], [p, p]]
        [[p, p], [p, p]] 8).length = 2 := by
    have h := length_add_eq_full_of_length_eq
      [p, p] [[p, p], [p, p]] [[p, p], [p, p]]
      hlen3 5
    simpa using h
  exact ⟨p, hp, hverdict, hwait, hlen8, hcore⟩

#print axioms budget_lt_minBudget_succ_length
#print axioms waitToNext_pos_of_length_lt
#print axioms waitToNext_eq_zero_iff_length_eq
#print axioms budget_add_waitToNext
#print axioms length_add_eq_of_lt_wait
#print axioms succ_length_le_length_add_wait
#print axioms lt_length_add_iff_wait_le
#print axioms wait_eq_one_iff_jump_pos
#print axioms wait_le_total_sub
#print axioms length_add_eq_full_of_length_eq
#print axioms party_wait_concrete
