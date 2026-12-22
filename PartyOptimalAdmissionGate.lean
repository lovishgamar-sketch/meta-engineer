import PartySkipAdmissionGate

/-! Phase 178: Party optimal-admission gate —
the exact ceiling every admission rule is
measured against.

Phase 177's skip admission never admits fewer
rivals than greedy prefix admission, but it was
explicitly not claimed to maximise the admitted
count over all subsets. This phase closes that
gap with a computable optimum: `optimalAdmit`
compares, at each rival, skipping it against
taking it (paying its marginal price) and keeps
the longer affordable continuation. The headline
(`optimalAdmit_length_max`) is that no affordable
sublist of the rival sequence admits more rivals
than `optimalAdmit`, so its length is the exact
maximum, not a heuristic score. Consequently
skip and greedy admission are both bounded by it
(`skipAdmit_length_le_optimalAdmit`,
`greedyAdmit_length_le_optimalAdmit`), and
`admissionGap` measures exactly how many rivals
skip admission leaves on the table
(`skipAdmit_add_admissionGap`), with gap zero
iff skip admission already attains the optimum
length (`admissionGap_eq_zero_iff`). Optimal
admission itself never overspends
(`optimalAdmit_affordable`), invents or reorders
nothing (`optimalAdmit_sublist`), admits the
whole sequence when everything fits
(`optimalAdmit_eq_whole_of_affordable`), and a
bigger budget never lowers the optimum
(`optimalAdmit_length_mono_budget`). Quorum
survival for the optimal set needs only the
budget margin
(`cleanCoreAll_quorum_of_optimalAdmit`).
Concretely (`party_optimal_admission_concrete`)
optimal admission on the party-1 replay list at
budget 0 admits the whole list and keeps a
multi-core of at least 1.

Honest scope: optimality is over sublists of
the listed rivals, in the given order, under
the marginal-total price against the listed
seen set — it is a ceiling for this admission
problem, not a claim that skip or greedy
admission attains it, and the exponential
take/skip comparison is a specification-grade
benchmark ceiling, not a claimed efficient
algorithm. Off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent. Real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-177 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- Computable optimal admission: at each rival,
    compare skipping it with taking it (when its
    marginal price fits, deducting the price and
    adding it to `seen`) and keep the longer
    continuation, preferring to take on a tie. -/
def optimalAdmit
    (f : List QuorumPresentation)
    (seen : List (List QuorumPresentation)) :
    List (List QuorumPresentation) → Nat →
      List (List QuorumPresentation)
  | [], _ => []
  | h :: rest, budget =>
      if marginalTotal f seen [h] ≤ budget then
        if (optimalAdmit f seen rest budget).length
            ≤ (h :: optimalAdmit f (seen ++ [h]) rest
                (budget
                  - marginalTotal f seen [h])).length
        then h :: optimalAdmit f (seen ++ [h]) rest
              (budget - marginalTotal f seen [h])
        else optimalAdmit f seen rest budget
      else optimalAdmit f seen rest budget

/-- The optimally admitted rivals are a sublist
    of the rival sequence: nothing invented,
    nothing reordered. -/
theorem optimalAdmit_sublist
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    List.Sublist (optimalAdmit f seen rivals budget)
      rivals := by
  induction rivals generalizing seen budget with
  | nil => exact List.Sublist.slnil
  | cons h rest ih =>
      by_cases hp : marginalTotal f seen [h]
          ≤ budget
      · by_cases hcmp :
            (optimalAdmit f seen rest budget).length
              ≤ (optimalAdmit f (seen ++ [h]) rest
                  (budget
                    - marginalTotal f seen [h])).length
                + 1
        · have hopt :
              optimalAdmit f seen (h :: rest) budget
                = h :: optimalAdmit f (seen ++ [h])
                    rest
                    (budget
                      - marginalTotal f seen [h]) := by
            simp [optimalAdmit, hp, hcmp]
          rw [hopt]
          exact List.Sublist.cons_cons h
            (ih (seen ++ [h])
              (budget - marginalTotal f seen [h]))
        · have hopt :
              optimalAdmit f seen (h :: rest) budget
                = optimalAdmit f seen rest budget := by
            simp [optimalAdmit, hp, hcmp]
          rw [hopt]
          exact List.Sublist.cons h (ih seen budget)
      · have hopt :
            optimalAdmit f seen (h :: rest) budget
              = optimalAdmit f seen rest budget := by
          simp [optimalAdmit, hp]
        rw [hopt]
        exact List.Sublist.cons h (ih seen budget)

/-- Optimal admission never overspends: the
    admitted rivals' marginal total fits the
    budget. -/
theorem optimalAdmit_affordable
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    affordableSequence f seen
      (optimalAdmit f seen rivals budget) budget := by
  induction rivals generalizing seen budget with
  | nil => exact affordable_nil f seen budget
  | cons h rest ih =>
      by_cases hp : marginalTotal f seen [h]
          ≤ budget
      · by_cases hcmp :
            (optimalAdmit f seen rest budget).length
              ≤ (optimalAdmit f (seen ++ [h]) rest
                  (budget
                    - marginalTotal f seen [h])).length
                + 1
        · have hopt :
              optimalAdmit f seen (h :: rest) budget
                = h :: optimalAdmit f (seen ++ [h])
                    rest
                    (budget
                      - marginalTotal f seen [h]) := by
            simp [optimalAdmit, hp, hcmp]
          rw [hopt]
          have hrest := ih (seen := seen ++ [h])
            (budget := budget
              - marginalTotal f seen [h])
          unfold affordableSequence at hrest ⊢
          rw [marginalTotal_head_add]
          omega
        · have hopt :
              optimalAdmit f seen (h :: rest) budget
                = optimalAdmit f seen rest budget := by
            simp [optimalAdmit, hp, hcmp]
          rw [hopt]
          exact ih seen budget
      · have hopt :
            optimalAdmit f seen (h :: rest) budget
              = optimalAdmit f seen rest budget := by
          simp [optimalAdmit, hp]
        rw [hopt]
        exact ih seen budget

/-- Headline: no affordable sublist of the rival
    sequence admits more rivals than optimal
    admission. Its length is the exact maximum
    over all affordable sublists, so it is the
    ceiling every other admission rule is
    measured against. -/
theorem optimalAdmit_length_max
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    ∀ b : List (List QuorumPresentation),
      List.Sublist b rivals →
      affordableSequence f seen b budget →
      b.length
        ≤ (optimalAdmit f seen rivals budget).length := by
  induction rivals generalizing seen budget with
  | nil =>
      intro b hb _
      cases hb
      simp [optimalAdmit]
  | cons h rest ih =>
      intro b hb haff
      by_cases hp : marginalTotal f seen [h]
          ≤ budget
      · by_cases hcmp :
            (optimalAdmit f seen rest budget).length
              ≤ (optimalAdmit f (seen ++ [h]) rest
                  (budget
                    - marginalTotal f seen [h])).length
                + 1
        · have hopt :
              optimalAdmit f seen (h :: rest) budget
                = h :: optimalAdmit f (seen ++ [h])
                    rest
                    (budget
                      - marginalTotal f seen [h]) := by
            simp [optimalAdmit, hp, hcmp]
          rw [hopt]
          cases hb with
          | cons a hb' =>
              have hle := ih seen budget b hb' haff
              simp only [List.length_cons] at hcmp ⊢
              omega
          | cons_cons a hb' =>
              rename_i b'
              have haff' :
                  affordableSequence f (seen ++ [h]) b'
                    (budget
                      - marginalTotal f seen [h]) := by
                unfold affordableSequence at haff ⊢
                rw [marginalTotal_head_add] at haff
                omega
              have hle := ih (seen ++ [h])
                (budget - marginalTotal f seen [h])
                b' hb' haff'
              simp only [List.length_cons]
              omega
        · have hopt :
              optimalAdmit f seen (h :: rest) budget
                = optimalAdmit f seen rest budget := by
            simp [optimalAdmit, hp, hcmp]
          rw [hopt]
          cases hb with
          | cons a hb' =>
              exact ih seen budget b hb' haff
          | cons_cons a hb' =>
              rename_i b'
              have haff' :
                  affordableSequence f (seen ++ [h]) b'
                    (budget
                      - marginalTotal f seen [h]) := by
                unfold affordableSequence at haff ⊢
                rw [marginalTotal_head_add] at haff
                omega
              have hle := ih (seen ++ [h])
                (budget - marginalTotal f seen [h])
                b' hb' haff'
              simp only [List.length_cons] at hcmp ⊢
              omega
      · have hopt :
            optimalAdmit f seen (h :: rest) budget
              = optimalAdmit f seen rest budget := by
          simp [optimalAdmit, hp]
        rw [hopt]
        cases hb with
        | cons a hb' =>
            exact ih seen budget b hb' haff
        | cons_cons a hb' =>
            rename_i b'
            unfold affordableSequence at haff
            rw [marginalTotal_head_add] at haff
            omega

/-- Skip admission never beats the optimum: its
    admitted count is at most the optimal count
    at the same seen set and budget. -/
theorem skipAdmit_length_le_optimalAdmit
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    (skipAdmit f seen rivals budget).length
      ≤ (optimalAdmit f seen rivals budget).length :=
  optimalAdmit_length_max f seen rivals budget
    (skipAdmit f seen rivals budget)
    (skipAdmit_sublist f seen rivals budget)
    (skipAdmit_affordable f seen rivals budget)

/-- Greedy prefix admission never beats the
    optimum either, via skip admission. -/
theorem greedyAdmit_length_le_optimalAdmit
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    (greedyAdmit f seen rivals budget).length
      ≤ (optimalAdmit f seen rivals budget).length :=
  Nat.le_trans
    (greedyAdmit_length_le_skipAdmit f seen rivals
      budget)
    (skipAdmit_length_le_optimalAdmit f seen rivals
      budget)

/-- How many more rivals the optimum admits than
    skip admission at the same seen set and
    budget: the exact optimality gap of the
    Phase 177 rule. -/
def admissionGap
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) : Nat :=
  (optimalAdmit f seen rivals budget).length
    - (skipAdmit f seen rivals budget).length

/-- Skip admission plus its gap is exactly the
    optimum: the gap accounts for every rival
    skip admission leaves on the table, no more
    and no less. -/
theorem skipAdmit_add_admissionGap
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    (skipAdmit f seen rivals budget).length
        + admissionGap f seen rivals budget
      = (optimalAdmit f seen rivals budget).length := by
  unfold admissionGap
  have hle := skipAdmit_length_le_optimalAdmit f seen
    rivals budget
  omega

/-- The gap is zero exactly when skip admission
    already attains the optimum length. -/
theorem admissionGap_eq_zero_iff
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    admissionGap f seen rivals budget = 0
      ↔ (skipAdmit f seen rivals budget).length
        = (optimalAdmit f seen rivals budget).length := by
  unfold admissionGap
  have hle := skipAdmit_length_le_optimalAdmit f seen
    rivals budget
  omega

/-- Optimal admission admits no more rivals than
    there are. -/
theorem optimalAdmit_length_le
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    (optimalAdmit f seen rivals budget).length
      ≤ rivals.length :=
  (optimalAdmit_sublist f seen rivals
    budget).length_le

/-- When the whole sequence fits, optimal
    admission admits all of it. -/
theorem optimalAdmit_eq_whole_of_affordable
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat)
    (haff : affordableSequence f seen rivals
      budget) :
    optimalAdmit f seen rivals budget = rivals := by
  apply List.Sublist.eq_of_length
    (optimalAdmit_sublist f seen rivals budget)
  exact Nat.le_antisymm
    (optimalAdmit_length_le f seen rivals budget)
    (optimalAdmit_length_max f seen rivals budget
      rivals (List.Sublist.refl rivals) haff)

/-- A bigger budget never lowers the optimum:
    everything affordable at the smaller budget
    is a candidate at the bigger one. -/
theorem optimalAdmit_length_mono_budget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget budget' : Nat}
    (hle : budget ≤ budget') :
    (optimalAdmit f seen rivals budget).length
      ≤ (optimalAdmit f seen rivals budget').length :=
  optimalAdmit_length_max f seen rivals budget'
    (optimalAdmit f seen rivals budget)
    (optimalAdmit_sublist f seen rivals budget)
    (affordable_mono_budget hle
      (optimalAdmit_affordable f seen rivals budget))

/-- Quorum survival for the optimally admitted
    set needs only the budget margin. -/
theorem cleanCoreAll_quorum_of_optimalAdmit
    {k budget : Nat} {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    (hmargin : k
        + (unionEquivocatorIds f seen).length
        + budget
      ≤ distinctParties f) :
    k ≤ (cleanCoreAllIds f
      (seen ++ optimalAdmit f seen rivals
        budget)).length :=
  cleanCoreAll_quorum_of_affordable
    (optimalAdmit_affordable f seen rivals budget)
    hmargin

/-- Concretely: optimal admission on the party-1
    replay list at budget 0 admits the whole
    list, its gap over skip admission is zero,
    and it keeps a multi-core of at least 1. -/
theorem party_optimal_admission_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ optimalAdmit [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 0
        = [[p, p], [p, p]]
      ∧ admissionGap [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 0 = 0
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, haff, hcore⟩ :=
    party_budget_sequence_concrete
  refine ⟨p, hp, hverdict,
    optimalAdmit_eq_whole_of_affordable [p, p]
      [[p, p], [p, p]] [[p, p], [p, p]] 0 haff,
    ?_, hcore⟩
  rw [admissionGap_eq_zero_iff,
    skipAdmit_eq_whole_of_affordable [p, p]
      [[p, p], [p, p]] [[p, p], [p, p]] 0 haff,
    optimalAdmit_eq_whole_of_affordable [p, p]
      [[p, p], [p, p]] [[p, p], [p, p]] 0 haff]

#print axioms optimalAdmit_sublist
#print axioms optimalAdmit_affordable
#print axioms optimalAdmit_length_max
#print axioms skipAdmit_length_le_optimalAdmit
#print axioms greedyAdmit_length_le_optimalAdmit
#print axioms skipAdmit_add_admissionGap
#print axioms admissionGap_eq_zero_iff
#print axioms optimalAdmit_length_le
#print axioms optimalAdmit_eq_whole_of_affordable
#print axioms optimalAdmit_length_mono_budget
#print axioms cleanCoreAll_quorum_of_optimalAdmit
#print axioms party_optimal_admission_concrete
