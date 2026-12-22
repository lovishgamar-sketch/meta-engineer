import PartyMaximalPrefixGate

/-! Phase 176: Party greedy-admission gate —
the maximal prefix is unique and computable.

Phase 175 proved a maximal affordable prefix
exists, but existence alone leaves two gaps: two
different maximal prefixes could in principle
admit different rivals, and no procedure was
given that computes the admitted prefix. This
phase closes both. `greedyAdmit` is the obvious
computable procedure — admit the head rival iff
its marginal price fits the remaining budget,
then recurse on the rest with the price deducted
— and it is proved maximal
(`greedyAdmit_is_maximal`). Every maximal
prefix is the longest affordable prefix
(`maximal_prefix_length_max`), hence maximal
prefixes are unique (`maximal_prefix_unique`)
and every one of them equals what the greedy
procedure computes
(`maximal_prefix_eq_greedyAdmit`). So the gate's
admission decision is deterministic: there is
exactly one maximal admitted set for a given
rival order and budget, and a program computes
it. The admitted prefix is affordable
(`greedyAdmit_affordable`), is the whole
sequence when everything fits
(`greedyAdmit_eq_whole_of_affordable`), and a
bigger budget never admits fewer rivals
(`greedyAdmit_length_mono_budget`).
Concretely (`party_greedy_admission_concrete`)
greedy admission on the party-1 replay list at
budget 0 admits the whole list and keeps a
multi-core of at least 1.

Honest scope: uniqueness and greediness are
with respect to the given rival order and the
listed rivals only — a different order could
admit a different set, and greedy-by-order is
not claimed to maximise the admitted count over
all subsets. Off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent. Real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries,
complete lodged lists, collision-resistant
hashes, a real frontier baseline, and all
Phase 130-175 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold. The
v1 proposer is still synthetic, not a frontier
LLM, and no lower-cost or superiority claim
is made.
-/

/-- The price of a head rival splits off the
    marginal total of the whole sequence. -/
theorem marginalTotal_head_add
    (f : List QuorumPresentation)
    (seen : List (List QuorumPresentation))
    (h : List QuorumPresentation)
    (rest : List (List QuorumPresentation)) :
    marginalTotal f seen (h :: rest)
      = marginalTotal f seen [h]
        + marginalTotal f (seen ++ [h]) rest := by
  rw [marginalTotal_cons, marginalTotal_cons,
    marginalTotal_nil]
  omega

/-- Computable greedy admission: admit the head
    rival iff its marginal price fits the
    remaining budget, deduct the price, and
    recurse; stop at the first rival that does
    not fit. -/
def greedyAdmit
    (f : List QuorumPresentation)
    (seen : List (List QuorumPresentation)) :
    List (List QuorumPresentation) → Nat →
      List (List QuorumPresentation)
  | [], _ => []
  | h :: rest, budget =>
      if marginalTotal f seen [h] ≤ budget then
        h :: greedyAdmit f (seen ++ [h]) rest
          (budget - marginalTotal f seen [h])
      else []

/-- Headline: greedy admission computes a
    maximal affordable prefix — it admits in
    order exactly up to the budget boundary. -/
theorem greedyAdmit_is_maximal
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    MaximalAffordablePrefix f seen rivals budget
      (greedyAdmit f seen rivals budget) := by
  induction rivals generalizing seen budget with
  | nil =>
      exact ⟨[], rfl, affordable_nil f seen budget,
        fun _ _ hb => by simp at hb⟩
  | cons h rest ih =>
      by_cases hh : marginalTotal f seen [h]
          ≤ budget
      · have hgreedy :
            greedyAdmit f seen (h :: rest) budget
              = h :: greedyAdmit f (seen ++ [h])
                  rest
                  (budget
                    - marginalTotal f seen [h]) := by
          simp [greedyAdmit, hh]
        obtain ⟨b, hsplit, haff, hnext⟩ :=
          ih (seen := seen ++ [h])
            (budget := budget
              - marginalTotal f seen [h])
        rw [hgreedy]
        refine ⟨b, ?_, ?_, ?_⟩
        · exact congrArg (fun l => h :: l) hsplit
        · unfold affordableSequence at haff ⊢
          rw [marginalTotal_head_add]
          omega
        · intro x t hb hcontra
          apply hnext x t hb
          unfold affordableSequence at hcontra ⊢
          have hdecomp :
              (h :: greedyAdmit f (seen ++ [h]) rest
                  (budget
                    - marginalTotal f seen [h]))
                ++ [x]
              = h :: (greedyAdmit f (seen ++ [h])
                  rest
                  (budget
                    - marginalTotal f seen [h])
                  ++ [x]) := rfl
          rw [hdecomp, marginalTotal_head_add]
            at hcontra
          omega
      · have hgreedy :
            greedyAdmit f seen (h :: rest) budget
              = [] := by
          simp [greedyAdmit, hh]
        rw [hgreedy]
        refine ⟨h :: rest, rfl,
          affordable_nil f seen budget, ?_⟩
        intro x t hb hcontra
        simp only [List.cons.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact hh hcontra

/-- A strictly longer prefix of the same list
    extends the shorter one by at least one
    element. -/
theorem prefix_extend_of_length_lt :
    ∀ {a c b d : List (List QuorumPresentation)},
      a ++ b = c ++ d → a.length < c.length →
      ∃ x t, c = a ++ x :: t := by
  intro a
  induction a with
  | nil =>
      intro c b d _ hlt
      cases c with
      | nil => simp at hlt
      | cons x t => exact ⟨x, t, rfl⟩
  | cons y a ih =>
      intro c b d h hlt
      cases c with
      | nil => simp at hlt
      | cons x c' =>
          simp only [List.cons_append,
            List.cons.injEq] at h
          obtain ⟨rfl, h'⟩ := h
          simp only [List.length_cons] at hlt
          obtain ⟨x', t, ht⟩ := ih h' (by omega)
          exact ⟨x', t, by rw [ht]; rfl⟩

/-- A maximal affordable prefix is the longest
    affordable prefix: no affordable prefix of
    the same sequence is longer. -/
theorem maximal_prefix_length_max
    {f : List QuorumPresentation}
    {seen rivals a c d :
      List (List QuorumPresentation)}
    {budget : Nat}
    (hmax : MaximalAffordablePrefix f seen rivals
      budget a)
    (hsplit : rivals = c ++ d)
    (haff : affordableSequence f seen c budget) :
    c.length ≤ a.length := by
  by_cases hle : c.length ≤ a.length
  · exact hle
  · exfalso
    have hlt : a.length < c.length := by omega
    obtain ⟨b, hab, -, hnext⟩ := hmax
    obtain ⟨x, t, hc⟩ :=
      prefix_extend_of_length_lt
        (hab.symm.trans hsplit) hlt
    have hb : b = x :: (t ++ d) :=
      List.append_cancel_left (by
        rw [← hab, hsplit, hc]
        simp [List.append_assoc])
    apply hnext x (t ++ d) hb
    have hceq : c = (a ++ [x]) ++ t := by
      rw [hc]; simp [List.append_assoc]
    rw [hceq] at haff
    exact affordable_prefix haff

/-- Maximal affordable prefixes are unique: the
    gate's admission decision for a given rival
    order and budget is deterministic. -/
theorem maximal_prefix_unique
    {f : List QuorumPresentation}
    {seen rivals a₁ a₂ :
      List (List QuorumPresentation)}
    {budget : Nat}
    (h₁ : MaximalAffordablePrefix f seen rivals
      budget a₁)
    (h₂ : MaximalAffordablePrefix f seen rivals
      budget a₂) :
    a₁ = a₂ := by
  have h₁' := h₁
  have h₂' := h₂
  obtain ⟨b₁, hs₁, haff₁, -⟩ := h₁'
  obtain ⟨b₂, hs₂, haff₂, -⟩ := h₂'
  have hle₁ :=
    maximal_prefix_length_max h₁ hs₂ haff₂
  have hle₂ :=
    maximal_prefix_length_max h₂ hs₁ haff₁
  have hlen : a₁.length = a₂.length := by omega
  have ht₁ : rivals.take a₁.length = a₁ := by
    rw [hs₁]; exact List.take_left
  have ht₂ : rivals.take a₂.length = a₂ := by
    rw [hs₂]; exact List.take_left
  rw [hlen] at ht₁
  rw [← ht₁, ht₂]

/-- Every maximal affordable prefix is exactly
    what greedy admission computes. -/
theorem maximal_prefix_eq_greedyAdmit
    {f : List QuorumPresentation}
    {seen rivals a : List (List QuorumPresentation)}
    {budget : Nat}
    (hmax : MaximalAffordablePrefix f seen rivals
      budget a) :
    a = greedyAdmit f seen rivals budget :=
  maximal_prefix_unique hmax
    (greedyAdmit_is_maximal f seen rivals budget)

/-- Greedy admission never overspends. -/
theorem greedyAdmit_affordable
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    (budget : Nat) :
    affordableSequence f seen
      (greedyAdmit f seen rivals budget) budget :=
  affordable_of_maximal_prefix
    (greedyAdmit_is_maximal f seen rivals budget)

/-- When the whole sequence fits, greedy
    admission admits all of it. -/
theorem greedyAdmit_eq_whole_of_affordable
    {f : List QuorumPresentation}
    {seen rivals : List (List QuorumPresentation)}
    {budget : Nat}
    (haff : affordableSequence f seen rivals
      budget) :
    greedyAdmit f seen rivals budget = rivals :=
  maximal_prefix_eq_whole_of_affordable
    (greedyAdmit_is_maximal f seen rivals budget)
    haff

/-- A bigger budget never admits fewer rivals. -/
theorem greedyAdmit_length_mono_budget
    (f : List QuorumPresentation)
    (seen rivals : List (List QuorumPresentation))
    {budget budget' : Nat}
    (hle : budget ≤ budget') :
    (greedyAdmit f seen rivals budget).length
      ≤ (greedyAdmit f seen rivals budget').length := by
  obtain ⟨b, hsplit, -, -⟩ :=
    greedyAdmit_is_maximal f seen rivals budget
  exact maximal_prefix_length_max
    (greedyAdmit_is_maximal f seen rivals budget')
    hsplit
    (affordable_mono_budget hle
      (greedyAdmit_affordable f seen rivals
        budget))

/-- Concretely: greedy admission on the party-1
    replay list at budget 0 admits the whole
    list and keeps a multi-core of at least 1. -/
theorem party_greedy_admission_concrete :
    ∃ p : QuorumPresentation,
      p.record = [(1, 0, 100, 70203)]
      ∧ partyQuorumVerdict 1 [p, p]
      ∧ greedyAdmit [p, p] [[p, p], [p, p]]
          [[p, p], [p, p]] 0
        = [[p, p], [p, p]]
      ∧ 1 ≤ (cleanCoreAllIds [p, p]
          [[p, p], [p, p]]).length := by
  obtain ⟨p, hp, hverdict, haff, hcore⟩ :=
    party_budget_sequence_concrete
  exact ⟨p, hp, hverdict,
    greedyAdmit_eq_whole_of_affordable haff,
    hcore⟩

#print axioms marginalTotal_head_add
#print axioms greedyAdmit_is_maximal
#print axioms prefix_extend_of_length_lt
#print axioms maximal_prefix_length_max
#print axioms maximal_prefix_unique
#print axioms maximal_prefix_eq_greedyAdmit
#print axioms greedyAdmit_affordable
#print axioms greedyAdmit_eq_whole_of_affordable
#print axioms greedyAdmit_length_mono_budget
#print axioms party_greedy_admission_concrete
