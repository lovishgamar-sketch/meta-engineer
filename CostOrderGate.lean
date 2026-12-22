import CostChainGate

/-! Phase 193: Cost order gate — the weak cost
order, its ties, and when a leaderboard ranking
by cost per accepted change is sound.

Phases 190-192 named the strict claim
(`costBeats`), derived it in aggregate, and showed
it chains and cannot cycle. But quoting a result
against several baselines needs the weak order
too: "no more expensive per accepted change than",
with ties named as ties rather than silently
rounded into wins. `costLe a b` is the exact
cross-multiplied weak inequality and `costEquiv`
is equality of the two cross products
(`costEquiv_iff_cross_eq`). Every pair is
comparable (`costLe_total`) and exactly one of
strict win, tie, strict loss holds
(`cost_trichotomy`); a strict win is precisely
the weak order holding one way and not the other
(`costBeats_iff_costLe_and_not_rev`), so a tie can
never be quoted as a win.

The fence is the all-zero record. A record with
zero accepted and zero spent is weakly cheaper
than everything and everything is weakly cheaper
than it, so it ties with every score and breaks
transitivity of both the weak order and the tie
relation (`cost_order_zero_middle_concrete`):
inserting a reject-all, spend-nothing run into a
leaderboard would let any score "tie" its way past
any other. The repair is sharp: transitivity
holds as soon as the middle record accepted
something or spent something
(`costLe_trans_of_middle_pos`,
`costEquiv_trans_of_middle_pos`) — only the
both-zero middle is poisonous. Under that one
condition on every entry, a finite leaderboard
always has a cheapest entry
(`costLe_exists_min_of_pos`), and any two cheapest
entries tie with each other
(`costEquiv_of_both_min`): the winner is unique
up to an honest tie, never up to a manufactured
one.

Honest scope: bookkeeping over score records, as
in Phases 190-192. Same tasks and budget in
practice, one honest spend unit on both sides,
faithful accepted counts, a real frontier
baseline rather than a strawman, a complete trial
list, sealing, and the independent oracle all
remain benchmark TCB; comparability of records
does not make the underlying experiments
comparable. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has
been run against one, and no lower-cost or
superiority claim is made; this is the order
algebra a multi-baseline quotation would have to
obey, with the zero record fenced out of the
middle of every chain. -/

/-- No more expensive per accepted change, exact
    cross-multiplied weak form. -/
def costLe (a b : BenchScore) : Prop :=
  a.spent * b.accepted ≤ b.spent * a.accepted

/-- Tied on cost per accepted change: the weak
    order holds both ways. -/
def costEquiv (a b : BenchScore) : Prop :=
  costLe a b ∧ costLe b a

/-- The weak order is reflexive: every score ties
    with itself. -/
theorem costLe_refl (a : BenchScore) : costLe a a :=
  Nat.le_refl _

/-- Every pair of scores is comparable in the weak
    order; there is no "incomparable" escape hatch
    for a leaderboard. -/
theorem costLe_total (a b : BenchScore) :
    costLe a b ∨ costLe b a :=
  Nat.le_total _ _

/-- A tie is exactly equality of the cross
    products — no rounding, no tolerance band. -/
theorem costEquiv_iff_cross_eq (a b : BenchScore) :
    costEquiv a b
      ↔ a.spent * b.accepted = b.spent * a.accepted :=
  ⟨fun h => Nat.le_antisymm h.1 h.2,
   fun h => ⟨Nat.le_of_eq h, Nat.le_of_eq h.symm⟩⟩

/-- A strict cost win is exactly the weak order
    failing in reverse. -/
theorem costBeats_iff_not_costLe_rev
    (a b : BenchScore) :
    costBeats a b ↔ ¬ costLe b a := by
  unfold costBeats costLe
  omega

/-- So a strict win is the weak order holding one
    way and not the other: a tie is never a win. -/
theorem costBeats_iff_costLe_and_not_rev
    (a b : BenchScore) :
    costBeats a b ↔ costLe a b ∧ ¬ costLe b a := by
  unfold costBeats costLe
  omega

/-- Trichotomy: strict win, tie, or strict loss.
    No fourth outcome exists to hide in. -/
theorem cost_trichotomy (a b : BenchScore) :
    costBeats a b ∨ costEquiv a b ∨ costBeats b a := by
  unfold costBeats costEquiv costLe
  omega

/-- Weak order plus no tie is a strict win. -/
theorem costBeats_of_costLe_of_not_equiv
    {a b : BenchScore} (hle : costLe a b)
    (hnot : ¬ costEquiv a b) : costBeats a b := by
  rw [costBeats_iff_costLe_and_not_rev]
  exact ⟨hle, fun hrev => hnot ⟨hle, hrev⟩⟩

/-- The tie relation is reflexive. -/
theorem costEquiv_refl (a : BenchScore) :
    costEquiv a a :=
  ⟨costLe_refl a, costLe_refl a⟩

/-- The tie relation is symmetric. -/
theorem costEquiv_symm {a b : BenchScore}
    (h : costEquiv a b) : costEquiv b a :=
  ⟨h.2, h.1⟩

/-- Headline fence, sharp form: the weak order is
    transitive as soon as the middle record
    accepted something or spent something. Only a
    both-zero middle record can break a chain. -/
theorem costLe_trans_of_middle_accepted_pos
    {a b c : BenchScore}
    (hbacc : 0 < b.accepted)
    (hab : costLe a b) (hbc : costLe b c) :
    costLe a c := by
  unfold costLe at hab hbc ⊢
  have h3 : (a.spent * b.accepted) * c.accepted
      ≤ (b.spent * a.accepted) * c.accepted :=
    Nat.mul_le_mul_right _ hab
  have h4 : (b.spent * c.accepted) * a.accepted
      ≤ (c.spent * b.accepted) * a.accepted :=
    Nat.mul_le_mul_right _ hbc
  have hmid : (b.spent * a.accepted) * c.accepted
      = (b.spent * c.accepted) * a.accepted :=
    Nat.mul_right_comm _ _ _
  have h5 : (a.spent * b.accepted) * c.accepted
      ≤ (c.spent * b.accepted) * a.accepted :=
    Nat.le_trans h3 (hmid ▸ h4)
  have e1 : (a.spent * b.accepted) * c.accepted
      = b.accepted * (a.spent * c.accepted) := by
    rw [Nat.mul_comm a.spent b.accepted,
      Nat.mul_assoc]
  have e2 : (c.spent * b.accepted) * a.accepted
      = b.accepted * (c.spent * a.accepted) := by
    rw [Nat.mul_comm c.spent b.accepted,
      Nat.mul_assoc]
  rw [e1, e2] at h5
  exact Nat.le_of_mul_le_mul_left h5 hbacc

/-- Sharp form: accepted-positive is not needed —
    spent-positive with zero accepted also chains,
    because then the third record accepted nothing.
    Only the both-zero middle breaks transitivity. -/
theorem costLe_trans_of_middle_pos
    {a b c : BenchScore}
    (hb : 0 < b.accepted ∨ 0 < b.spent)
    (hab : costLe a b) (hbc : costLe b c) :
    costLe a c := by
  rcases hb with hbacc | hbsp
  · exact costLe_trans_of_middle_accepted_pos
      hbacc hab hbc
  · by_cases hbacc : b.accepted = 0
    · unfold costLe at hbc ⊢
      rw [hbacc, Nat.mul_zero] at hbc
      have hcacc : c.accepted = 0 := by
        cases hc : c.accepted with
        | zero => rfl
        | succ n =>
          rw [hc] at hbc
          simp [Nat.mul_succ] at hbc
          omega
      rw [hcacc, Nat.mul_zero]
      exact Nat.zero_le _
    · exact costLe_trans_of_middle_accepted_pos
        (Nat.pos_of_ne_zero hbacc) hab hbc

/-- Ties chain under the same sharp condition on
    the middle record. -/
theorem costEquiv_trans_of_middle_pos
    {a b c : BenchScore}
    (hb : 0 < b.accepted ∨ 0 < b.spent)
    (hab : costEquiv a b) (hbc : costEquiv b c) :
    costEquiv a c :=
  ⟨costLe_trans_of_middle_pos hb hab.1 hbc.1,
   costLe_trans_of_middle_pos hb hbc.2 hab.2⟩

/-- Why the condition cannot be dropped: the
    both-zero record ties with an expensive score
    (spent 10, accepted 1) and with a cheap one
    (spent 1, accepted 10), yet the expensive score
    is not weakly cheaper than the cheap one and
    does not tie with it. Without the fence, a
    reject-all run launders any ranking. -/
theorem cost_order_zero_middle_concrete :
    costLe ⟨1, 1, 0, 10, 10, 10, 10⟩
        ⟨0, 0, 0, 0, 10, 10, 10⟩
      ∧ costLe ⟨0, 0, 0, 0, 10, 10, 10⟩
          ⟨10, 10, 0, 1, 10, 10, 10⟩
      ∧ ¬ costLe ⟨1, 1, 0, 10, 10, 10, 10⟩
          ⟨10, 10, 0, 1, 10, 10, 10⟩
      ∧ costEquiv ⟨1, 1, 0, 10, 10, 10, 10⟩
          ⟨0, 0, 0, 0, 10, 10, 10⟩
      ∧ costEquiv ⟨0, 0, 0, 0, 10, 10, 10⟩
          ⟨10, 10, 0, 1, 10, 10, 10⟩
      ∧ ¬ costEquiv ⟨1, 1, 0, 10, 10, 10, 10⟩
          ⟨10, 10, 0, 1, 10, 10, 10⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [costLe, costEquiv]

/-- A finite leaderboard whose every entry accepted
    something or spent something always has a
    cheapest entry: ranking such a board is sound,
    and the both-zero record is the only entry
    shape that has to be kept off it. -/
theorem costLe_exists_min_of_pos :
    ∀ l : List BenchScore, l ≠ []
      → (∀ x ∈ l, 0 < x.accepted ∨ 0 < x.spent)
      → ∃ m ∈ l, ∀ x ∈ l, costLe m x := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons a l ih =>
    intro _ hpos
    cases l with
    | nil =>
      exact ⟨a, List.mem_cons_self,
        fun x hx => by
          rw [List.mem_singleton] at hx
          rw [hx]; exact costLe_refl a⟩
    | cons b l' =>
      obtain ⟨m, hm_mem, hm_min⟩ := ih
        (List.cons_ne_nil b l')
        (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      have hm_pos : 0 < m.accepted ∨ 0 < m.spent :=
        hpos m (List.mem_cons_of_mem a hm_mem)
      rcases costLe_total a m with ham | hma
      · refine ⟨a, List.mem_cons_self,
          fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact costLe_refl _
        · exact costLe_trans_of_middle_pos hm_pos ham
            (hm_min x hx')
      · refine ⟨m, List.mem_cons_of_mem a hm_mem,
          fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hma
        · exact hm_min x hx'

/-- Two cheapest entries on the same board tie with
    each other: the leaderboard winner is unique up
    to an honest tie. -/
theorem costEquiv_of_both_min
    {l : List BenchScore} {m n : BenchScore}
    (hm_mem : m ∈ l) (hn_mem : n ∈ l)
    (hm : ∀ x ∈ l, costLe m x)
    (hn : ∀ x ∈ l, costLe n x) :
    costEquiv m n :=
  ⟨hm n hn_mem, hn m hm_mem⟩

/-- Concretely: spent/accepted 2/4 and 3/6 tie
    exactly — neither is a cost win over the other,
    however the tie is quoted. -/
theorem cost_tie_concrete :
    costEquiv ⟨4, 4, 0, 2, 10, 10, 14⟩
        ⟨6, 6, 0, 3, 10, 10, 13⟩
      ∧ ¬ costBeats ⟨4, 4, 0, 2, 10, 10, 14⟩
          ⟨6, 6, 0, 3, 10, 10, 13⟩
      ∧ ¬ costBeats ⟨6, 6, 0, 3, 10, 10, 13⟩
          ⟨4, 4, 0, 2, 10, 10, 14⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [costEquiv, costLe, costBeats]

#print axioms costLe_refl
#print axioms costLe_total
#print axioms costEquiv_iff_cross_eq
#print axioms costBeats_iff_not_costLe_rev
#print axioms costBeats_iff_costLe_and_not_rev
#print axioms cost_trichotomy
#print axioms costBeats_of_costLe_of_not_equiv
#print axioms costEquiv_refl
#print axioms costEquiv_symm
#print axioms costLe_trans_of_middle_pos
#print axioms costEquiv_trans_of_middle_pos
#print axioms cost_order_zero_middle_concrete
#print axioms costLe_exists_min_of_pos
#print axioms costEquiv_of_both_min
#print axioms cost_tie_concrete
#print axioms costLe_trans_of_middle_accepted_pos
