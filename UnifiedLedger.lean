import Banking

/-- Phase 29: unified ledger — game economy + banking, one core.
    Two accounts, transfer conserves total, never negative. -/
structure Ledger where
  a : Int
  b : Int
deriving Repr, DecidableEq

def transfer (l : Ledger) (n : Int) : Ledger :=
  if n <= 0 ∨ n > l.a then l else ⟨l.a - n, l.b + n⟩

theorem transfer_conserves (l : Ledger) (n : Int) :
    (transfer l n).a + (transfer l n).b = l.a + l.b := by
  unfold transfer; split <;> simp <;> omega

theorem transfer_nonneg {l : Ledger} (ha : 0 <= l.a) (hb : 0 <= l.b) (n : Int) :
    0 <= (transfer l n).a ∧ 0 <= (transfer l n).b := by
  unfold transfer; split
  · exact ⟨ha, hb⟩
  · simp at *; omega

theorem invalid_transfer_noop {l : Ledger} {n : Int}
    (h : n <= 0 ∨ n > l.a) : transfer l n = l := by
  unfold transfer; simp [h]

def runTransfers : Ledger -> List Int -> Ledger
  | l, [] => l
  | l, n :: rest => runTransfers (transfer l n) rest

theorem runTransfers_conserves :
    ∀ (ns : List Int) (l : Ledger),
    (runTransfers l ns).a + (runTransfers l ns).b = l.a + l.b := by
  intro ns
  induction ns with
  | nil => intro l; rfl
  | cons n rest ih =>
      intro l
      show (runTransfers (transfer l n) rest).a +
           (runTransfers (transfer l n) rest).b = l.a + l.b
      rw [ih, transfer_conserves]

#check transfer_conserves
#check runTransfers_conserves
