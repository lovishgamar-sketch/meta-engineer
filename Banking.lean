import DSL

/-- Phase 26: second domain — verified banking state machine, same harness. -/
structure Account where
  balance : Int
  frozen : Bool
deriving Repr, DecidableEq

inductive Tx | deposit (n : Int) | withdraw (n : Int) | freeze | unfreeze
deriving Repr, DecidableEq

def stepAccount (a : Account) : Tx -> Account
  | .deposit n => if a.frozen ∨ n <= 0 then a
                  else { a with balance := a.balance + n }
  | .withdraw n => if a.frozen ∨ n <= 0 ∨ n > a.balance then a
                   else { a with balance := a.balance - n }
  | .freeze => { a with frozen := true }
  | .unfreeze => { a with frozen := false }

theorem balance_nonneg_preserved {a : Account} (h : 0 <= a.balance)
    (tx : Tx) : 0 <= (stepAccount a tx).balance := by
  cases tx with
  | deposit n =>
      unfold stepAccount
      by_cases hc : a.frozen ∨ n <= 0
      · simp [hc]; exact h
      · simp [hc]; omega
  | withdraw n =>
      unfold stepAccount
      by_cases hc : a.frozen ∨ n <= 0 ∨ n > a.balance
      · simp [hc]; exact h
      · simp [hc]; omega
  | freeze => simpa [stepAccount] using h
  | unfreeze => simpa [stepAccount] using h

theorem frozen_cannot_withdraw {a : Account} (h : a.frozen = true) (n : Int) :
    stepAccount a (.withdraw n) = a := by
  unfold stepAccount; simp [h]

theorem invalid_tx_noop {a : Account} {n : Int} (h : n <= 0) :
    stepAccount a (.deposit n) = a ∧ stepAccount a (.withdraw n) = a := by
  unfold stepAccount; simp [h]

def runAccount : Account -> List Tx -> Account
  | a, [] => a
  | a, tx :: rest => runAccount (stepAccount a tx) rest

theorem runAccount_balance_nonneg :
    ∀ (txs : List Tx) (a : Account), 0 <= a.balance ->
    0 <= (runAccount a txs).balance := by
  intro txs
  induction txs with
  | nil => intro a h; exact h
  | cons tx rest ih =>
      intro a h
      exact ih _ (balance_nonneg_preserved h tx)

#check balance_nonneg_preserved
#check frozen_cannot_withdraw
#check runAccount_balance_nonneg
