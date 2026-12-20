/-
Module 3 solutions. Explained in course/solutions/03-solutions.md.
-/
import NoSorry.M03

namespace Solutions.M03
open NoSorry.M03

-- 3.1
example (x y z : Nat) (h1 : x < y) (h2 : y < z) : x + 1 < z := by omega
example (a b : Nat) (h : a ≤ b) : b - a + a = b := by omega
example (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by omega
example (bal amt fee : Nat) (h : amt + fee ≤ bal) : bal - amt - fee + fee + amt = bal := by omega

-- 3.2
theorem withdraw_err {bal amt : Nat} {e : String}
    (h : withdraw bal amt = .error e) : bal < amt := by
  unfold withdraw at h
  split at h
  next => simp at h          -- .ok _ = .error _ is impossible
  next hle => omega          -- hle : ¬ amt ≤ bal

-- 3.3
theorem setKey_comm (m : Address → Nat) (k1 k2 : Address) (v1 v2 : Nat)
    (hne : k1 ≠ k2) :
    setKey (setKey m k1 v1) k2 v2 = setKey (setKey m k2 v2) k1 v1 := by
  funext x
  by_cases h1 : x = k1 <;> by_cases h2 : x = k2
  · exact absurd (h1.symm.trans h2) hne
  all_goals simp [setKey, h1, h2, hne, Ne.symm hne]

-- 3.4
theorem replay_deposits (l : List Nat) (b : Nat) :
    replay b (l.map Action.deposit) = b + sumList l := by
  induction l generalizing b with
  | nil => simp [replay, sumList]
  | cons x xs ih =>
    simp only [List.map_cons, replay, applyAction, ih, sumList]
    omega

-- 3.5
theorem replay_withdrawals (l : List Nat) (b : Nat) :
    replay b (l.map Action.withdraw) ≤ b := by
  induction l generalizing b with
  | nil => simp [replay]
  | cons x xs ih =>
    simp only [List.map_cons, replay, applyAction]
    have := ih (b - x)
    omega

-- 3.6
theorem withdrawTwice'_ok {bal a b r : Nat}
    (h : withdrawTwice' bal a b = .ok r) :
    a + b ≤ bal ∧ r = bal - a - b := by
  unfold withdrawTwice' at h
  split at h
  next => simp at h
  next bal1 h1 =>
    have e1 := withdraw_ok h1   -- bal1 + a = bal
    have e2 := withdraw_ok h    -- r + b = bal1
    constructor <;> omega

-- 3.7
theorem drainLoop_eq (bal amt n : Nat) : drainLoop bal amt n = bal - n * amt := by
  induction n generalizing bal with
  | zero => simp [drainLoop]
  | succ n ih =>
    simp only [drainLoop, ih, Nat.succ_mul]
    omega

-- 3.8
theorem setKey_self (m : Address → Nat) (k : Address) : setKey m k (m k) = m := by
  funext x
  by_cases h : x = k
  · subst h; simp [setKey]
  · simp [setKey, h]

end Solutions.M03
