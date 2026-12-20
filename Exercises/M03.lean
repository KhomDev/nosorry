/-
Module 3 exercises. Replace every `sorry`. Solutions: Solutions/M03.lean.
-/
import NoSorry.M03

namespace Exercises.M03
open NoSorry.M03

-- 3.1 ★ omega drills
example (x y z : Nat) (h1 : x < y) (h2 : y < z) : x + 1 < z := sorry
example (a b : Nat) (h : a ≤ b) : b - a + a = b := sorry
example (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := sorry
example (bal amt fee : Nat) (h : amt + fee ≤ bal) : bal - amt - fee + fee + amt = bal := sorry

-- 3.2 ★ a failed withdrawal means the balance was too small
theorem withdraw_err {bal amt : Nat} {e : String}
    (h : withdraw bal amt = .error e) : bal < amt := sorry

-- 3.3 ★★ writes to different slots commute
theorem setKey_comm (m : Address → Nat) (k1 k2 : Address) (v1 v2 : Nat)
    (hne : k1 ≠ k2) :
    setKey (setKey m k1 v1) k2 v2 = setKey (setKey m k2 v2) k1 v1 := sorry

-- 3.4 ★★ replaying deposits adds them up (needs `generalizing`)
theorem replay_deposits (l : List Nat) (b : Nat) :
    replay b (l.map Action.deposit) = b + sumList l := sorry

-- 3.5 ★★ withdrawals never increase the balance
theorem replay_withdrawals (l : List Nat) (b : Nat) :
    replay b (l.map Action.withdraw) ≤ b := sorry

-- 3.6 ★★★ two withdrawals in a row
theorem withdrawTwice'_ok {bal a b r : Nat}
    (h : withdrawTwice' bal a b = .ok r) :
    a + b ≤ bal ∧ r = bal - a - b := sorry

-- 3.7 ★★ a loop invariant
theorem drainLoop_eq (bal amt n : Nat) : drainLoop bal amt n = bal - n * amt := sorry

-- 3.8 ★ writing the value that is already there changes nothing
theorem setKey_self (m : Address → Nat) (k : Address) : setKey m k (m k) = m := sorry

end Exercises.M03
