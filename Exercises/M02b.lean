/-
Module 2b exercises. Replace every `sorry`. Solutions: Solutions/M02b.lean.
-/
import NoSorry.M02b

namespace Exercises.M02b
open NoSorry.M02b

-- 2b.2 ★ Appending vectors
def Vec.append {α : Type} {n m : Nat} : Vec α n → Vec α m → Vec α (m + n) := sorry

-- 2b.3 ★★ Induction by hand
theorem succ_add' (a b : Nat) : (a + 1) + b = (a + b) + 1 := sorry

-- 2b.4 ★ Transitivity of your own equality
theorem MyEq.trans {α : Type} {a b c : α} (h₁ : MyEq a b) (h₂ : MyEq b c) : MyEq a c := sorry

-- 2b.5 ★ Your own existential
theorem myExists_iff {α : Type} (P : α → Prop) : MyExists P ↔ ∃ x, P x := sorry

-- 2b.6 ★★ Completeness of an inductive predicate
theorem Owes.of_lt {a b : Nat} (h : a < b) : Owes a b := sorry

-- 2b.7 ★★★ A function on a quotient
theorem balanceOf_cons (e : Entry) (l : List Entry) (a : Nat) :
    balanceOf (e :: l) a = (if e.who = a then e.amt else 0) + balanceOf l a := sorry
def Ledger.post (e : Entry) : Ledger → Ledger := sorry
theorem Ledger.post_balance (e : Entry) (l : List Entry) (a : Nat) :
    (Ledger.post e (Quot.mk _ l)).balance a =
      (if e.who = a then e.amt else 0) + balanceOf l a := sorry

-- 2b.8 ★ A verified checker
def allHealthy (l : List (Nat × Nat)) : Bool := sorry
theorem allHealthy_iff (l : List (Nat × Nat)) :
    allHealthy l = true ↔ ∀ p ∈ l, p.2 * 10 ≤ p.1 * 8 := sorry
example : ∀ p ∈ [(100, 80), (50, 10)], p.2 * 10 ≤ p.1 * 8 := sorry

end Exercises.M02b
