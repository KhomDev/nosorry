/-
Module 1b exercises. Replace every `sorry`. Solutions: Solutions/M01b.lean.
-/
import NoSorry.M01b

namespace Exercises.M01b
open NoSorry.M01b

-- 1b.1 ★ Associativity of →
example (P Q R : Prop) : (P ∧ Q → R) ↔ (P → Q → R) := sorry

-- 1b.2 ★ Pattern matching
def spends : Call → Nat → Bool := sorry

-- 1b.3 ★★ Well-founded recursion
def halvings (n : Nat) : Nat := sorry
example : halvings 8 = 3 := sorry

-- 1b.4 ★★ A lawful instance for pairs
instance {α β : Type} [LawfulAsset α] [LawfulAsset β] : LawfulAsset (α × β) where
  zero_add  := sorry
  add_comm  := sorry
  add_assoc := sorry

-- 1b.5 ★★ Reasoning through do notation
theorem settle_ok {bal fee amt r : Nat} (h : settle bal fee amt = .ok r) :
    r + fee + amt = bal := sorry

-- 1b.6 ★★ The leaky monad keeps the write
theorem payLeaky_state (amt s : Nat) : ((payLeaky amt).run.run s).2 = s + amt := sorry

-- 1b.7 ★★ Checked subtraction on U8
def subU8 (a b : U8) : Option U8 := sorry
theorem subU8_spec {a b c : U8} (h : subU8 a b = some c) : c.val + b.val = a.val := sorry

-- 1b.8 ★ Your own notation
example (m : Nat → Nat) (k v w : Nat) : (m[k ↦ v][k ↦ w]) = m[k ↦ w] := sorry

end Exercises.M01b
