/-
Module 2 exercises. Replace every `sorry`. Solutions: Solutions/M02.lean.
-/
import NoSorry.M02

namespace Exercises.M02
open NoSorry.M02

section
variable (P Q R : Prop) (α : Type) (p q : α → Prop)

-- 2.1 ★ chaining implications
example : (P → Q) → (Q → R) → P → R := sorry

-- 2.2 ★ distributing and over or
example : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := sorry

-- 2.3 ★ one De Morgan law (no classical logic needed)
example : ¬(P ∨ Q) → ¬P ∧ ¬Q := sorry

-- 2.4 ★★ moving through quantifiers
example : (∀ x, p x → q x) → (∃ x, p x) → ∃ x, q x := sorry
end

-- 2.5 ★★ Write the spec, not the proof
def spec_a : Prop := sorry
def spec_b : Prop := sorry
def spec_c : Prop := sorry
def spec_d : Prop := sorry

-- 2.6 ★★ Your first kernel-checked PoC
example : ∃ assets totalAssets totalShares : Nat,
    assets > 0 ∧ totalShares > 0 ∧ sharesFor assets totalAssets totalShares = 0 := sorry

-- 2.7 ★★★ Fee bounds
example (amount bps : Nat) (hb : bps ≤ 10000) : amount * bps / 10000 ≤ amount := sorry

-- 2.8 ★ Refute a guarantee
example : ¬ ∀ bal amt : Nat, withdrawBuggy bal amt + amt = bal := sorry

-- 2.9 ★ Bridge a Bool helper to its meaning
theorem canWithdraw_iff (bal amt : Nat) : canWithdraw bal amt = true ↔ amt ≤ bal := sorry

-- 2.10 ★★ Specify approve
def approve_sets : Prop := sorry
def approve_keeps_balances : Prop := sorry
def approve_frame : Prop := sorry

end Exercises.M02
