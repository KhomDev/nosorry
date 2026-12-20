/-
Module 2 solutions. Explained in course/solutions/02-solutions.md.
-/
import NoSorry.M02

namespace Solutions.M02
open NoSorry.M02

section
variable (P Q R : Prop) (α : Type) (p q : α → Prop)

-- 2.1
example : (P → Q) → (Q → R) → P → R := fun hpq hqr hp => hqr (hpq hp)

example : (P → Q) → (Q → R) → P → R := by
  intro hpq hqr hp
  exact hqr (hpq hp)

-- 2.2
example : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := fun ⟨hp, hqr⟩ =>
  match hqr with
  | Or.inl hq => Or.inl ⟨hp, hq⟩
  | Or.inr hr => Or.inr ⟨hp, hr⟩

example : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro ⟨hp, hqr⟩
  cases hqr with
  | inl hq => left; exact ⟨hp, hq⟩
  | inr hr => right; exact ⟨hp, hr⟩

-- 2.3
example : ¬(P ∨ Q) → ¬P ∧ ¬Q :=
  fun h => ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩

example : ¬(P ∨ Q) → ¬P ∧ ¬Q := by
  intro h
  constructor
  · intro hp; exact h (Or.inl hp)
  · intro hq; exact h (Or.inr hq)

-- 2.4
example : (∀ x, p x → q x) → (∃ x, p x) → ∃ x, q x :=
  fun h ⟨x, hx⟩ => ⟨x, h x hx⟩

example : (∀ x, p x → q x) → (∃ x, p x) → ∃ x, q x := by
  intro h hex
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, h x hx⟩
end

-- 2.5
def spec_a : Prop := ∀ v v' caller amt,
  withdraw v caller amt = .ok v' → v'.bal caller ≤ v.bal caller

def spec_b : Prop := ∀ v v' caller f,
  setFee v caller f = .ok v' → caller = v.owner

def spec_c : Prop := ∀ v v' caller amt a,
  withdraw v caller amt = .ok v' → a ≠ caller → v'.bal a = v.bal a

def spec_d : Prop := ∀ v v' caller f,
  setFee v caller f = .ok v' → v'.feeBps ≤ 1000

-- 2.6
example : ∃ assets totalAssets totalShares : Nat,
    assets > 0 ∧ totalShares > 0 ∧ sharesFor assets totalAssets totalShares = 0 :=
  ⟨1000, 1001, 1, by decide, by decide, by decide⟩

-- 2.7
example (amount bps : Nat) (hb : bps ≤ 10000) : amount * bps / 10000 ≤ amount := by
  have h : amount * bps ≤ amount * 10000 := Nat.mul_le_mul (Nat.le_refl amount) hb
  omega

-- 2.8
example : ¬ ∀ bal amt : Nat, withdrawBuggy bal amt + amt = bal :=
  fun h => absurd (h 0 1) (by decide)

-- 2.9
theorem canWithdraw_iff (bal amt : Nat) : canWithdraw bal amt = true ↔ amt ≤ bal := by
  simp [canWithdraw]

-- 2.10
def approve_sets : Prop := ∀ t t' owner spender v,
  approve t owner spender v = .ok t' → t'.allow owner spender = v

def approve_keeps_balances : Prop := ∀ t t' owner spender v,
  approve t owner spender v = .ok t' → t'.bal = t.bal

def approve_frame : Prop := ∀ t t' owner spender v o sp,
  approve t owner spender v = .ok t' → (o ≠ owner ∨ sp ≠ spender) →
    t'.allow o sp = t.allow o sp

end Solutions.M02
