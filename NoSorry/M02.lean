/-
Module 2 · Propositions as types
Every code block of course/02-propositions-as-types.md lives in this file and is compiled by CI.
-/
namespace NoSorry.M02

-- 2.1 Prop versus Bool

#check (2 + 2 = 4)                    -- 2 + 2 = 4 : Prop
#check (∀ n : Nat, n + 0 = n)         -- Prop
#check (2 + 2 == 4)                   -- Bool (computed)

-- 2.3 Proofs as programs

section
variable (P Q R : Prop)

-- P implies P: the identity function
theorem my_id : P → P := fun hp => hp

-- and: build a pair, or take it apart
example (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩
example (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩

-- or: choose a side, or handle both sides
example (hp : P) : P ∨ Q := Or.inl hp
example (h : P ∨ Q) : Q ∨ P :=
  match h with
  | Or.inl hp => Or.inr hp
  | Or.inr hq => Or.inl hq

-- not: a function into False
example (hp : P) (hnp : ¬P) : False := hnp hp
example (hpq : P → Q) (hnq : ¬Q) : ¬P := fun hp => hnq (hpq hp)

-- 2.6 Tactic mode, briefly

example (hpq : P → Q) (hnq : ¬Q) : ¬P := by
  intro hp          -- goal: False, with hp : P in context
  apply hnq         -- goal: Q
  apply hpq         -- goal: P
  exact hp          -- done
end

-- 2.4 Quantifiers

example : ∀ n : Nat, n + 0 = n := fun _ => rfl
example : ∃ n : Nat, n * n = 49 := ⟨7, rfl⟩
example (f : Nat → Nat) (h : ∀ x, f x = 0) : f 5 = 0 := h 5

-- a model that forgot to revert
def withdrawBuggy (bal amt : Nat) : Nat := bal - amt

-- PoC: the model accepts a withdrawal Solidity would reject
example : ∃ bal amt : Nat, amt > bal ∧ withdrawBuggy bal amt = 0 :=
  ⟨0, 1, by decide, rfl⟩

-- 2.5 Equality

example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := h1.trans h2
example (a b : Nat) (h : a = b) : b = a := h.symm
example (a b : Nat) (f : Nat → Nat) (h : a = b) : f a = f b := congrArg f h

-- 2.7 A first real property

def fee (amount : Nat) : Nat := amount * 30 / 10000

theorem fee_le (amount : Nat) : fee amount ≤ amount := by
  unfold fee   -- replace fee by its definition
  omega        -- linear arithmetic, including / by a constant

-- 2.8 Decidable statements

example : 10 * 30 / 10000 = 0 := by decide
example : ∀ x : Fin 4, x.val < 4 := by decide   -- finitely many cases

-- 2.9 Classical logic: from a failed guarantee to an exploit

-- every proposition is true or false
example (P : Prop) : P ∨ ¬P := Classical.em P

-- an exploit refutes a guarantee (no classical logic needed)
example (Safe : Nat → Prop) (h : ∃ x, ¬ Safe x) : ¬ ∀ x, Safe x :=
  fun hall => match h with
    | ⟨x, hx⟩ => hx (hall x)

-- a refuted guarantee has an exploit (classical)
example (Safe : Nat → Prop) (h : ¬ ∀ x, Safe x) : ∃ x, ¬ Safe x :=
  Classical.not_forall.mp h

-- 2.10 Implicit arguments

theorem fee_le' {amount : Nat} : fee amount ≤ amount := fee_le amount

example : fee 5000 ≤ 5000 := fee_le'              -- amount inferred from the goal
example : fee 5000 ≤ 5000 := @fee_le' 5000        -- or given explicitly with @
example : fee 5000 ≤ 5000 := fee_le' (amount := 5000)

-- 2.11 Bool helpers and their Prop meaning

def isOwner (owner sender : Nat) : Bool := sender == owner

theorem isOwner_iff (owner sender : Nat) : isOwner owner sender = true ↔ sender = owner := by
  simp [isOwner]

/-! ### Given for the exercises -/

abbrev Address := Nat
structure Vault where
  owner  : Address
  feeBps : Nat
  bal    : Address → Nat

-- the contract's functions, assumed given
opaque withdraw  : Vault → Address → Nat → Except String Vault
opaque setFee    : Vault → Address → Nat → Except String Vault

def sharesFor (assets totalAssets totalShares : Nat) : Nat :=
  if totalShares = 0 then assets else assets * totalShares / totalAssets

structure Token where
  bal   : Address → Nat
  allow : Address → Address → Nat

-- approve(owner = caller, spender, value)
opaque approve : Token → Address → Address → Nat → Except String Token

def canWithdraw (bal amt : Nat) : Bool := decide (amt ≤ bal)

end NoSorry.M02
