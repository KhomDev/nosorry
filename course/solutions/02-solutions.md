# Solutions · 02 Propositions as types

Exercises: [02 · Propositions as types](../02-propositions-as-types.md#exercises) · Compiled solutions: [`Solutions/M02.lean`](../../Solutions/M02.lean)

Try each exercise for at least 20 minutes first. A solution you read teaches far less than one you fight for. There is usually more than one correct proof: if yours is different and Lean accepts it, it is right.

Exercises 2.1–2.4 live inside a `section` with `variable (P Q R : Prop) (α : Type) (p q : α → Prop)`, so `P`, `Q`, `R`, `p` and `q` below are those variables. Each is solved twice: first as a term, then with tactics. Compare the two; the tactic proof builds the same term step by step.

---

## 2.1 Chaining implications

Function composition: an implication is a function from proofs to proofs.

```lean
example : (P → Q) → (Q → R) → P → R := fun hpq hqr hp => hqr (hpq hp)

example : (P → Q) → (Q → R) → P → R := by
  intro hpq hqr hp
  exact hqr (hpq hp)
```

## 2.2 Distributing and over or

Pattern-match the pair, then the `Or`, and rebuild. In tactic style `cases` does the case split and `left`/`right` choose the side.

```lean
example : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := fun ⟨hp, hqr⟩ =>
  match hqr with
  | Or.inl hq => Or.inl ⟨hp, hq⟩
  | Or.inr hr => Or.inr ⟨hp, hr⟩

example : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro ⟨hp, hqr⟩
  cases hqr with
  | inl hq => left; exact ⟨hp, hq⟩
  | inr hr => right; exact ⟨hp, hr⟩
```

## 2.3 One De Morgan law (no classical logic needed)

A negation is a function into `False`, so `¬(P ∨ Q)` can be fed either injection. No classical logic is needed in this direction (the converse also holds constructively; the *other* De Morgan law, `¬(P ∧ Q) → ¬P ∨ ¬Q`, is the one that needs `Classical.em`).

```lean
example : ¬(P ∨ Q) → ¬P ∧ ¬Q :=
  fun h => ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩

example : ¬(P ∨ Q) → ¬P ∧ ¬Q := by
  intro h
  constructor
  · intro hp; exact h (Or.inl hp)
  · intro hq; exact h (Or.inr hq)
```

## 2.4 Moving through quantifiers

An existential proof is a pair (witness, evidence). Take it apart, apply `h` to the evidence, and package the same witness.

```lean
example : (∀ x, p x → q x) → (∃ x, p x) → ∃ x, q x :=
  fun h ⟨x, hx⟩ => ⟨x, h x hx⟩

example : (∀ x, p x → q x) → (∃ x, p x) → ∃ x, q x := by
  intro h hex
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, h x hx⟩
```

## 2.5 Write the spec, not the proof

The quantifiers are the specification. `spec_c` is the frame condition, and it is the one most often forgotten: without it a withdrawal could change someone else's balance and every other spec would still pass.

```lean
def spec_a : Prop := ∀ v v' caller amt,
  withdraw v caller amt = .ok v' → v'.bal caller ≤ v.bal caller

def spec_b : Prop := ∀ v v' caller f,
  setFee v caller f = .ok v' → caller = v.owner

def spec_c : Prop := ∀ v v' caller amt a,
  withdraw v caller amt = .ok v' → a ≠ caller → v'.bal a = v.bal a

def spec_d : Prop := ∀ v v' caller f,
  setFee v caller f = .ok v' → v'.feeBps ≤ 1000
```

## 2.6 Your first kernel-checked PoC

With `totalAssets = 1001` and `totalShares = 1`, a deposit of 1000 gives `1000 * 1 / 1001 = 0` shares. The kernel checks the arithmetic with `decide`. This is the vault inflation attack from Module 06, found here with three numbers.

```lean
example : ∃ assets totalAssets totalShares : Nat,
    assets > 0 ∧ totalShares > 0 ∧ sharesFor assets totalAssets totalShares = 0 :=
  ⟨1000, 1001, 1, by decide, by decide, by decide⟩
```

## 2.7 Fee bounds

`Nat.mul_le_mul` gives `amount * bps ≤ amount * 10000`; `omega` knows enough about division by a literal to finish.

```lean
example (amount bps : Nat) (hb : bps ≤ 10000) : amount * bps / 10000 ≤ amount := by
  have h : amount * bps ≤ amount * 10000 := Nat.mul_le_mul (Nat.le_refl amount) hb
  omega
```

## 2.8 Refute a guarantee

One counterexample refutes a universal claim. `h 0 1` would say `withdrawBuggy 0 1 + 1 = 0`, which `decide` evaluates to false.

```lean
example : ¬ ∀ bal amt : Nat, withdrawBuggy bal amt + amt = bal :=
  fun h => absurd (h 0 1) (by decide)
```

## 2.9 Bridge a Bool helper

`simp` unfolds `canWithdraw` and rewrites `decide (amt ≤ bal) = true` to `amt ≤ bal`. Every `Bool` helper in a model deserves this bridge lemma, so proofs can work with the `Prop`.

```lean
theorem canWithdraw_iff (bal amt : Nat) : canWithdraw bal amt = true ↔ amt ≤ bal := by
  simp [canWithdraw]
```

## 2.10 Specify approve

"Every other pair" means the pair differs in *at least one* coordinate, hence the `∨`. Writing `o ≠ owner ∧ sp ≠ spender` is the classic mistake: it says nothing about `(owner, otherSpender)`, so an `approve` that wiped all of the owner's other allowances would still satisfy it.

```lean
def approve_sets : Prop := ∀ t t' owner spender v,
  approve t owner spender v = .ok t' → t'.allow owner spender = v

def approve_keeps_balances : Prop := ∀ t t' owner spender v,
  approve t owner spender v = .ok t' → t'.bal = t.bal

def approve_frame : Prop := ∀ t t' owner spender v o sp,
  approve t owner spender v = .ok t' → (o ≠ owner ∨ sp ≠ spender) →
    t'.allow o sp = t.allow o sp
```

---

Previous: [01 solutions](./01-solutions.md) · Next: [03 solutions](./03-solutions.md)
