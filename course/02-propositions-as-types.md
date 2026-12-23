# 02 · Propositions as types

**Prerequisites:** [01](./01-lean-as-a-language.md).

**This file covers:** `Prop` versus `Bool`, the logical connectives as data, proofs as programs, quantifiers as guarantees and exploits, equality, a first look at tactics, decidability, classical logic, implicit arguments, and bridging `Bool` helpers to their meaning.

**This file does not cover:** the tactic toolkit in depth. That is [03](./03-tactics.md).

Code: [`NoSorry/M02.lean`](../NoSorry/M02.lean) · Exercises: [`Exercises/M02.lean`](../Exercises/M02.lean) · Solutions: [explained](./solutions/02-solutions.md), [compiled](../Solutions/M02.lean)

---

In Lean a statement is a type, and a proof of the statement is a value of that type. Checking a proof is the same job as type-checking a program. Once that idea clicks, every logical connective becomes a programming construct you already know from Module 01. This correspondence has a name, *Curry–Howard*, and it is the reason a small kernel can check enormous proofs: the kernel only ever type-checks. The full story, from universes to the three axioms, is in [02b](./02b-type-theory.md).

## 2.1 Prop versus Bool

`Bool` is data: `true` or `false`, computed at run time. `Prop` is the type of statements, such as `2 + 2 = 4` or "for every address, the balance is at most the supply". A statement can be about infinitely many values, so in general it cannot be computed; it must be proved.

```lean
#check (2 + 2 = 4)                    -- 2 + 2 = 4 : Prop
#check (∀ n : Nat, n + 0 = n)         -- Prop
#check (2 + 2 == 4)                   -- Bool (computed)
```

If `p : P` and `P : Prop`, read it as "`p` is a proof of `P`". A theorem is a named value whose type is a `Prop`.

## 2.2 The dictionary

Every connective is a type former, and its proofs are built and used like data:

| Logic | Lean | To prove it, give… | To use a proof `h` of it… |
| --- | --- | --- | --- |
| P implies Q | `P → Q` | a function `fun hp => …` | apply it: `h hp` |
| P and Q | `P ∧ Q` | a pair `⟨hp, hq⟩` | take parts: `h.1`, `h.2` |
| P or Q | `P ∨ Q` | `Or.inl hp` or `Or.inr hq` | match on both cases |
| not P | `¬P` (means `P → False`) | a function from `P` to `False` | apply it to a `P` to get `False` |
| false | `False` | (impossible) | `absurd`, or `nomatch h` |
| for all x, P x | `∀ x, P x` | a function `fun x => …` | apply it: `h 5` |
| exists x, P x | `∃ x, P x` | a witness and proof `⟨5, hp⟩` | unpack: `obtain ⟨x, hx⟩ := h` |
| a equals b | `a = b` | `rfl` if both compute equal | rewrite with it (`rw`) |
| P iff Q | `P ↔ Q` | `⟨fun hp => …, fun hq => …⟩` | `h.mp`, `h.mpr` |

## 2.3 Proofs as programs

These are complete proofs written as plain terms ("term mode"). Read each one as a program and check the types line up.

```lean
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
```

The last line is the contrapositive, and it is a one-line program: given a proof of `P`, feed it to `hpq` to get `Q`, then feed that to `hnq` to get `False`.

`variable (P Q R : Prop)` declares names that every following declaration may use as extra arguments. It saves writing `(P Q R : Prop)` on every line.

## 2.4 Quantifiers: guarantees and exploits

A proof of `∀ x, P x` is a function that, given any `x`, returns a proof of `P x`. A proof of `∃ x, P x` is a concrete witness together with a proof that it works.

```lean
example : ∀ n : Nat, n + 0 = n := fun _ => rfl
example : ∃ n : Nat, n * n = 49 := ⟨7, rfl⟩
example (f : Nat → Nat) (h : ∀ x, f x = 0) : f 5 = 0 := h 5
```

Why does `n + 0 = n` hold by `rfl` but `0 + n = n` does not? Lean defines addition by recursion on the second argument, so `n + 0` computes to `n` immediately, while `0 + n` is stuck on the unknown `n`. Proving it needs induction ([03](./03-tactics.md)). The kernel only accepts what it can compute or what you prove.

For an auditor the two quantifiers have a direct reading:

- **`∀` is a guarantee.** "For every caller and amount, `withdraw` never sends more than the balance."
- **`∃` is a proof of concept.** "There exist inputs that drain the vault." Proving an `∃` statement *is* writing an exploit, checked by the kernel.

```lean
-- a model that forgot to revert
def withdrawBuggy (bal amt : Nat) : Nat := bal - amt

-- PoC: the model accepts a withdrawal Solidity would reject
example : ∃ bal amt : Nat, amt > bal ∧ withdrawBuggy bal amt = 0 :=
  ⟨0, 1, by decide, rfl⟩
```

The negation of a guarantee is an exploit: `¬ (∀ x, Safe x)` is equivalent to `∃ x, ¬ Safe x` (section 2.9 proves it). When a `∀` proof fails, flip it and look for the witness.

## 2.5 Equality

`a = b` is proved by `rfl` when both sides compute to the same value. Equalities chain and flip, and functions respect them:

```lean
example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := h1.trans h2
example (a b : Nat) (h : a = b) : b = a := h.symm
example (a b : Nat) (f : Nat → Nat) (h : a = b) : f a = f b := congrArg f h
```

## 2.6 Tactic mode, briefly

Writing terms by hand gets painful fast. `by` switches to tactic mode, where you build the proof step by step and the infoview shows what is left to prove (the *goal*). The same contrapositive proof:

```lean
example (hpq : P → Q) (hnq : ¬Q) : ¬P := by
  intro hp          -- goal: False, with hp : P in context
  apply hnq         -- goal: Q
  apply hpq         -- goal: P
  exact hp          -- done
```

Step through it in VS Code with the cursor at the end of each line and watch the goal change. Module 03 is entirely tactics; this module is about knowing what the goal *means*.

A tactic proof is not a different kind of proof. Tactics are programs that *build a term*, and the kernel checks that term exactly as if you had written it by hand. That is why a buggy tactic cannot make Lean accept a false theorem: the worst it can do is fail.

## 2.7 A first real property

"The fee never exceeds the amount" holds for every amount, so it needs a proof, not an evaluation:

```lean
def fee (amount : Nat) : Nat := amount * 30 / 10000

theorem fee_le (amount : Nat) : fee amount ≤ amount := by
  unfold fee   -- replace fee by its definition
  omega        -- linear arithmetic, including / by a constant
```

`omega` is a decision procedure for linear arithmetic over `Nat` and `Int`, including multiplication, division and modulo by numerals. It will be your most-used tactic.

## 2.8 Decidable statements

Some statements about concrete values can be settled by running code. For those, `decide` does the work:

```lean
example : 10 * 30 / 10000 = 0 := by decide
example : ∀ x : Fin 4, x.val < 4 := by decide   -- finitely many cases
```

`decide` fails on statements over all of `Nat`, since there are infinitely many cases to check. It succeeds on `Fin n` because there are only `n`. Module 03 uses this to test a conjecture on a small word size before you try to prove it for 256 bits.

## 2.9 Classical logic: from a failed guarantee to an exploit

Lean's core logic is *constructive*: to prove `∃ x, P x` you normally give the `x`. Lean also provides classical reasoning, through the axiom `Classical.choice`, which is one of the three standard axioms you will see in every `#print axioms` output.

```lean
-- every proposition is true or false
example (P : Prop) : P ∨ ¬P := Classical.em P

-- an exploit refutes a guarantee (no classical logic needed)
example (Safe : Nat → Prop) (h : ∃ x, ¬ Safe x) : ¬ ∀ x, Safe x :=
  fun hall => match h with
    | ⟨x, hx⟩ => hx (hall x)

-- a refuted guarantee has an exploit (classical)
example (Safe : Nat → Prop) (h : ¬ ∀ x, Safe x) : ∃ x, ¬ Safe x :=
  Classical.not_forall.mp h
```

The asymmetry matters in practice. An `∃` proof built by giving a witness is a usable PoC: you can read the witness off and write the Foundry test. An `∃` proved by classical reasoning tells you an exploit exists without telling you what it is. For a finding, always give the witness.

## 2.10 Implicit arguments

Arguments in braces `{}` are *implicit*: Lean works them out from the other arguments or from the goal.

```lean
theorem fee_le' {amount : Nat} : fee amount ≤ amount := fee_le amount

example : fee 5000 ≤ 5000 := fee_le'              -- amount inferred from the goal
example : fee 5000 ≤ 5000 := @fee_le' 5000        -- or given explicitly with @
example : fee 5000 ≤ 5000 := fee_le' (amount := 5000)
```

The rule this course follows: an argument that appears in a hypothesis (`h : withdraw bal amt = .ok r`) is implicit, because Lean can read it from `h`. Arguments you must choose are explicit.

## 2.11 Bool helpers and their Prop meaning

Contracts are full of helpers that return `bool`: `isOwner`, `isHealthy`, `canWithdraw`. In a model they return `Bool`, and a proof needs to know what `= true` *means*. Prove that once, as an `↔` lemma:

```lean
def isOwner (owner sender : Nat) : Bool := sender == owner

theorem isOwner_iff (owner sender : Nat) : isOwner owner sender = true ↔ sender = owner := by
  simp [isOwner]
```

Every later proof that meets `isOwner o s = true` rewrites it with `isOwner_iff` and continues with a plain equation. Writing the `↔` lemma also checks the helper: if `isHealthy` used `<` where the spec says `≤`, the `↔` lemma fails at the boundary.

## Exercises

The stubs are in [`Exercises/M02.lean`](../Exercises/M02.lean). Solve 2.1–2.4 twice: once as a term, once with tactics (`intro`, `exact`, `apply`, `constructor`, `cases`, `obtain`).

```lean
variable (P Q R : Prop) (α : Type) (p q : α → Prop)

-- 2.1 ★ chaining implications
example : (P → Q) → (Q → R) → P → R := sorry

-- 2.2 ★ distributing and over or
example : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := sorry

-- 2.3 ★ one De Morgan law (no classical logic needed)
example : ¬(P ∨ Q) → ¬P ∧ ¬Q := sorry

-- 2.4 ★★ moving through quantifiers
example : (∀ x, p x → q x) → (∃ x, p x) → ∃ x, q x := sorry
```

**2.5 ★★ Write the spec, not the proof.** Given the declarations below (in [`NoSorry/M02.lean`](../NoSorry/M02.lean)), write each English property as a Lean `Prop`. You do not need to prove them.

```lean
abbrev Address := Nat
structure Vault where
  owner  : Address
  feeBps : Nat
  bal    : Address → Nat

-- the contract's functions, assumed given
opaque withdraw  : Vault → Address → Nat → Except String Vault
opaque setFee    : Vault → Address → Nat → Except String Vault
```

- (a) `spec_a`: a successful withdrawal never increases the caller's balance.
- (b) `spec_b`: only the owner can change the fee: if `setFee v caller f` succeeds, then `caller = v.owner`.
- (c) `spec_c`: a successful withdrawal by `caller` leaves every other address's balance unchanged.
- (d) `spec_d`: the fee can never be set above 1000 bps.

`opaque` declares a function without a body. That is the point: you are writing what any correct implementation must satisfy, before looking at one.

**2.6 ★★ Your first kernel-checked PoC.** A vault mints shares with:

```lean
def sharesFor (assets totalAssets totalShares : Nat) : Nat :=
  if totalShares = 0 then assets else assets * totalShares / totalAssets
```

Prove that a positive deposit can mint zero shares:

```lean
example : ∃ assets totalAssets totalShares : Nat,
    assets > 0 ∧ totalShares > 0 ∧ sharesFor assets totalAssets totalShares = 0 := sorry
```

Then explain in one sentence how an attacker creates the state you chose. (This is the share-inflation attack. Module 06 proves the fix; Module 08 shows it in a real incident.)

**2.7 ★★★ Fee bounds.** Prove that for any `bps ≤ 10000`, `amount * bps / 10000 ≤ amount`. Hint: `omega` cannot multiply two variables, so first prove `amount * bps ≤ amount * 10000` with `Nat.mul_le_mul`, then finish with `omega`.

**2.8 ★ Refute a guarantee.** Prove that `withdrawBuggy` does not conserve value:

```lean
example : ¬ ∀ bal amt : Nat, withdrawBuggy bal amt + amt = bal := sorry
```

**2.9 ★ Bridge a Bool helper.** `canWithdraw` is given as `decide (amt ≤ bal)`. Prove:

```lean
theorem canWithdraw_iff (bal amt : Nat) : canWithdraw bal amt = true ↔ amt ≤ bal := sorry
```

**2.10 ★★ Specify approve.** [`NoSorry/M02.lean`](../NoSorry/M02.lean) also declares a `Token` with `bal` and `allow` fields and an opaque `approve : Token → Address → Address → Nat → Except String Token` (token, caller, spender, value). Write three specs: `approve_sets` (on success, `allow caller spender = value`), `approve_keeps_balances` (no balance changes), and `approve_frame` (every other allowance pair is unchanged). Getting "every other pair" right is the exercise.

## Audit lens

- **Specs are where the bugs are.** Exercise 2.5 is the most important one in this module. Writing (c) forces you to ask whether `withdraw` may touch anyone else's balance, for example by paying a fee recipient. If it does, the spec is false and you have found either a bug or an undocumented behaviour.
- **∀ for reports, ∃ for findings.** A verified guarantee goes in the report as a `∀` theorem. A finding goes in as an `∃` witness: a concrete state and call that breaks the property, which the client can turn straight into a Foundry test.
- **Watch the hypotheses.** `∀ x, x > 0 → Safe x` says nothing about `x = 0`. In audits, the hypotheses of a theorem are exactly the assumptions an attacker will try to violate.
- **Read the `Bool` helpers twice.** A helper and its `↔` lemma are a pair; a mismatch between `≤` and `<` at a boundary is a real, recurring lending bug.

---

Previous: [01 · Lean as a programming language](./01-lean-as-a-language.md) · Next: [02b · Type theory](./02b-type-theory.md), or skip ahead to [03 · The tactic toolkit](./03-tactics.md)
