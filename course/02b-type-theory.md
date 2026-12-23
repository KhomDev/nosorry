# 02b · Type theory: the foundation

**Prerequisites:** [02](./02-propositions-as-types.md). [01b](./01b-lean-syntax-in-depth.md) helps.

**This file covers:** what the kernel checks: terms and types, universes, dependent functions, inductive types and recursors, the connectives as inductive types, the two kinds of equality, why proofs are erased, the three axioms, quotients, decidability, and the path from a tactic script to a checked theorem.

**This file does not cover:** new tactics. You can do Modules 03–08 without this one; come back when you want to know *why* something works, or when you must defend a proof to someone who does not trust Lean.

Code: [`NoSorry/M02b.lean`](../NoSorry/M02b.lean) · Exercises: [`Exercises/M02b.lean`](../Exercises/M02b.lean) · Solutions: [explained](./solutions/02b-solutions.md), [compiled](../Solutions/M02b.lean)

---

Lean's logic is a *dependent type theory*, a version of the Calculus of Inductive Constructions. It has very few parts: functions, universes, inductive types, a notion of computation, and three axioms. Everything in this course, from `omega` to the reentrancy proofs, is compiled down to those parts before the kernel looks at it. This module goes through them one by one.

## 2b.1 Terms, types, contexts

The kernel answers one question: *does this term have this type?* It is written `Γ ⊢ t : T`, where the context `Γ` lists the variables in scope and their types. That line is also what the infoview shows: hypotheses above, `⊢`, goal below. A goal is a type, and proving it means finding a term.

```lean
#check fun (n : Nat) => n + 1       -- fun n => n + 1 : Nat → Nat
#check Nat                          -- Nat : Type
#check Nat.add_comm                 -- Nat.add_comm (n m : Nat) : n + m = m + n
```

A program, a type and a theorem name are all terms, and each has a type. There are only a few ways to build a term:

| Form | Example |
| --- | --- |
| variable | `n` |
| constant (a declared name) | `Nat.succ` |
| universe | `Prop`, `Type` |
| application | `f x` |
| function | `fun x => t` |
| function type | `(x : A) → B x`, also written `∀ x : A, B x` |
| let | `let x := v; t` |

The kernel's own data type adds number and string literals, a structure projection and some bookkeeping nodes to this list, and nothing else. A small language is easy to check, and that is the point.

## 2b.2 Universes

If every term has a type, then types have types too. Those are the *universes*.

```lean
#check Prop                         -- Prop : Type
#check Type                         -- Type : Type 1
#check Type 1                       -- Type 1 : Type 2
#check (Nat → Nat)                  -- Nat → Nat : Type
#check ((α : Type) → α → α)         -- (α : Type) → α → α : Type 1
#check (∀ α : Type, α = α)          -- ∀ (α : Type), α = α : Prop
```

- `Prop` is the universe of propositions.
- `Type` (short for `Type 0`) is the universe of ordinary data: `Nat`, `List Nat`, `Nat → Nat`.
- `Type 1` contains `Type`, and so on without end.

There is no "type of all types". If `Type : Type` were allowed, a version of Russell's paradox (Girard's paradox) would prove `False`. The endless ladder is the price of consistency.

`(α : Type) → α → α` is in `Type 1`, because it talks about all of `Type`. But `∀ α : Type, α = α` is in `Prop`, although it talks about just as much. That is a special rule: a function type whose *result* is a proposition is itself a proposition, however large the thing it quantifies over. The property is called *impredicativity*. It is why you can state "for every state type and every contract" without thinking about universe levels.

A definition can work at every level at once:

```lean
def ident.{u} {α : Type u} (a : α) : α := a

#eval ident 5                       -- 5
example : ident Nat = Nat := rfl
```

## 2b.3 Dependent function types

In most languages the result type of a function is fixed. In Lean it may depend on the *value* of the argument:

```lean
def Word (bits : Nat) : Type := Fin (2 ^ bits)

def maxWord : (bits : Nat) → Word bits :=
  fun bits => ⟨2 ^ bits - 1, Nat.sub_lt (Nat.two_pow_pos bits) Nat.one_pos⟩

#eval (maxWord 8).val               -- 255
#eval (maxWord 128).val == 2 ^ 128 - 1   -- true
```

`maxWord 8` and `maxWord 128` have different types. The type of `maxWord` is `(bits : Nat) → Word bits`, a *dependent function type*. The ordinary arrow is the special case where the result does not depend on the argument, and `∀` is the same construction with a proposition as the result:

```lean
example : (∀ _ : Nat, Nat) = (Nat → Nat) := rfl
```

So Lean has one function type, and it covers functions, implications and universal statements. That is why the same syntax, `h 5`, applies a function to an argument and a theorem to a case.

Dependent types can rule out a bug by construction. A `Vec α n` is a list whose length is part of its type:

```lean
inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  | cons : {n : Nat} → α → Vec α n → Vec α (n + 1)

def Vec.head {α : Type} {n : Nat} : Vec α (n + 1) → α
  | .cons a _ => a

def Vec.zipWith {α β γ : Type} (f : α → β → γ) : {n : Nat} → Vec α n → Vec β n → Vec γ n
  | _, .nil,       .nil       => .nil
  | _, .cons a as, .cons b bs => .cons (f a b) (Vec.zipWith f as bs)

def Vec.toList {α : Type} : {n : Nat} → Vec α n → List α
  | _, .nil       => []
  | _, .cons a as => a :: as.toList

def recipients : Vec Nat 2 := .cons 7 (.cons 9 .nil)
def amounts    : Vec Nat 2 := .cons 100 (.cons 50 .nil)

#eval (Vec.zipWith Prod.mk recipients amounts).toList    -- [(7, 100), (9, 50)]
```

`Vec.head` has no case for the empty vector, and none is missing: `nil` has type `Vec α 0`, which cannot be `Vec α (n + 1)`. `Vec.zipWith` cannot receive arrays of different lengths. In Solidity, a `batchTransfer(address[] to, uint256[] amounts)` needs `require(to.length == amounts.length)`. Here the type is that check.

## 2b.4 Inductive types and their recursors

An `inductive` declaration gives Lean four things: the type, its constructors, one *recursor*, and the rule for computing with it. The recursor is the only primitive way to use a value of the type. Pattern matching, structural recursion and the `induction` tactic are all translated into it.

```lean
inductive N where
  | zero
  | succ (n : N)

#check @N.rec
/- @N.rec : {motive : N → Sort u_1} →
  motive N.zero → ((n : N) → motive n → motive n.succ) → (t : N) → motive t -/
```

Read the type of `N.rec` slowly. The `motive` is what you want for each number. You give a result for `zero`, and a way to get from the result for `n` to the result for `n.succ`. You then have a result for every `t`.

If the motive returns data, this is recursion. If the motive returns a proposition, it is mathematical induction. **It is one rule.**

```lean
-- recursion written directly with the recursor of Nat
noncomputable def addRec (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun _ ih => Nat.succ ih) b

example (a : Nat) : addRec a 0 = a := rfl
example (a b : Nat) : addRec a (b + 1) = addRec a b + 1 := rfl

-- induction with the very same recursor, now with a Prop-valued motive
theorem zero_add' (n : Nat) : 0 + n = n :=
  Nat.rec (motive := fun k => 0 + k = k) rfl (fun _ ih => congrArg Nat.succ ih) n
```

(`noncomputable` only means that Lean generates no executable code for a bare recursor. The kernel computes with it, as the two `rfl` proofs show.)

**Which inductive types are allowed?** A constructor may not take a function *from* the type being defined. Lean rejects this:

```lean
/--
error: (kernel) arg #1 of 'NoSorry.M02b.Paradox.mk' has a non positive occurrence of the datatypes being declared
-/
#guard_msgs in
inductive Paradox where
  | mk (f : Paradox → False) : Paradox
```

The rule is called *strict positivity*, and it is a matter of consistency. If such a type existed, it would be a proposition equivalent to its own negation:

```lean
-- why it must be rejected: such a type would prove False
theorem paradox_of_iso (P : Prop) (mk : (P → False) → P) (un : P → (P → False)) : False :=
  have no : P → False := fun p => un p p
  no (mk no)
```

## 2b.5 The connectives are inductive types

The table in [02](./02-propositions-as-types.md#22-the-dictionary) had one row for each connective. None of them is built in. Each is an inductive type you could have written:

```lean
inductive MyAnd (P Q : Prop) : Prop where
  | intro (left : P) (right : Q)

inductive MyOr (P Q : Prop) : Prop where
  | inl (h : P)
  | inr (h : Q)

inductive MyFalse : Prop

inductive MyExists {α : Type} (P : α → Prop) : Prop where
  | intro (w : α) (h : P w)

inductive MyEq {α : Type} (a : α) : α → Prop where
  | refl : MyEq a a
```

The rules for using them now follow from the constructors:

- `MyAnd` has one constructor with two fields, so a proof can be taken apart into two proofs.
- `MyOr` has two constructors, so using one means handling two cases.
- `MyFalse` has no constructors, so using one means handling *zero* cases. That is why anything follows from `False`.
- `MyEq a` has one constructor, and it only produces `MyEq a a`. So in a match, `b` *becomes* `a`.

```lean
theorem MyFalse.elim' {P : Prop} (h : MyFalse) : P := nomatch h

-- Leibniz: equals may replace equals in any property
theorem MyEq.subst {α : Type} {a b : α} {P : α → Prop} (h : MyEq a b) (ha : P a) : P b :=
  match h with
  | .refl => ha

theorem MyEq.symm {α : Type} {a b : α} (h : MyEq a b) : MyEq b a :=
  h.subst (P := fun x => MyEq x a) .refl

theorem myEq_iff {α : Type} (a b : α) : MyEq a b ↔ a = b :=
  ⟨fun h => h.subst (P := fun x => a = x) rfl, fun h => h ▸ .refl⟩
```

`MyEq.subst` is what `rw` does. A rewrite is a match on an equality proof, with the goal as the property `P`.

## 2b.6 Inductive predicates and inversion

An inductive type may also be a family of propositions. Each constructor is a rule, and the predicate holds exactly when some finite tree of rules derives it. `Reachable` in [07](./07-traces-and-reentrancy.md) is one of these.

```lean
inductive Owes : Nat → Nat → Prop where
  | direct {a b : Nat} (h : b = a + 1) : Owes a b
  | via {a b c : Nat} (h₁ : Owes a b) (h₂ : Owes b c) : Owes a c

theorem Owes.lt {a b : Nat} (h : Owes a b) : a < b := by
  induction h with
  | direct h => omega
  | via _ _ ih₁ ih₂ => omega
```

Because the constructors are the *only* ways to derive the predicate, you can reason backwards from a derivation. There are two techniques:

- **Induction on the derivation**, as in `Owes.lt`: show that every rule preserves a property. To prove that something cannot be derived, find a property that every derivation has and this case lacks.
- **Inversion**, with `cases h`: ask which rule could have been used last. Rules that do not fit disappear, and if none fits, the goal is closed.

```lean
-- to refute a derivation, find a property that every derivation has
theorem no_self_debt (a : Nat) : ¬ Owes a a := fun h => Nat.lt_irrefl a h.lt

inductive Even : Nat → Prop where
  | zero : Even 0
  | step {n : Nat} (h : Even n) : Even (n + 2)

example : Even 4 := .step (.step .zero)
example : ¬ Even 3 := by
  intro h
  cases h with
  | step h1 => cases h1      -- no constructor can build `Even 1`
```

Applied to a contract, the first technique says "no sequence of calls reaches a bad state" and the second says "if this call succeeded, the caller must have been the owner".

## 2b.7 Definitional and propositional equality

Lean has two notions of "equal". The difference explains most surprising errors.

**Definitional equality** is what the kernel decides by computing. If `a` and `b` reduce to the same term, they are interchangeable everywhere, and `rfl` proves `a = b`. These are the reduction rules:

```lean
example : (fun x : Nat => x + 1) 2 = 3 := rfl                 -- β: apply the function
example : (let y := 2; y + 1) = 3 := rfl                      -- ζ: substitute the let
example (a b : Nat) : (a, b).1 = a := rfl                     -- projection
example (f : Nat → Nat) : (fun x => f x) = f := rfl           -- η for functions
example (p : Nat × Nat) : (p.1, p.2) = p := rfl               -- η for structures
example (P : Prop) (h₁ h₂ : P) : h₁ = h₂ := rfl               -- proof irrelevance

def triple (n : Nat) : Nat := 3 * n
example : triple 2 = 6 := rfl                                 -- δ: unfold, then compute
```

There is one more rule, ι: a match or recursor applied to a constructor reduces to the matching branch.

**Propositional equality** is the type `a = b`. It has a proof, which you may have to find.

```lean
example (n : Nat) : n + 0 = n := rfl
example (n : Nat) : 0 + n = n := Nat.zero_add n               -- `rfl` fails here
```

Addition is defined by recursion on its second argument. So `n + 0` reduces, while `0 + n` is stuck: the recursor waits for a constructor, and `n` is a variable. The equation is still true, and induction proves it, but it does not hold by computation.

This matters most when a type contains a value:

```lean
-- a type that mentions a number changes only by definitional equality …
example (α : Type) (n : Nat) (v : Vec α n) : Vec α (n + 0) := v
-- … a propositional equality must be used explicitly
def castVec {α : Type} {n : Nat} (v : Vec α n) : Vec α (0 + n) := (Nat.zero_add n).symm ▸ v
```

The `▸` moves `v` along the equation. Such casts then appear in your goals and get in the way, which is a practical reason to prefer plain types with separate theorems (1b.12).

Two notes for the curious. First, all proofs of one proposition are definitionally equal (*proof irrelevance*). Second, definitional equality in its full theoretical form is undecidable. The checker implements a large, terminating-in-practice part of it, so in rare cases it can reject a correct term. It is not a way to accept a wrong one [Likely: [discussion with Lean's developers](https://leanprover-community.github.io/archive/stream/113488-general/topic/unique.20typing.html)].

## 2b.8 Prop is erased: why an ∃ is not a function

Proofs do not exist at run time. Since any two proofs of a proposition count as equal, no program may behave differently depending on which proof it was given. So a proof of `∃ n, n > 5` cannot hand its witness to a program:

```lean
/--
error: type of theorem `NoSorry.M02b.notATheorem` is not a proposition
  (∃ n, n > 5) → Nat
-/
#guard_msgs in
theorem notATheorem (h : ∃ n : Nat, n > 5) : Nat := 6
```

The same rule stops a `def` that matches on an `∃` in order to return the number. You have three alternatives, and they are not equally strong:

```lean
-- data and proof: the witness can be computed with
def bigSig : { n : Nat // n > 5 } := ⟨6, by decide⟩
#eval bigSig.val                    -- 6

-- only a proof: the witness can be used to prove things …
theorem useWitness (h : ∃ n : Nat, n > 5) : ∃ m : Nat, m > 4 :=
  match h with
  | ⟨n, hn⟩ => ⟨n, Nat.lt_of_succ_lt hn⟩

-- … or pulled out by the axiom of choice, which gives a value nobody can run
noncomputable def pull (h : ∃ n : Nat, n > 5) : Nat := Classical.choose h
theorem pull_spec (h : ∃ n : Nat, n > 5) : pull h > 5 := Classical.choose_spec h
```

| Form | What you hold | Can you run it? |
| --- | --- | --- |
| `{ n // P n }` (subtype) | a number, and a proof about it | yes |
| `∃ n, P n` | a proof that such a number exists | only inside another proof |
| `Classical.choose h` | a name for *some* such number | no |

For a finding, this is the difference between "here is the input" and "an input exists". A PoC should be a definition you can `#eval`, plus a theorem about it.

## 2b.9 The three axioms

Everything so far is computation. Lean's library adds three axioms, and `#print axioms` lists the ones a theorem uses.

```lean
#check @propext                     -- @propext : ∀ {a b : Prop}, (a ↔ b) → a = b
#check @Classical.choice            -- @Classical.choice : {α : Sort u_1} → Nonempty α → α
#check @Quot.sound
```

- **`propext`**: propositions that imply each other are equal. It lets `simp` replace one proposition by an equivalent one.
- **`Quot.sound`**: related elements are equal in a quotient (2b.10). Function extensionality, the `funext` you use for mappings, is *proved* from it.
- **`Classical.choice`**: from a proof that a type has an element, obtain an element. Together with the other two it gives the law of excluded middle, a result known as Diaconescu's theorem.

```lean
theorem constructive (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩
theorem by_ext (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := funext h
theorem by_cases_on (P : Prop) (h : ¬¬P) : P := Classical.byContradiction h

/-- info: 'NoSorry.M02b.constructive' does not depend on any axioms -/
#guard_msgs in
#print axioms constructive

/-- info: 'NoSorry.M02b.by_ext' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms by_ext

/-- info: 'NoSorry.M02b.by_cases_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms by_cases_on
```

Is the whole system consistent? No system this strong can prove its own consistency. The known result is relative: Carneiro's analysis of Lean's type theory models it in standard set theory with a sequence of inaccessible cardinals, an assumption set theorists regard as mild [Certain: restated in [Lean4Lean](https://arxiv.org/abs/2403.14064)]. In practice, the three axioms are not where a contract proof goes wrong.

**An extra assumption is where it goes wrong.** One false hypothesis, or one false `axiom`, proves everything:

```lean
-- one false assumption proves everything
theorem poisoned (h : ∀ n : Nat, n - 1 + 1 = n) : False := absurd (h 0) (by decide)
theorem poisoned_anything (h : ∀ n : Nat, n - 1 + 1 = n) (bal : Nat) : bal > 10 ^ 30 :=
  (poisoned h).elim
```

"Subtracting 1 and adding 1 gives the same number" looks harmless, and it fails at 0. If it were declared as an `axiom`, every theorem in the project would be provable, and `#print axioms` would be the only place that showed it. As a hypothesis it is easier to see, but only if someone reads the hypotheses.

## 2b.10 Quotients

Sometimes two different values should count as the same: two transaction lists with the same net balances, two encodings of one message. A quotient makes them *equal*, and in exchange every function on the quotient must be proved to give the same answer for equivalent inputs.

```lean
-- two ledgers are the same if they agree on every balance they are asked about
structure Entry where
  who : Nat
  amt : Nat

def balanceOf (l : List Entry) (a : Nat) : Nat :=
  ((l.filter (·.who = a)).map (·.amt)).sum

def sameLedger (l₁ l₂ : List Entry) : Prop := ∀ a, balanceOf l₁ a = balanceOf l₂ a

def Ledger := Quot sameLedger

def Ledger.balance (l : Ledger) (a : Nat) : Nat :=
  Quot.lift (fun l => balanceOf l a) (fun _ _ h => h a) l
```

`Quot.lift` takes the function and the proof that it respects the relation. Without that proof the definition is rejected. In the other direction, `Quot.sound` turns "related" into "equal":

```lean
theorem order_is_irrelevant (x y : Entry) :
    (Quot.mk sameLedger [x, y] : Ledger) = Quot.mk sameLedger [y, x] := by
  apply Quot.sound
  intro a
  by_cases hx : x.who = a <;> by_cases hy : y.who = a <;>
    simp [balanceOf, hx, hy, Nat.add_comm]
```

That proof obligation deserves a name in audits. A signature scheme that accepts two encodings of one signature, or a mapping keyed by a non-canonical address string, is a function that fails to respect an equivalence. Signature malleability is a missing `Quot.lift` proof.

## 2b.11 Decidability and proof by reflection

`Decidable P` is a type class whose instance holds an answer, yes or no, together with the evidence that the answer is right. `if P then …` needs one, and `decide` works by evaluating it.

That gives a general technique, *reflection*: write a checker as an ordinary program, prove it correct once, and from then on prove facts by running it.

```lean
def allBelow (l : List Nat) (cap : Nat) : Bool := l.all (· < cap)

theorem allBelow_iff (l : List Nat) (cap : Nat) :
    allBelow l cap = true ↔ ∀ x ∈ l, x < cap := by
  simp [allBelow]

instance (l : List Nat) (cap : Nat) : Decidable (∀ x ∈ l, x < cap) :=
  decidable_of_iff _ (allBelow_iff l cap)

example : ∀ x ∈ [3, 1, 4, 1, 5], x < 10 := (allBelow_iff _ _).mp rfl
example : ∀ x ∈ [3, 1, 4, 1, 5], x < 10 := by decide
```

In the last two lines the proof is just `rfl` or `decide`: the kernel runs the checker, and `allBelow_iff` turns the result `true` into the statement. `omega` and `bv_decide` use the same idea on a larger scale. The remaining question is always *who runs the program*. With `decide`, it is the kernel. With `native_decide`, it is compiled code, which you then have to trust ([06.2](./06-overflow-and-rounding.md#62-bitvec-and-bit-blasting)).

## 2b.12 From tactics to the kernel

```mermaid
flowchart LR
    A["Source text"] --> B["Parser and macros"]
    B --> C["Elaborator<br/>implicit arguments, instances,<br/>coercions, tactics"]
    C --> D["Term<br/>fully explicit"]
    D --> E["Kernel<br/>type-checks the term"]
    E --> F["Environment<br/>accepted theorems"]
```

A tactic proof is a program whose output is a term. You can print it:

```lean
theorem swap_and (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  constructor
  · exact h.2
  · exact h.1

/--
info: theorem NoSorry.M02b.swap_and : ∀ (P Q : Prop), P ∧ Q → Q ∧ P :=
fun P Q h => ⟨h.right, h.left⟩
-/
#guard_msgs in
#print swap_and
```

Everything to the left of the kernel is untrusted. The elaborator, `simp`, `omega`, an AI model: any of them may be wrong, and the result is a rejected term, not a false theorem. The design has a name, the *de Bruijn criterion*: proofs are objects that a small independent program can check.

What remains to be trusted:

1. **The kernel's code.** It is small, but it is software. To reduce this risk, a proof can be checked again. `lake env leanchecker NoSorry.M05` replays every declaration of a compiled module through the kernel, starting from its imports, which also catches code that put something into the environment without checking it. The [Lean reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) describes stronger setups with checkers written independently of the official kernel [Certain: the command was run on this repository; the reference page is linked].
2. **The logic**, as in 2b.9.
3. **The statement.** The kernel guarantees that the term proves the type. Whether the type says what the client needs is outside its reach.
4. **`#eval` is not the kernel.** It runs compiled code, and a definition can be given a different compiled implementation. Treat `#eval` output as a test, and `rfl` or `decide` as a proof.

## Exercises

The stubs are in [`Exercises/M02b.lean`](../Exercises/M02b.lean).

**2b.1 ★ Predict the universe.** Without running Lean, give the type of each: `List Nat`; `List Type`; `Nat → Prop`; `∀ n : Nat, n = n`; `(α : Type) → List α`; `Prop → Prop`. Then check with `#check`. (No stub.)

**2b.2 ★ Appending vectors.** The type says the lengths add up. Why does `m + n` work here without a cast, and what would happen with `n + m`?

```lean
def Vec.append {α : Type} {n m : Nat} : Vec α n → Vec α m → Vec α (m + n) := sorry
```

**2b.3 ★★ Induction by hand.** Prove this with `Nat.rec` and an explicit motive, without tactics.

```lean
theorem succ_add' (a b : Nat) : (a + 1) + b = (a + b) + 1 := sorry
```

**2b.4 ★ Transitivity of your own equality.** Use only `MyEq.subst`.

```lean
theorem MyEq.trans {α : Type} {a b c : α} (h₁ : MyEq a b) (h₂ : MyEq b c) : MyEq a c := sorry
```

**2b.5 ★ Your own existential.** Show that it is the real one.

```lean
theorem myExists_iff {α : Type} (P : α → Prop) : MyExists P ↔ ∃ x, P x := sorry
```

**2b.6 ★★ Completeness of an inductive predicate.** `Owes.lt` showed that every derivation gives `a < b` (soundness). Prove the converse: the rules derive every such pair.

```lean
theorem Owes.of_lt {a b : Nat} (h : a < b) : Owes a b := sorry
```

**2b.7 ★★★ A function on a quotient.** Define posting an entry to a `Ledger`. You must prove that equal ledgers stay equal afterwards; `balanceOf_cons` is the lemma that makes it short.

```lean
theorem balanceOf_cons (e : Entry) (l : List Entry) (a : Nat) :
    balanceOf (e :: l) a = (if e.who = a then e.amt else 0) + balanceOf l a := sorry
def Ledger.post (e : Entry) : Ledger → Ledger := sorry
theorem Ledger.post_balance (e : Entry) (l : List Entry) (a : Nat) :
    (Ledger.post e (Quot.mk _ l)).balance a =
      (if e.who = a then e.amt else 0) + balanceOf l a := sorry
```

**2b.8 ★ A verified checker.** Each pair is (collateral, debt). Write a `Bool` checker for "debt is at most 80% of collateral in every position", prove it correct, and use it.

```lean
def allHealthy (l : List (Nat × Nat)) : Bool := sorry
theorem allHealthy_iff (l : List (Nat × Nat)) :
    allHealthy l = true ↔ ∀ p ∈ l, p.2 * 10 ≤ p.1 * 8 := sorry
example : ∀ p ∈ [(100, 80), (50, 10)], p.2 * 10 ≤ p.1 * 8 := sorry
```

## Audit lens

- **Ask who computed it.** `rfl` and `decide` mean the kernel did. `#eval`, `native_decide` and `bv_decide` mean compiled code did.
- **Hypotheses are local axioms.** `#print axioms` does not list them. A theorem with an impossible hypothesis is as empty as one that uses a false axiom; read the statement for both.
- **Put checks into types where the data cannot be bad, and into theorems where it can.** `Vec` suits arguments you construct yourself. Storage that an attacker can influence needs a plain type and an invariant.
- **An equivalence that is not respected is a bug class.** Whenever a contract treats two inputs as "the same", ask which functions must agree on them, and whether anyone proved it.

---

Previous: [02 · Propositions as types](./02-propositions-as-types.md) · Next: [03 · The tactic toolkit](./03-tactics.md)
