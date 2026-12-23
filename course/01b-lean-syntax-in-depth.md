# 01b · Lean syntax in depth

**Prerequisites:** [01](./01-lean-as-a-language.md).

**This file covers:** the grammar you need to read any Lean file: declarations, binders, precedence, dot notation, local definitions, pattern matching, termination, type classes, coercions, `do` notation and monad stacks, values that carry proofs, custom notation, options, and error messages.

**This file does not cover:** why the language is built this way. That is [02b](./02b-type-theory.md).

Code: [`NoSorry/M01b.lean`](../NoSorry/M01b.lean) · Exercises: [`Exercises/M01b.lean`](../Exercises/M01b.lean) · Solutions: [explained](./solutions/01b-solutions.md), [compiled](../Solutions/M01b.lean)

---

Module 01 taught the subset you need to write small models. This module teaches the rest of what you will meet when you read someone else's: EVMYulLean, Verity, the standard library. Read it once now, then use it as a reference.

It matters for security work for one reason. A theorem protects a client only if its *statement* says what you think it says, and the kernel does not check that. Misread a precedence rule, an implicit argument or a coercion, and you will sign off on a theorem about something else. Several sections below end with a statement that looks right and is not.

## 1b.1 Anatomy of a declaration

A Lean file is a list of commands. Most of them are declarations with the same five parts:

```text
def      scale   (amount : Nat) (bps : Nat := 30)   : Nat    := amount * bps / 10000
keyword  name    binders                              type      body
```

The binders are shorthand. A function with binders before the colon is the same function as one that takes them with `fun`:

```lean
def scale (amount : Nat) (bps : Nat := 30) : Nat := amount * bps / 10000

def scale' : Nat → Nat → Nat := fun amount bps => amount * bps / 10000

example : @scale = scale' := rfl

#check @scale               -- scale : Nat → optParam Nat 30 → Nat
#eval scale 10_000          -- 30
#eval scale 10_000 500      -- 500
#eval scale (bps := 500) (amount := 10_000)   -- 500
```

`(bps : Nat := 30)` is a default value, and any argument can be passed by name. The `@` in front of a name switches off every convenience and shows all arguments; you will use it to see what a function really takes.

| Keyword | Declares | Body visible to proofs? |
| --- | --- | --- |
| `def` | a function or value | yes, with `unfold` or `simp [f]` |
| `abbrev` | a `def` that Lean unfolds on sight; use it for type names such as `Address` | yes, automatically |
| `theorem` | a proof of a proposition | no; only its statement is used afterwards |
| `example` | an unnamed check | it is not stored |
| `structure`, `inductive` | a new type | constructors and fields are public |
| `class`, `instance` | a capability and a provider of it (1b.8) | yes |
| `opaque` | a constant whose body is hidden | no |
| `axiom` | a statement accepted without proof | there is no body; it appears in `#print axioms` |

`theorem` hiding its body is deliberate. Two proofs of the same statement are interchangeable, so nothing may depend on which one you wrote.

## 1b.2 The four kinds of binder

| Binder | Name | Who supplies the argument |
| --- | --- | --- |
| `(x : α)` | explicit | you |
| `{x : α}` | implicit | Lean, by unification with the other arguments or the goal |
| `[inst : C α]` | instance | Lean, by searching the declared instances (1b.8) |
| `⦃x : α⦄` | strict implicit | Lean, but only once a later explicit argument is given |

```lean
def pick {α : Type} (useFirst : Bool) (a b : α) : α := if useFirst then a else b

#eval pick true 1 2                   -- 1
#eval pick (α := Int) true 1 2        -- 1
#eval @pick Int false 1 2             -- 2

def showTwice {α : Type} [ToString α] (a : α) : String := s!"{a}{a}"

#eval showTwice 42                    -- "4242"
```

**A trap worth knowing: auto-bound names.** By default, Lean turns an unknown name in a signature into a new implicit variable. That is convenient for `α`. It is dangerous for typos:

```lean
-- `Adress` is misspelled, so Lean invents an implicit type of that name
theorem typo_is_generic (x : Adress) : x = x := rfl

#check @typo_is_generic     -- @typo_is_generic : ∀ {Adress : Sort u_1} (x : Adress), x = x
```

The theorem compiles, and it says nothing about addresses: it is about every type. Section 1b.14 shows the option that turns this into an error. When you review Lean code, run `#check @name` on the final theorems and look for implicit arguments nobody wrote.

## 1b.3 Reading expressions: application and precedence

Function application is written with a space and binds tighter than every operator.

```lean
def double (n : Nat) : Nat := 2 * n

#eval double 3 + 1          -- 7
#eval double (3 + 1)        -- 8
#eval double <| 3 + 1       -- 8
#eval 3 + 1 |> double       -- 8
#eval [1, 2, 3].map (· + 1)   -- [2, 3, 4]
#eval [1, 2, 3].map double |>.foldl (· + ·) 0   -- 12
```

`f <| x` means `f (x)` with everything to the right as the argument. `x |> f` is the same with the argument first. `(· + 1)` is short for `fun x => x + 1`; each `·` is one argument.

The logical symbols, from tightest to loosest: `¬`, then `=`, `<`, `≤` (comparisons bind tighter than `¬`, so `¬ a = b` is `¬ (a = b)`), then `∧`, `∨`, `→`, `↔`. Arrows associate to the right. `∀`, `∃` and `fun` extend as far to the right as they can.

```lean
example (P Q R : Prop) : (P ∧ Q → R) = ((P ∧ Q) → R) := rfl
example (P Q R : Prop) : (P → Q → R) = (P → (Q → R)) := rfl
example (P Q : Prop) : (¬P ∧ Q) = ((¬P) ∧ Q) := rfl
example (P : Nat → Prop) (Q : Prop) : (∀ x, P x → Q) = (∀ x, (P x → Q)) := rfl
```

The last line is the one that causes real misreadings. Compare these two statements, which differ only in where the parentheses are:

```lean
-- the parentheses change the meaning: "if every x is large" against "for every x that is large"
example : (∀ x : Nat, x > 5) → False := fun h => absurd (h 0) (by decide)
example : ¬ ∀ x : Nat, (x > 5 → False) := fun h => h 6 (by decide)
```

The first assumes that *every* number is greater than 5, which is false, so the implication holds for free. The second is about each number separately. When a hypothesis contains a quantifier, check whether the parentheses close before the arrow.

## 1b.4 Dot notation

If `p : Pool`, then `p.price 1000` means `Pool.price p 1000`: Lean looks in the namespace named after the *type* of `p` and passes `p` as the first explicit argument of that type.

```lean
structure Pool where
  assets : Nat
  shares : Nat
  deriving Repr, DecidableEq

def Pool.price (p : Pool) (scale : Nat) : Nat := p.assets * scale / p.shares
def Pool.donate (p : Pool) (amt : Nat) : Pool := { p with assets := p.assets + amt }

def pool0 : Pool := { assets := 100, shares := 100 }

#eval pool0.price 1000                    -- 1000
#eval (pool0.donate 50).price 1000        -- 1500
#eval pool0 |>.donate 50 |>.donate 50 |>.price 1000   -- 2000
```

When the expected type is known, a leading dot leaves out the namespace, and angle brackets build a structure from its fields in order:

```lean
def emptyPool : Pool := ⟨0, 0⟩
def other : Pool := .mk 5 5
```

**The lookup uses the full name of the type.** Inside `namespace Exercises.M01b`, a new `def Pool.fee` is really `Exercises.M01b.Pool.fee`, while the type is `NoSorry.M01b.Pool`. Then `pool0.fee` fails with "invalid field". Either call it as a plain function or define it in the type's own namespace.

## 1b.5 Local definitions: let, have, where

`let` names an intermediate value. `where` attaches helper functions after the body, and they become real declarations you can state lemmas about.

```lean
def quote (reserveIn reserveOut amountIn : Nat) : Nat :=
  let withFee := amountIn * 997
  let num := withFee * reserveOut
  let den := reserveIn * 1000 + withFee
  num / den

#eval quote 1000 1000 100     -- 90

def average (l : List Nat) : Option Nat :=
  if l.isEmpty then none else some (total l / l.length)
where
  total : List Nat → Nat
    | []      => 0
    | x :: xs => x + total xs

#eval average [10, 20, 60]    -- some 30
#eval average []              -- none
#check @average.total         -- average.total : List Nat → Nat
```

`have` is the third form. It introduces a *proof* or a value whose definition is then forgotten: after `let x := 5`, later steps know `x` is 5; after `have x : Nat := 5`, they know only that `x` is some `Nat`. Use `have` for facts, `let` for data.

## 1b.6 Pattern matching in depth

A match can inspect several values at once, look inside constructors, group alternatives, and use `_` for "anything". Clauses are tried from top to bottom, so order carries meaning.

```lean
inductive Call where
  | transfer (to amt : Nat)
  | approve (spender amt : Nat)
  | pause
  deriving Repr, DecidableEq

-- several arguments, nested patterns, a wildcard, and an alternative
def risk : Bool → Call → Nat
  | true,  .pause          => 0
  | false, .pause          => 3
  | _,     .transfer 0 _   => 2
  | _,     .transfer _ 0
  | _,     .approve _ 0    => 0
  | _,     _               => 1

#eval risk false .pause               -- 3
#eval risk true (.transfer 0 0)       -- 2
#eval risk true (.approve 7 0)        -- 0
```

`risk true (.transfer 0 0)` is 2, not 0: the clause for the zero address comes first. In a model, that is the same question as the order of `require` statements.

A wildcard also has a cost. If you add a constructor `rescue` to `Call`, the last clause of `risk` accepts it silently. **In models of a contract's external functions, write every constructor out** and let the compiler tell you what you forgot (1b.15 shows the error).

Two more forms are common. `match h : e with` keeps the equation `h : e = pattern`, so the branch can use it in a proof. `if let` handles one pattern and an `else`:

```lean
-- `match h : e with` keeps the equation, so later code can use it
def firstBig (l : List Nat) : Option { x : Nat // x ∈ l ∧ x > 100 } :=
  match h : l.find? (· > 100) with
  | none   => none
  | some x => some ⟨x, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

#eval (firstBig [5, 200, 300]).map (·.val)   -- some 200

def amountOf (c : Call) : Nat :=
  if let .transfer _ amt := c then amt else 0

#eval amountOf (.transfer 1 9)        -- 9
#eval amountOf .pause                 -- 0
```

## 1b.7 Recursion and termination

Lean accepts a recursive definition only with evidence that it stops. If that were not required, a definition such as `f n = f n + 1` would give `0 = 1`, and every theorem with it.

There are three ways to supply the evidence.

**Structural recursion.** The recursive call is on a direct part of the input, such as `xs` in `x :: xs`. Lean finds it on its own.

**Well-founded recursion.** You name a measure with `termination_by`, and prove with `decreasing_by` that it drops on each call. The branch condition must be named (`if h : …`) so that the proof can use it.

```lean
def digits (n : Nat) : Nat :=
  if h : n < 10 then 1 else 1 + digits (n / 10)
termination_by n
decreasing_by omega

#eval digits 1_000_000      -- 7

-- `digits` compiles to well-founded recursion, so unfolding is by lemma, not by `rfl`
example : digits 42 = 2 := by simp [digits]
```

These definitions are sealed against computation inside proofs: `rfl` and `decide` do not unfold them, while `simp [digits]` and `unfold digits` do. If a proof by `rfl` fails on a function that evaluates correctly, check for well-founded recursion first.

If the measure does not drop, the definition is rejected, and the message ends with the exact inequality that failed:

```lean
/--
error: fail to show termination for
  NoSorry.M01b.climb
with errors
failed to infer structural recursion:
Cannot use parameter n:
  failed to eliminate recursive application
    climb (n + 1)


failed to prove termination, possible solutions:
  - Use `have`-expressions to prove the remaining goals
  - Use `termination_by` to specify a different well-founded relation
  - Use `decreasing_by` to specify your own tactic for discharging this kind of goal
n : Nat
⊢ n + 1 < n
-/
#guard_msgs in
def climb (n : Nat) : Nat := climb (n + 1)
```

`#guard_msgs` is a test: the build fails unless the command below it produces exactly the message in the comment. Every error message in this course is checked that way.

**Fuel.** Add a step budget and recurse on that. The function is total, and `none` means "ran out". This is how executable EVM models handle loops, and it has the same shape as gas:

```lean
-- fuel: a step budget makes any loop structural, and models gas
def collatz (fuel n : Nat) : Option Nat :=
  match fuel with
  | 0        => none
  | fuel + 1 =>
    if n ≤ 1 then some 0
    else (collatz fuel (if n % 2 = 0 then n / 2 else 3 * n + 1)).map (· + 1)

#eval collatz 200 27        -- some 111
#eval collatz 50 27         -- none
```

The fourth option, `partial def`, skips the proof. The function runs, but it is opaque to proofs. Use it for scripts, never for a model.

## 1b.8 Type classes

A type class is a structure of operations that Lean finds by type. `class` declares the capability, `instance` provides it, and `[Asset α]` in a signature asks for it.

```lean
class Asset (α : Type) where
  zero : α
  add  : α → α → α

instance : Asset Nat where
  zero := 0
  add  := (· + ·)

instance {α β : Type} [Asset α] [Asset β] : Asset (α × β) where
  zero := (Asset.zero, Asset.zero)
  add  := fun x y => (Asset.add x.1 y.1, Asset.add x.2 y.2)

def total {α : Type} [Asset α] (l : List α) : α := l.foldl Asset.add Asset.zero

#eval total [1, 2, 3]                       -- 6
#eval total [(1, 10), (2, 20), (3, 30)]     -- (6, 60)
```

Lean built the instance for `Nat × Nat` by itself: the goal `Asset (Nat × Nat)` matches the second instance, which leaves two goals `Asset Nat`, and the first instance solves both. That backward search is all that instance resolution is. "Failed to synthesize" means the search ended without an answer.

A class can also demand laws. An instance must then *prove* them, and anything proved from the laws holds for every instance:

```lean
-- a class can carry laws; an instance must then prove them
class LawfulAsset (α : Type) extends Asset α where
  zero_add  : ∀ a : α, add zero a = a
  add_comm  : ∀ a b : α, add a b = add b a
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)

instance : LawfulAsset Nat where
  zero_add  := Nat.zero_add
  add_comm  := Nat.add_comm
  add_assoc := Nat.add_assoc

-- proved once, for every lawful asset
theorem swap_last {α : Type} [LawfulAsset α] (a b c : α) :
    Asset.add (Asset.add a b) c = Asset.add (Asset.add a c) b := by
  rw [LawfulAsset.add_assoc, LawfulAsset.add_comm b c, ← LawfulAsset.add_assoc]
```

This is the formal version of "any ERC-20 that behaves like this". A lending pool verified against a lawful token class is safe for lawful tokens, and the class is the exact list of what you assumed. A fee-on-transfer token is one for which the instance cannot be written.

Everything overloaded in Lean is a type class: `+` is `HAdd`, `==` is `BEq`, `if P` needs `Decidable P`, numerals use `OfNat`, `#eval` uses `Repr` or `ToString`. So the meaning of `a + b` depends on the instance. On `Nat` it is exact; on `UInt8` it wraps.

## 1b.9 Numerals, coercions, and where the subtraction happens

A numeral has no fixed type: `5` becomes whatever type the context asks for, and `Nat` if nothing does. When a `Nat` appears where an `Int` is expected, Lean inserts a coercion, shown as `↑`. *Where* it inserts it decides the result:

```lean
#eval ((3 : Nat) - (5 : Nat) : Int)        -- -2
#eval (((3 : Nat) - (5 : Nat) : Nat) : Int)   -- 0

def pnlWrong (value cost : Nat) : Int := Int.ofNat (value - cost)
def pnl      (value cost : Nat) : Int := (value : Int) - (cost : Int)

#eval pnlWrong 80 100       -- 0
#eval pnl 80 100            -- -20

theorem pnlWrong_never_negative (value cost : Nat) : 0 ≤ pnlWrong value cost :=
  Int.natCast_nonneg _
```

In the first line the coercion goes onto each operand, so the subtraction happens in `Int`. In the second it happens in `Nat`, truncates to 0, and is converted afterwards.

`pnlWrong` is a model bug with a theorem attached. "Profit is never negative" is true of the model, checked by the kernel, and useless. The rule: convert first, then subtract. In the infoview, `↑(a - b)` and `↑a - ↑b` are different claims.

## 1b.10 do notation, desugared

`do` is notation for a chain of `>>=` (called *bind*). For `Except`, bind means "if the first step failed, return that error; otherwise pass its value on".

| You write | It means |
| --- | --- |
| `let x ← e` then `rest` | `e >>= fun x => rest` |
| `let x := e` then `rest` | an ordinary `let` |
| `e` alone on a line | `e >>= fun _ => rest` |
| `return e` | `pure e`, and leave the block |
| `throw e` | fail with `e` |
| `let mut x := e`, `x := …`, `for`, `if` without `else` | the same chain, with `x` passed along as an extra value |

```lean
def checkedSub (a b : Nat) : Except String Nat :=
  if b ≤ a then .ok (a - b) else .error "underflow"

def settle (bal fee amt : Nat) : Except String Nat := do
  let afterFee ← checkedSub bal fee
  let rest ← checkedSub afterFee amt
  return rest

def settle' (bal fee amt : Nat) : Except String Nat :=
  checkedSub bal fee >>= fun afterFee =>
  checkedSub afterFee amt >>= fun rest =>
  pure rest

theorem settle_eq (bal fee amt : Nat) : settle bal fee amt = settle' bal fee amt := by
  simp [settle, settle']
```

One lemma is enough to reason about any such chain: a bind succeeds exactly when both halves do.

```lean
theorem bind_ok_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]
```

`mut` does not introduce mutation. Lean rewrites the loop into a fold whose accumulator holds the mutable variables, so you can still prove things about it.

```lean
def sumEven (l : List Nat) : Nat := Id.run do
  let mut acc := 0
  for x in l do
    if x % 2 = 1 then continue
    acc := acc + x
  return acc

#eval sumEven [1, 2, 3, 4]      -- 6
```

## 1b.11 Monad stacks: does a revert roll back?

Contract models often combine state and failure: `StateT σ m` adds a state of type `σ` to the monad `m`, and `ExceptT ε m` adds errors. The order in which they are stacked decides what happens to the state after an error.

```lean
-- state outside, errors inside: a failure returns no state at all
abbrev Tx (σ α : Type) := StateT σ (Except String) α

-- errors outside, state inside: a failure returns the state reached so far
abbrev Leaky (σ α : Type) := ExceptT String (StateM σ) α

def payTx (amt : Nat) : Tx Nat Unit := do
  modify (· + amt)
  if amt > 10 then throw "limit"

def payLeaky (amt : Nat) : Leaky Nat Unit := do
  modify (· + amt)
  if amt > 10 then throw "limit"

#eval ((payTx 50).run 100).toOption.map (·.2)     -- none
#eval ((payTx 5).run 100).toOption.map (·.2)      -- some 105
#eval ((payLeaky 50).run.run 100).2               -- 150
```

Unfold the types and the difference is visible:

```text
Tx σ α      =  σ → Except String (α × σ)        error: no state comes back
Leaky σ α   =  σ → (Except String α) × σ        error: the state comes back, changed
```

The body of the two functions is identical. Under `Leaky`, a payment that failed on the limit still moved the balance from 100 to 150. The EVM discards a reverted call's writes, so `Tx` is the right model of a transaction. **When you review a Lean contract model, expand the monad before you read a single function.** The `Leaky` order is right for something different: a log or a counter that survives failure, such as gas used.

A low-level `call`, or a Solidity `try`/`catch`, undoes the callee and lets the caller continue. In `Tx`, `try … catch` does exactly that:

```lean
-- try/catch around a call: the callee's writes vanish, the caller continues
def tryPay (amt : Nat) : Tx Nat Bool := do
  try
    payTx amt
    return true
  catch _ => return false

#eval ((tryPay 50).run 100).toOption     -- some (false, 100)
#eval ((tryPay 5).run 100).toOption      -- some (true, 105)
```

## 1b.12 Values that carry proofs

`{ x : α // P x }` is a *subtype*: a value together with a proof about it. You cannot build one without the proof, and you can always use it.

```lean
def U8 := { n : Nat // n < 2 ^ 8 }

def U8.ofNat? (n : Nat) : Option U8 :=
  if h : n < 2 ^ 8 then some ⟨n, h⟩ else none

def U8.add? (a b : U8) : Option U8 := U8.ofNat? (a.val + b.val)

#eval (U8.ofNat? 300).isSome                                   -- false
#eval ((U8.ofNat? 200).bind (·.add? ⟨50, by decide⟩)).map (·.val)    -- some 250

theorem U8.no_overflow (a : U8) : a.val ≤ 255 := by
  have h := a.property
  omega
```

A structure can carry a proof field in the same way. Then the property is part of the type, and no function that receives a `Rate` has to check it again:

```lean
structure Rate where
  bps : Nat
  ok  : bps ≤ 10_000

theorem Rate.fee_le (r : Rate) (amount : Nat) : amount * r.bps / 10_000 ≤ amount := by
  have h := Nat.mul_le_mul_left amount r.ok
  omega
```

Array access uses the same idea. `a[i]` needs a proof that `i` is in bounds, which Lean tries to find by itself. `a[i]?` returns an `Option`. `a[i]!` returns a default value when out of bounds, and prints an error at run time; keep it out of models, because proofs see only the default.

```lean
#eval #[10, 20, 30][1]          -- 20
#eval #[10, 20, 30][7]?         -- none

def lastOf (a : Array Nat) (h : 0 < a.size) : Nat := a[a.size - 1]

#eval lastOf #[4, 5, 6] (by decide)    -- 6
```

Two styles follow from this. In the *intrinsic* style, invariants are in the types (`Rate`), so bad states cannot be written. In the *extrinsic* style, types are plain and invariants are separate theorems. This course uses the extrinsic style for contract state, because a contract's storage really can hold bad values, and whether it does is the question.

## 1b.13 Your own notation and tactics

```lean
def setKey (m : Nat → Nat) (k v : Nat) : Nat → Nat := fun x => if x = k then v else m x

scoped notation m "[" k " ↦ " v "]" => setKey m k v

example (m : Nat → Nat) : (m[3 ↦ 7]) 3 = 7 := by simp [setKey]
```

`scoped` limits the notation to files that `open` this namespace. `macro` gives a name to a tactic script you keep repeating:

```lean
macro "storage" : tactic =>
  `(tactic| (simp only [setKey]; repeat' split) <;> simp_all)

example (m : Nat → Nat) (a b v w : Nat) (h : a ≠ b) :
    (m[a ↦ v][b ↦ w]) a = v := by storage
```

Custom notation makes a specification shorter, and it can also hide what it says. Nothing stops a file from giving `≤` or `+` a new local meaning. When you review a proof, put the cursor on unfamiliar symbols, and set `set_option pp.notation false` to see the terms without any notation.

## 1b.14 Sections, variables, options

`variable` declares arguments shared by the declarations that follow, up to the end of the `section`. A declaration receives only the variables it mentions, and they are real arguments, as `#check` shows:

```lean
section Conservation
variable {σ : Type} (measure : σ → Nat)

def Conserves (f : σ → σ) : Prop := ∀ s, measure (f s) = measure s

theorem Conserves.comp {f g : σ → σ} (hf : Conserves measure f) (hg : Conserves measure g) :
    Conserves measure (g ∘ f) := fun s => (hg (f s)).trans (hf s)
end Conservation

#check @Conserves     -- @Conserves : {σ : Type} → (σ → Nat) → (σ → σ) → Prop
```

`set_option name value in` changes a setting for one command. This is the option from 1b.2, which turns the typo into an error:

```lean
set_option autoImplicit false in
/--
error: Unknown identifier `Adress`

Note: It is not possible to treat `Adress` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
-/
#guard_msgs in
example (x : Adress) : x = x := rfl
```

| Option | Use it for |
| --- | --- |
| `autoImplicit false` | unknown names are errors; set it for a whole project in the lakefile |
| `pp.all true`, `pp.explicit true` | printing every implicit argument when two terms look equal and are not |
| `pp.notation false` | seeing through custom notation |
| `maxHeartbeats n` | allowing a slow proof more time; often a sign the proof needs splitting |
| `diagnostics true` | seeing what Lean unfolded and which instances it tried |

## 1b.15 Error messages

| Message | What it usually means | What to do |
| --- | --- | --- |
| `Type mismatch … has type … but is expected to have type` | the term is fine, but not here | compare the two types; if they look identical, use `pp.explicit` |
| `failed to synthesize …` | no instance found | add `deriving`, or an instance, or a type annotation |
| `Unknown identifier` | wrong name, missing `open` or `import` | try `#check` on the full name |
| `Invalid field` | dot notation looked in the wrong namespace (1b.4) | call the function by name |
| `unsolved goals` | the tactic block ended too early | read the goal that is printed |
| `omega could not prove the goal` | a fact is missing, or a product of variables is involved | read the counterexample it prints: it is a candidate exploit |
| `Missing cases` | a match does not cover a constructor | handle it; do not add a wildcard |
| `fail to show termination` | no measure was found | `termination_by` (1b.7) |

```lean
  Decidable (∀ (n : Nat), n + 0 = n)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
example : ∀ n : Nat, n + 0 = n := by decide

/--
error: Missing cases:
Call.pause
-/
#guard_msgs in
def onlyTwo : Call → Nat
  | .transfer _ a => a
  | .approve _ a  => a
```

The first is the message you get when you ask `decide` about infinitely many numbers. The second is Lean telling you that a model forgot an entry point.

## Exercises

The stubs are in [`Exercises/M01b.lean`](../Exercises/M01b.lean).

**1b.1 ★ Associativity of →.** `P ∧ Q → R` and `P → Q → R` say the same thing. This is why Lean theorems list hypotheses one after another instead of joining them with `∧`.

```lean
example (P Q R : Prop) : (P ∧ Q → R) ↔ (P → Q → R) := sorry
```

**1b.2 ★ Pattern matching.** Define `spends c cap`, which is `true` when the call `c` transfers or approves more than `cap`. Write out every constructor; do not use a wildcard for `pause`.

```lean
def spends : Call → Nat → Bool := sorry
```

**1b.3 ★★ Well-founded recursion.** Define `halvings n`, the number of times `n` can be halved (rounding down) before it reaches 1 or 0. You need `termination_by` and a named condition.

```lean
def halvings (n : Nat) : Nat := sorry
example : halvings 8 = 3 := sorry
```

**1b.4 ★★ A lawful instance for pairs.** Show that if two assets are lawful, so is a portfolio of both.

```lean
instance {α β : Type} [LawfulAsset α] [LawfulAsset β] : LawfulAsset (α × β) where
  zero_add  := sorry
  add_comm  := sorry
  add_assoc := sorry
```

**1b.5 ★★ Reasoning through do notation.** Use `settle_eq` and `bind_ok_iff`, not a full unfolding.

```lean
theorem settle_ok {bal fee amt r : Nat} (h : settle bal fee amt = .ok r) :
    r + fee + amt = bal := sorry
```

**1b.6 ★★ The leaky monad keeps the write.** Prove that `payLeaky` changes the state whether or not it fails.

```lean
theorem payLeaky_state (amt s : Nat) : ((payLeaky amt).run.run s).2 = s + amt := sorry
```

**1b.7 ★★ Checked subtraction on U8.** Return `none` on underflow. Which part of your definition uses the proof inside `a`?

```lean
def subU8 (a b : U8) : Option U8 := sorry
theorem subU8_spec {a b c : U8} (h : subU8 a b = some c) : c.val + b.val = a.val := sorry
```

**1b.8 ★ Your own notation.** Use `funext` and the `storage` tactic from 1b.13.

```lean
example (m : Nat → Nat) (k v w : Nat) : (m[k ↦ v][k ↦ w]) = m[k ↦ w] := sorry
```

## Audit lens

- **Read the statement with `#check @name`.** It shows every implicit argument, including ones that a typo created.
- **Look at where the coercion is.** `↑(a - b)` in a theorem about profit, debt or a price difference is a finding about the model.
- **Expand the monad.** Whether errors keep or drop the state is decided in one line at the top of the file, and every later theorem depends on it.
- **Wildcards hide new functions.** A `_` clause in a match over external calls is the formal version of a missing access-control check: it is where the function added next month will land.

---

Previous: [01 · Lean as a programming language](./01-lean-as-a-language.md) · Next: [02 · Propositions as types](./02-propositions-as-types.md)
