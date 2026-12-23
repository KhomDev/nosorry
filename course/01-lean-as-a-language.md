# 01 · Lean 4 as a programming language

**Prerequisites:** [00 · Start here](./00-start-here.md), Lean installed.

**This file covers:** values and types, functions, structures, inductive types, pattern matching, recursion, folds, failure as a value (`Option`, `Except`), mappings as functions, fixed-width numbers, type classes, namespaces, a first taste of proof.

**This file does not cover:** logic and proofs about variables. That is [02](./02-propositions-as-types.md).

Code: [`NoSorry/M01.lean`](../NoSorry/M01.lean) · Exercises: [`Exercises/M01.lean`](../Exercises/M01.lean) · Solutions: [explained](./solutions/01-solutions.md), [compiled](../Solutions/M01.lean)

---

Lean is a functional programming language first and a proof assistant second. Before you prove anything about a contract, you must be able to write the contract's logic as Lean code and run it. This module teaches exactly the subset you need.

Two ideas carry the whole module:

- **Everything is a value with a type, and nothing mutates.** A storage write is a function from the old state to a new state. You always hold both.
- **Every way to fail is a value too.** A revert is not an exception that escapes; it is a return value you must handle. Lean refuses to compile code that forgets a case.

## 1.1 Values, types and evaluation

Every expression has a type. `#eval` runs an expression; `#check` shows its type without running it.

```lean
#eval 2 + 3              -- 5
#check 2 + 3             -- 2 + 3 : Nat
#eval "vault" ++ "-v2"   -- "vault-v2"
#eval (7 : Int) - 10     -- -3
#eval true && false      -- false
```

The types you will use most:

| Type | Meaning | Solidity analogue |
| --- | --- | --- |
| `Nat` | Natural numbers 0, 1, 2, … with no upper bound | `uint256`, minus the bound |
| `Int` | Integers with no bounds | `int256`, minus the bound |
| `Bool` | `true` / `false`, computable | `bool` |
| `Prop` | Logical statements ([02](./02-propositions-as-types.md)) | none |
| `Fin n` | Naturals below `n`, arithmetic wraps modulo `n` | a bounded index |
| `UInt8` … `UInt64` | Machine words that wrap | `uintN` inside `unchecked` |
| `BitVec 256` | Exactly 256 bits, wrapping arithmetic | `uint256` / `int256` inside `unchecked`, Yul |

**The first audit trap.** Natural-number subtraction in Lean never fails. It stops at zero:

```lean
#eval (3 : Nat) - 5      -- 0, not an error
```

In Solidity 0.8, `3 - 5` on `uint256` reverts. A Lean model that writes `balance - amount` without first checking `amount ≤ balance` silently turns a revert into "balance becomes 0". Many broken models start here. Module [04](./04-modeling-contracts.md) shows how to model reverts properly.

## 1.2 Functions

`def` names a value or a function. Arguments go before the colon, the result type after it.

```lean
-- protocol fee of 30 basis points
def fee (amount : Nat) : Nat := amount * 30 / 10000

#eval fee 1_000_000      -- 3000
#eval fee 333            -- 0  (division rounds down)

-- anonymous functions
#eval (fun x => x * 2) 21   -- 42

-- a function returning a function (currying)
def addFee (bps : Nat) (amount : Nat) : Nat := amount + amount * bps / 10000
def addThirtyBps := addFee 30   -- partially applied
#eval addThirtyBps 10000         -- 10030
```

Note the second `#eval`: `fee 333` is 0. Rounding to zero on small amounts is a classic fee-bypass finding, and Lean shows it to you by plain evaluation.

A function of two arguments, `Nat → Nat → Nat`, is really a function that takes one `Nat` and returns a `Nat → Nat`. That is why `addFee 30` is a value on its own. You will use this constantly: `setKey m k` is "the mapping `m` with slot `k` about to be written".

## 1.3 Structures: the shape of contract state

A `structure` is a record with named fields. It is how you model a contract's storage.

```lean
structure Position where
  collateral : Nat
  debt       : Nat
  deriving Repr

def p : Position := { collateral := 1000, debt := 600 }

#eval p.debt                          -- 600
#eval { p with debt := p.debt + 50 }  -- { collateral := 1000, debt := 650 }
```

`{ p with debt := … }` builds a new record with one field changed. Lean values are immutable: "updating storage" always means returning a new state. This is what makes reasoning about state possible: you always have both the old and the new state in hand, so "the debt went up by exactly 50 and the collateral did not move" is a statement about two values you can name.

## 1.4 Inductive types and pattern matching

An `inductive` type lists every possible shape a value can have. Pattern matching handles each shape. Lean refuses to compile a match that misses a case, which is exactly the discipline an auditor wants.

```lean
inductive Role where
  | admin
  | minter
  | user
  deriving Repr, DecidableEq

def canMint : Role → Bool
  | .admin  => true
  | .minter => true
  | .user   => false
```

Constructors can carry data. This is how you describe the calls a user can make:

```lean
inductive Action where
  | deposit  (amount : Nat)
  | withdraw (amount : Nat)
  deriving Repr

def applyAction (bal : Nat) : Action → Nat
  | .deposit a  => bal + a
  | .withdraw a => bal - a        -- the trap from 1.1 again!

#eval applyAction 100 (.withdraw 30)   -- 70
#eval applyAction 100 (.withdraw 300)  -- 0  (a real contract would revert)
```

An `inductive` of calls is the contract's ABI, written so that the compiler checks you handled all of it. Add `emergencyWithdraw` to `Action` and every function that matches on `Action` stops compiling until you decide what it does.

## 1.5 Recursion and lists

Lists are built from `[]` (empty) and `x :: xs` (an element in front of a list). Functions on lists usually recurse on that shape, and Lean checks the recursion terminates.

```lean
def sumList : List Nat → Nat
  | []      => 0
  | x :: xs => x + sumList xs

#eval sumList [10, 20, 30]   -- 60

-- replay a list of actions from a starting balance
def replay (bal : Nat) : List Action → Nat
  | []        => bal
  | a :: rest => replay (applyAction bal a) rest

#eval replay 0 [.deposit 100, .withdraw 30, .deposit 5]   -- 75
```

`replay` is a tiny state machine: a start state plus a list of transactions. Module [07](./07-traces-and-reentrancy.md) grows it into a model of every possible transaction sequence.

**Termination is not decoration.** Lean accepts `replay` because the list gets shorter on every call. A function Lean cannot prove terminating is rejected (or must be marked `partial`, which makes it useless in proofs). [01b.7](./01b-lean-syntax-in-depth.md#1b7-recursion-and-termination) shows how to supply the proof yourself. On chain, the matching concern is gas: a loop that terminates can still be too long to run. Lean checks the first, not the second.

## 1.6 Failure as a value: Option and Except

Lean has no exceptions in pure code. A computation that can fail returns a value that says so.

- `Option α` is `some x` or `none`.
- `Except ε α` is `.ok x` or `.error e`. This is your model of `revert("reason")`.

```lean
def withdraw (bal amt : Nat) : Except String Nat :=
  if amt ≤ bal then .ok (bal - amt) else .error "insufficient balance"

#eval withdraw 100 30    -- Except.ok 70
#eval withdraw 100 300   -- Except.error "insufficient balance"
```

The `do` notation chains failing steps. The first `.error` stops everything, exactly like a revert unwinding a transaction:

```lean
def withdrawTwice (bal a b : Nat) : Except String Nat := do
  let bal ← withdraw bal a
  let bal ← withdraw bal b
  return bal

#eval withdrawTwice 100 30 50    -- Except.ok 20
#eval withdrawTwice 100 80 50    -- Except.error "insufficient balance"
```

Read `let bal ← withdraw bal a` as "run `withdraw`; if it reverted, stop here and return that revert; otherwise call the result `bal`". There is no way to use a value from a call that reverted. ([01b.10](./01b-lean-syntax-in-depth.md#1b10-do-notation-desugared) shows what `do` expands to.) In Solidity, a low-level `call` that returns `false` is exactly such a value, and forgetting to check it is a real bug class; in Lean you cannot forget.

## 1.7 Functions as mappings

A Solidity `mapping(address => uint256)` is, mathematically, a function from addresses to numbers where every key starts at 0. Model it exactly that way:

```lean
abbrev Address := Nat

def emptyMap : Address → Nat := fun _ => 0

-- m[k] = v, returning the new mapping
def setKey (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x = k then v else m x

def m1 := setKey (setKey emptyMap 1 100) 2 50
#eval m1 1   -- 100
#eval m1 2   -- 50
#eval m1 3   -- 0
```

`setKey` is the single most important definition in this course. Almost every storage write you model is a `setKey`, and Module [03](./03-tactics.md) teaches the two lemmas that make it easy to reason about.

Why not a list or a hash map? Because a function has a value at *every* key, just like a Solidity mapping, and because proofs about functions need no reasoning about how the data is stored. The price: you cannot iterate over a function or sum it. Module [05](./05-erc20-invariants.md) shows how real proofs handle "sum of all balances".

## 1.8 First taste of a proof

A `theorem` (or an unnamed `example`) is a statement plus a proof. For concrete values, Lean can check by computation:

```lean
example : sumList [10, 20, 30] = 60 := rfl            -- by definition
example : replay 0 [.deposit 100, .withdraw 30] = 70 := by decide
example : fee 333 = 0 := by decide
```

`rfl` says "both sides compute to the same value". `decide` runs a decision procedure on a concrete, finite question. Neither works once a variable appears (`fee x = …` for every `x`); that is what Modules 02 and 03 are for.

## 1.9 Folds: the state machine in one line

`replay` has a shape so common that the library names it: start with an accumulator, feed it each element in turn. That is `List.foldl`.

```lean
def replay' (bal : Nat) (actions : List Action) : Nat :=
  actions.foldl applyAction bal

#eval replay' 0 [.deposit 100, .withdraw 30, .deposit 5]   -- 75

-- a fold in the Except monad stops at the first revert
def runAll (bal : Nat) (amts : List Nat) : Except String Nat :=
  amts.foldlM withdraw bal

#eval runAll 100 [10, 20, 30]   -- Except.ok 40
#eval runAll 100 [10, 200, 30]  -- Except.error "insufficient balance"
```

`foldl step init calls` is how Module 07 defines "run this list of transactions". `foldlM` does the same with a step that can fail, which is what a sequence of transactions that may revert looks like (with one difference you will model in 07: on chain a reverted transaction does not stop *later* transactions; only the reverted one is undone).

## 1.10 Fixed-width numbers

`Nat` has no maximum. When the code you audit relies on wrapping (`unchecked`, assembly, packed slots), use a type that wraps:

```lean
#eval (250 : UInt8) + 10        -- 4   (wraps modulo 256)
#eval (0 : UInt8) - 1           -- 255
#eval (7 : Fin 10) + 5          -- 2   (Fin n also wraps modulo n)
#eval (255#8) + (1#8)           -- 0x00#8
```

`255#8` is the value 255 as an 8-bit `BitVec`. `BitVec 256` is the type for EVM words; Module [06](./06-overflow-and-rounding.md) is about choosing between `Nat` and `BitVec` and proving things about each.

## 1.11 Deriving and type classes

Some operations need a capability: printing a value needs `Repr`, `x == y` needs `BEq`, and `if x = y then …` needs `DecidableEq` (so that `=` on that type can be computed). Lean can write these for you with `deriving`:

```lean
structure Account where
  addr : Address
  bal  : Nat
  deriving Repr, DecidableEq, BEq

def alice : Account := { addr := 1, bal := 5 }

#eval alice == { addr := 1, bal := 5 }            -- true
#eval decide (alice = { addr := 1, bal := 6 })    -- false

instance : ToString Role where
  toString
    | .admin  => "ADMIN_ROLE"
    | .minter => "MINTER_ROLE"
    | .user   => "user"

#eval s!"granted {Role.minter}"   -- "granted MINTER_ROLE"
```

When Lean says `failed to synthesize Decidable (…)` or `failed to synthesize Repr …`, it is asking for one of these capabilities. Add the `deriving` clause and move on.

## 1.12 Namespaces

Names live in namespaces. Every module of this course is in its own (`NoSorry.M01`, `NoSorry.M02`, …), which is why each module can define its own `fee` or `Bank`.

```lean
namespace FeeV2
def fee (amount : Nat) : Nat := amount * 5 / 10000
end FeeV2

#eval fee 1_000_000         -- 3000
#eval FeeV2.fee 1_000_000   -- 500
```

`open FeeV2` would let you write `fee` for `FeeV2.fee`. The exercise files `open` the matching `NoSorry` module so you can use its definitions directly.

## 1.13 A tiny program

`#eval` can also run actions with effects, such as printing. You will use this for differential testing in [09](./09-real-ecosystem.md): run the same call sequence through your model and through Foundry, and compare.

```lean
def feeTable : IO Unit := do
  for amt in [333, 334, 10_000] do
    IO.println s!"fee {amt} = {fee amt}"

#eval feeTable
-- fee 333 = 0
-- fee 334 = 1
-- fee 10000 = 30
```

## Exercises

The stubs are in [`Exercises/M01.lean`](../Exercises/M01.lean).

**1.1 ★ Fee in basis points.** Define `feeBps (amount bps : Nat) : Nat` that returns `amount * bps / 10000`. Use `#eval` to find the largest `amount` for which `feeBps amount 30 = 0`. What does this mean for a protocol that charges 30 bps on every swap?

**1.2 ★ Health check.** Using `Position` from 1.3, define `isHealthy (p : Position) (ltvBps : Nat) : Bool` that is `true` when `debt * 10000 ≤ collateral * ltvBps`. Check it on `{ collateral := 1000, debt := 800 }` with `ltvBps := 8000` and `7999`.

**1.3 ★★ A failing state machine.** `Tx` is given in [`NoSorry/M01.lean`](../NoSorry/M01.lean):

```lean
inductive Tx where
  | mint (amt : Nat)
  | burn (amt : Nat)
  deriving Repr
```

Define `step (bal : Nat) : Tx → Except String Nat`, where `burn` reverts with `"burn exceeds balance"` if `amt > bal`. Then define `run (bal : Nat) : List Tx → Except String Nat` that applies every transaction and stops at the first error. Check that `run 0 [.mint 10, .burn 3, .burn 8]` is an error.

**1.4 ★★ Find the hidden revert.** Using `applyAction` from 1.4 (the version with plain `-`), write three `#eval` lines whose result differs from what the same sequence would do in Solidity 0.8. Then write `applyActionSafe : Nat → Action → Except String Nat` that reverts instead.

**1.5 ★★★ Two-level mappings.** Model `mapping(address => mapping(address => uint256)) allowance` as a function `Address → Address → Nat`. Define `setAllowance (m : Address → Address → Nat) (owner spender : Address) (v : Nat)` using `setKey` from 1.7 (hint: you only replace the inner map for `owner`). Check with `#eval` that setting `(1, 2)` leaves `(1, 3)` and `(2, 2)` unchanged.

**1.6 ★ Four subtractions.** Predict, then check with `#eval`: `(200 : UInt8) + 100`, `(0 : UInt8) - 1`, `(3 : Nat) - 5`, `(3 : Int) - 5`. For each, name the Solidity situation that behaves the same way, or say that none does.

**1.7 ★★ A batch transfer that wraps.** `uint256` arithmetic inside `unchecked` is arithmetic modulo 2^256. Define `batchTotal (cnt value : Nat) : Nat` as `cnt * value` modulo `2^256`, then find with `#eval` a `value > 0` for which `batchTotal 2 value = 0`. You have just rebuilt the core of a 2018 token exploit; [08](./08-real-incidents.md#83-beautychain-bec-april-2018-one-unchecked-multiplication) tells the story.

**1.8 ★★ A monadic fold.** Define `runFold (bal : Nat) (txs : List Tx) : Except String Nat` in one line with `List.foldlM` and your `step` from 1.3. Check on two inputs that it agrees with `run`.

## Audit lens

- **Every model choice is a claim about the code.** Choosing `Nat` subtraction claims "this never underflows". Choosing `Except` claims "this can revert, and the revert undoes everything". Choosing `Nat` over `BitVec 256` claims "this never overflows". Write each choice down; Module 04 turns that list into a report section.
- **Exhaustive matches are a checklist.** When you model a contract's external functions as an `inductive`, Lean forces every later definition and proof to handle every function. A forgotten `emergencyWithdraw` cannot hide.
- **Evaluation finds bugs before proof does.** Before trying to prove anything, `#eval` the model on edge cases: zero, one, the maximum, equal addresses, empty lists. You will often find the bug here, in seconds.

---

Previous: [00 · Start here](./00-start-here.md) · Next: [01b · Lean syntax in depth](./01b-lean-syntax-in-depth.md), or skip ahead to [02 · Propositions as types](./02-propositions-as-types.md)
