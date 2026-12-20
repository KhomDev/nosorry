/-
Module 1 · Lean 4 as a programming language
Every code block of course/01-lean-as-a-language.md lives in this file and is compiled by CI.
-/
namespace NoSorry.M01

-- 1.1 Values, types and evaluation

#eval 2 + 3              -- 5
#check 2 + 3             -- 2 + 3 : Nat
#eval "vault" ++ "-v2"   -- "vault-v2"
#eval (7 : Int) - 10     -- -3
#eval true && false      -- false

#eval (3 : Nat) - 5      -- 0, not an error

-- 1.2 Functions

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

-- 1.3 Structures

structure Position where
  collateral : Nat
  debt       : Nat
  deriving Repr

def p : Position := { collateral := 1000, debt := 600 }

#eval p.debt                          -- 600
#eval { p with debt := p.debt + 50 }  -- { collateral := 1000, debt := 650 }

-- 1.4 Inductive types and pattern matching

inductive Role where
  | admin
  | minter
  | user
  deriving Repr, DecidableEq

def canMint : Role → Bool
  | .admin  => true
  | .minter => true
  | .user   => false

inductive Action where
  | deposit  (amount : Nat)
  | withdraw (amount : Nat)
  deriving Repr

def applyAction (bal : Nat) : Action → Nat
  | .deposit a  => bal + a
  | .withdraw a => bal - a        -- the trap from 1.1 again!

#eval applyAction 100 (.withdraw 30)   -- 70
#eval applyAction 100 (.withdraw 300)  -- 0  (a real contract would revert)

-- 1.5 Recursion and lists

def sumList : List Nat → Nat
  | []      => 0
  | x :: xs => x + sumList xs

#eval sumList [10, 20, 30]   -- 60

-- replay a list of actions from a starting balance
def replay (bal : Nat) : List Action → Nat
  | []        => bal
  | a :: rest => replay (applyAction bal a) rest

#eval replay 0 [.deposit 100, .withdraw 30, .deposit 5]   -- 75

-- 1.6 Failure as a value

def withdraw (bal amt : Nat) : Except String Nat :=
  if amt ≤ bal then .ok (bal - amt) else .error "insufficient balance"

#eval withdraw 100 30    -- Except.ok 70
#eval withdraw 100 300   -- Except.error "insufficient balance"

def withdrawTwice (bal a b : Nat) : Except String Nat := do
  let bal ← withdraw bal a
  let bal ← withdraw bal b
  return bal

#eval withdrawTwice 100 30 50    -- Except.ok 20
#eval withdrawTwice 100 80 50    -- Except.error "insufficient balance"

-- 1.7 Functions as mappings

abbrev Address := Nat

def emptyMap : Address → Nat := fun _ => 0

-- m[k] = v, returning the new mapping
def setKey (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x = k then v else m x

def m1 := setKey (setKey emptyMap 1 100) 2 50
#eval m1 1   -- 100
#eval m1 2   -- 50
#eval m1 3   -- 0

-- 1.8 First taste of a proof

example : sumList [10, 20, 30] = 60 := rfl            -- by definition
example : replay 0 [.deposit 100, .withdraw 30] = 70 := by decide
example : fee 333 = 0 := by decide

-- 1.9 Folds: the state machine in one line

def replay' (bal : Nat) (actions : List Action) : Nat :=
  actions.foldl applyAction bal

#eval replay' 0 [.deposit 100, .withdraw 30, .deposit 5]   -- 75

-- a fold in the Except monad stops at the first revert
def runAll (bal : Nat) (amts : List Nat) : Except String Nat :=
  amts.foldlM withdraw bal

#eval runAll 100 [10, 20, 30]   -- Except.ok 40
#eval runAll 100 [10, 200, 30]  -- Except.error "insufficient balance"

-- 1.10 Fixed-width numbers

#eval (250 : UInt8) + 10        -- 4   (wraps modulo 256)
#eval (0 : UInt8) - 1           -- 255
#eval (7 : Fin 10) + 5          -- 2   (Fin n also wraps modulo n)
#eval (255#8) + (1#8)           -- 0x00#8

-- 1.11 Deriving and type classes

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

-- 1.12 Namespaces

namespace FeeV2
def fee (amount : Nat) : Nat := amount * 5 / 10000
end FeeV2

#eval fee 1_000_000         -- 3000
#eval FeeV2.fee 1_000_000   -- 500

-- 1.13 A tiny program

def feeTable : IO Unit := do
  for amt in [333, 334, 10_000] do
    IO.println s!"fee {amt} = {fee amt}"

#eval feeTable
-- fee 333 = 0
-- fee 334 = 1
-- fee 10000 = 30

/-! ### Given for the exercises -/

inductive Tx where
  | mint (amt : Nat)
  | burn (amt : Nat)
  deriving Repr

end NoSorry.M01
