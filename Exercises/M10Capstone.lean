/-
Module 10 · Capstone: a verified lending pool.
This is a starting point, not an answer. Nothing here is proved for you.
The definitions follow course/10-capstone.md; change them if you can justify it.
-/
namespace Exercises.M10

abbrev Address := Nat

structure Ctx where
  sender : Address
  time   : Nat := 0

def WAD : Nat := 10^18
def LTV_BPS : Nat := 8000
def LIQ_BPS : Nat := 8500
def BONUS_BPS : Nat := 500

structure Pool where
  cash       : Nat
  price      : Nat              -- collateral price in lent-asset units, WAD scale
  oracle     : Address
  deposits   : Address → Nat
  collateral : Address → Nat
  debt       : Address → Nat

def setKey (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x = k then v else m x

-- collateral value in lent-asset units, rounded down
def value (p : Pool) (u : Address) : Nat := p.collateral u * p.price / WAD

def healthy (p : Pool) (u : Address) : Prop := p.debt u * 10000 ≤ value p u * LTV_BPS
def liquidatable (p : Pool) (u : Address) : Prop := p.debt u * 10000 > value p u * LIQ_BPS

-- Milestone 1: one function per external function, flat `if … then … else .error` style.
def deposit (p : Pool) (ctx : Ctx) (amt : Nat) : Except String Pool := sorry
def withdraw (p : Pool) (ctx : Ctx) (amt : Nat) : Except String Pool := sorry
def addCollateral (p : Pool) (ctx : Ctx) (amt : Nat) : Except String Pool := sorry
def removeCollateral (p : Pool) (ctx : Ctx) (amt : Nat) : Except String Pool := sorry
def borrow (p : Pool) (ctx : Ctx) (amt : Nat) : Except String Pool := sorry
def repay (p : Pool) (ctx : Ctx) (amt : Nat) : Except String Pool := sorry
def liquidate (p : Pool) (ctx : Ctx) (user : Address) (repayAmt : Nat) : Except String Pool := sorry
def setPrice (p : Pool) (ctx : Ctx) (newPrice : Nat) : Except String Pool := sorry

inductive LCall where
  | deposit (sender : Address) (amt : Nat)
  | withdraw (sender : Address) (amt : Nat)
  | addCollateral (sender : Address) (amt : Nat)
  | removeCollateral (sender : Address) (amt : Nat)
  | borrow (sender : Address) (amt : Nat)
  | repay (sender : Address) (amt : Nat)
  | liquidate (sender user : Address) (repayAmt : Nat)
  | setPrice (sender : Address) (newPrice : Nat)

-- a reverted call leaves the state unchanged
def step (p : Pool) : LCall → Pool := sorry

-- Milestone 4a, to get you started
theorem borrow_healthy {p p' : Pool} {ctx : Ctx} {amt : Nat}
    (h : borrow p ctx amt = .ok p') : healthy p' ctx.sender := sorry

end Exercises.M10
