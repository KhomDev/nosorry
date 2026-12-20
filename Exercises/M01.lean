/-
Module 1 exercises. Replace every `sorry`. Solutions: Solutions/M01.lean.
-/
import NoSorry.M01

namespace Exercises.M01
open NoSorry.M01

-- 1.1 ★ Fee in basis points
def feeBps (amount bps : Nat) : Nat := sorry

-- 1.2 ★ Health check
def isHealthy (p : Position) (ltvBps : Nat) : Bool := sorry

-- 1.3 ★★ A failing state machine (Tx is given in NoSorry/M01.lean)
def step (bal : Nat) : Tx → Except String Nat := sorry
def run (bal : Nat) : List Tx → Except String Nat := sorry

-- 1.4 ★★ Find the hidden revert
def applyActionSafe (bal : Nat) : Action → Except String Nat := sorry

-- 1.5 ★★★ Two-level mappings
def setAllowance (m : Address → Address → Nat) (owner spender : Address) (v : Nat) :
    Address → Address → Nat := sorry

-- 1.7 ★★ A batch transfer that wraps
def batchTotal (cnt value : Nat) : Nat := sorry

-- 1.8 ★★ A monadic fold
def runFold (bal : Nat) (txs : List Tx) : Except String Nat := sorry

end Exercises.M01
