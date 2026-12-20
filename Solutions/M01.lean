/-
Module 1 solutions. Explained in course/solutions/01-solutions.md.
-/
import NoSorry.M01

namespace Solutions.M01
open NoSorry.M01

-- 1.1
def feeBps (amount bps : Nat) : Nat := amount * bps / 10000
#eval feeBps 333 30   -- 0
#eval feeBps 334 30   -- 1

-- 1.2
def isHealthy (p : Position) (ltvBps : Nat) : Bool := p.debt * 10000 ≤ p.collateral * ltvBps
#eval isHealthy { collateral := 1000, debt := 800 } 8000   -- true  (8_000_000 ≤ 8_000_000)
#eval isHealthy { collateral := 1000, debt := 800 } 7999   -- false

-- 1.3
def step (bal : Nat) : Tx → Except String Nat
  | .mint amt => .ok (bal + amt)
  | .burn amt => if amt > bal then .error "burn exceeds balance" else .ok (bal - amt)

def run (bal : Nat) : List Tx → Except String Nat
  | []      => .ok bal
  | t :: ts =>
    match step bal t with
    | .error e => .error e
    | .ok bal' => run bal' ts

#eval run 0 [.mint 10, .burn 3, .burn 8]   -- Except.error "burn exceeds balance"

-- 1.4
#eval applyAction 100 (.withdraw 300)          -- 0; Solidity reverts
#eval replay 0 [.withdraw 1]                   -- 0; Solidity reverts
#eval replay 50 [.withdraw 80, .deposit 30]    -- 30; on chain the first call reverts, ending at 80

def applyActionSafe (bal : Nat) : Action → Except String Nat
  | .deposit a  => .ok (bal + a)
  | .withdraw a => if a ≤ bal then .ok (bal - a) else .error "insufficient balance"

-- 1.5
def setAllowance (m : Address → Address → Nat) (owner spender : Address) (v : Nat) :
    Address → Address → Nat :=
  fun o => if o = owner then setKey (m owner) spender v else m o

def a0 : Address → Address → Nat := fun _ _ => 0
def a1 := setAllowance a0 1 2 500
#eval a1 1 2   -- 500
#eval a1 1 3   -- 0
#eval a1 2 2   -- 0

-- 1.6
#eval (200 : UInt8) + 100   -- 44: unchecked { uint8 } wraps
#eval (0 : UInt8) - 1       -- 255: unchecked { uint8 } wraps
#eval (3 : Nat) - 5         -- 0: no Solidity type does this
#eval (3 : Int) - 5         -- -2: int256 without the bound

-- 1.7
def batchTotal (cnt value : Nat) : Nat := cnt * value % 2^256
#eval batchTotal 2 (2^255)            -- 0
#eval decide (2^255 > 0)              -- true

-- 1.8
def runFold (bal : Nat) (txs : List Tx) : Except String Nat := txs.foldlM step bal
#eval runFold 0 [.mint 10, .burn 3, .burn 8]   -- Except.error "burn exceeds balance"
#eval runFold 0 [.mint 10, .burn 3]            -- Except.ok 7
#eval run 0 [.mint 10, .burn 3]                -- Except.ok 7

end Solutions.M01
