# Solutions · 01 Lean as a language

Exercises: [01 · Lean as a language](../01-lean-as-a-language.md#exercises) · Compiled solutions: [`Solutions/M01.lean`](../../Solutions/M01.lean)

Try each exercise for at least 20 minutes first. A solution you read teaches far less than one you fight for. There is usually more than one correct proof: if yours is different and Lean accepts it, it is right.

---

## 1.1 Fee in basis points

333 is the largest zero-fee amount, because `333 * 30 = 9990 < 10000`. Anyone can split a trade into chunks of 333 units and pay no fee. On mainnet gas usually makes this unprofitable; on cheap L2s, or for tokens with few decimals, it is a real fee bypass. The fix is to round the fee up.

```lean
def feeBps (amount bps : Nat) : Nat := amount * bps / 10000
#eval feeBps 333 30   -- 0
#eval feeBps 334 30   -- 1
```

## 1.2 Health check

The boundary case is healthy because the comparison is `≤`. Whether a contract uses `≤` or `<` at the liquidation boundary is worth checking in every lending audit.

```lean
def isHealthy (p : Position) (ltvBps : Nat) : Bool := p.debt * 10000 ≤ p.collateral * ltvBps
#eval isHealthy { collateral := 1000, debt := 800 } 8000   -- true  (8_000_000 ≤ 8_000_000)
#eval isHealthy { collateral := 1000, debt := 800 } 7999   -- false
```

## 1.3 A failing state machine

`run` stops at the first error and returns it, exactly like a reverted transaction. The `match` on `step bal t` is the pattern every later module uses.

```lean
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
```

## 1.4 Find the hidden revert

The model saturates where Solidity reverts. The third line is the dangerous one: the model says the user ends with 30, the chain says 80. A model that silently clamps can prove a theorem about a contract that does not exist. `applyActionSafe` puts the revert back.

```lean
#eval applyAction 100 (.withdraw 300)          -- 0; Solidity reverts
#eval replay 0 [.withdraw 1]                   -- 0; Solidity reverts
#eval replay 50 [.withdraw 80, .deposit 30]    -- 30; on chain the first call reverts, ending at 80

def applyActionSafe (bal : Nat) : Action → Except String Nat
  | .deposit a  => .ok (bal + a)
  | .withdraw a => if a ≤ bal then .ok (bal - a) else .error "insufficient balance"
```

## 1.5 Two-level mappings

Only the inner map for `owner` is replaced, so every other owner's allowances are untouched by construction.

```lean
def setAllowance (m : Address → Address → Nat) (owner spender : Address) (v : Nat) :
    Address → Address → Nat :=
  fun o => if o = owner then setKey (m owner) spender v else m o

def a0 : Address → Address → Nat := fun _ _ => 0
def a1 := setAllowance a0 1 2 500
#eval a1 1 2   -- 500
#eval a1 1 3   -- 0
#eval a1 2 2   -- 0
```

## 1.6 Four subtractions

`UInt8` wraps like `unchecked { uint8 }`; `Nat` truncates at zero, which no Solidity type does (checked arithmetic reverts instead); `Int` is `int256` without the bounds. This is why Module 06 models checked arithmetic with `Except` and unchecked arithmetic with `BitVec`.

```lean
#eval (200 : UInt8) + 100   -- 44: unchecked { uint8 } wraps
#eval (0 : UInt8) - 1       -- 255: unchecked { uint8 } wraps
#eval (3 : Nat) - 5         -- 0: no Solidity type does this
#eval (3 : Int) - 5         -- -2: int256 without the bound
```

## 1.7 A batch transfer that wraps

`value = 2^255` with `cnt = 2` makes the total wrap to exactly 0, so a balance check against the total passes with any balance. That is the BeautyChain exploit ([08.3](../08-real-incidents.md#83-beautychain-bec-april-2018-one-unchecked-multiplication)).

```lean
def batchTotal (cnt value : Nat) : Nat := cnt * value % 2^256
#eval batchTotal 2 (2^255)            -- 0
#eval decide (2^255 > 0)              -- true
```

## 1.8 A monadic fold

`List.foldlM` in the `Except` monad threads the balance through `step` and stops at the first `.error`, which is what `run` does by hand.

```lean
def runFold (bal : Nat) (txs : List Tx) : Except String Nat := txs.foldlM step bal
#eval runFold 0 [.mint 10, .burn 3, .burn 8]   -- Except.error "burn exceeds balance"
#eval runFold 0 [.mint 10, .burn 3]            -- Except.ok 7
#eval run 0 [.mint 10, .burn 3]                -- Except.ok 7
```

---

Next: [02 solutions](./02-solutions.md)
