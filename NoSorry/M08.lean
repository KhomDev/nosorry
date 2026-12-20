/-
Module 8 · Real incidents, formally
Every code block of course/08-real-incidents.md lives in this file and is compiled by CI.
Each model is deliberately minimal: it keeps the one mechanism the incident turned on.
-/
import Std.Tactic.BVDecide

namespace NoSorry.M08

abbrev Address := Nat

structure Ctx where
  sender : Address

-- 8.2 Parity multisig, July 2017: an initializer anyone could call again

structure Wallet where
  owner       : Address
  initialized : Bool
  deriving Repr

-- the library's initWallet: no check that the wallet was already set up
def initWalletVuln (_w : Wallet) (_ctx : Ctx) (newOwner : Address) : Wallet :=
  { owner := newOwner, initialized := true }

-- the fix: an initializer runs once
def initWalletFixed (w : Wallet) (_ctx : Ctx) (newOwner : Address) : Except String Wallet :=
  if w.initialized then .error "already initialized"
  else .ok { owner := newOwner, initialized := true }

-- PoC: an outsider takes over a wallet that was set up long ago
example : ∃ (w : Wallet) (attacker : Address),
    w.initialized = true ∧ w.owner ≠ attacker ∧
    (initWalletVuln w { sender := attacker } attacker).owner = attacker :=
  ⟨{ owner := 1, initialized := true }, 666, rfl, by decide, rfl⟩

theorem initWalletFixed_once {w : Wallet} {ctx : Ctx} {n : Address}
    (hi : w.initialized = true) : initWalletFixed w ctx n = .error "already initialized" := by
  simp [initWalletFixed, hi]

-- 8.3 BeautyChain (BEC), April 2018: one unchecked multiplication

-- uint256 amount = uint256(cnt) * _value;   (no SafeMath on this line)
def batchAmount (cnt value : BitVec 256) : BitVec 256 := cnt * value

-- require(cnt > 0 && cnt <= 20); require(_value > 0 && balances[msg.sender] >= amount);
def batchChecksPass (senderBal cnt value : BitVec 256) : Bool :=
  decide (0#256 < cnt) && decide (cnt ≤ 20#256) && decide (0#256 < value) &&
    decide (batchAmount cnt value ≤ senderBal)

def half : BitVec 256 := BitVec.ofNat 256 (2^255)

-- PoC: an empty account sends 2^255 tokens to each of two receivers
example : batchAmount 2#256 half = 0#256 ∧ batchChecksPass 0#256 2#256 half = true := by
  decide

-- without wrap-around, the amount the code checks is the amount it pays
theorem batchAmount_exact (cnt value : BitVec 256) (h : cnt.toNat * value.toNat < 2^256) :
    (batchAmount cnt value).toNat = cnt.toNat * value.toNat := by
  simp only [batchAmount, BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h

-- 8.4 Hundred Finance, April 2023: a donation plus a rounding direction

structure Market where
  cash   : Nat   -- underlying held by the market
  supply : Nat   -- cTokens outstanding

-- underlying per cToken, 1e18-scaled
def exchangeRate (m : Market) : Nat := m.cash * 10^18 / m.supply

-- Compound v2 redeemUnderlying: cTokens to burn = amount / rate, rounded DOWN
def burnDown (m : Market) (amount : Nat) : Nat := amount * 10^18 / exchangeRate m

-- the fix: round the burn UP
def burnUp (m : Market) (amount : Nat) : Nat :=
  (amount * 10^18 + exchangeRate m - 1) / exchangeRate m

-- an empty market after the attacker minted 2 cTokens and donated 200 WBTC (8 decimals)
def inflated : Market := { cash := 200 * 10^8 + 2, supply := 2 }

#eval burnDown inflated (inflated.cash - 1)   -- 1: half the cTokens buy almost all the cash
#eval burnUp   inflated (inflated.cash - 1)   -- 2

-- rounding up: the cTokens burned are always worth at least the cash paid out
theorem burnUp_covers (m : Market) (amount : Nat) (hr : 0 < exchangeRate m) :
    amount * 10^18 ≤ burnUp m amount * exchangeRate m := by
  unfold burnUp
  have h1 := Nat.div_add_mod (amount * 10^18 + exchangeRate m - 1) (exchangeRate m)
  have h2 := Nat.mod_lt (amount * 10^18 + exchangeRate m - 1) hr
  rw [Nat.mul_comm ((amount * 10^18 + exchangeRate m - 1) / exchangeRate m) (exchangeRate m)]
  omega

-- 8.5 Curve pools and Vyper, July 2023: the lock was in the source, not in the bytecode

inductive Fn where
  | addLiquidity
  | removeLiquidity
  deriving DecidableEq, Repr

-- the source: both functions carry @nonreentrant("lock")
def sourceKey : Fn → String := fun _ => "lock"

-- a storage layout says which slot guards each function
def RespectsKeys (layout : Fn → Nat) : Prop :=
  ∀ f g, sourceKey f = sourceKey g → layout f = layout g

-- re-entering g while f holds its lock reverts iff they share a slot
def reentryBlocked (layout : Fn → Nat) (f g : Fn) : Bool := layout f == layout g

def intended : Fn → Nat := fun _ => 0                -- one key, one slot
def buggyLayout : Fn → Nat                           -- one slot per function
  | .addLiquidity    => 0
  | .removeLiquidity => 1

-- a compiler that respects the keys blocks every cross-function re-entry
theorem blocked_of_respects (layout : Fn → Nat) (h : RespectsKeys layout) (f g : Fn) :
    reentryBlocked layout f g = true := by
  simp [reentryBlocked, h f g rfl]

-- the affected compiler output let remove_liquidity's callback enter add_liquidity
example : reentryBlocked buggyLayout .removeLiquidity .addLiquidity = false := rfl

-- 8.6 Balancer V2, November 2025: rounding in favour of the user (a toy analogue)

-- exact-out swap on x * y = k: the user takes dy, pays amountIn of x
def amountInDown (x y dy : Nat) : Nat := x * dy / (y - dy)
def amountInUp   (x y dy : Nat) : Nat := (x * dy + (y - dy) - 1) / (y - dy)

-- on a tiny pool, rounding down lets the user take 1 for free and k falls
example : amountInDown 1 10 1 = 0 ∧ (1 + amountInDown 1 10 1) * (10 - 1) < 1 * 10 := by
  decide

-- rounding up: k never decreases, at any pool size
theorem k_up (x y dy : Nat) (hdy : dy < y) :
    x * y ≤ (x + amountInUp x y dy) * (y - dy) := by
  have hd : 0 < y - dy := by omega
  have hq : x * dy ≤ amountInUp x y dy * (y - dy) := by
    unfold amountInUp
    have h1 := Nat.div_add_mod (x * dy + (y - dy) - 1) (y - dy)
    have h2 := Nat.mod_lt (x * dy + (y - dy) - 1) hd
    rw [Nat.mul_comm ((x * dy + (y - dy) - 1) / (y - dy)) (y - dy)]
    omega
  have hy : x * y = x * (y - dy) + x * dy := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [hy, Nat.add_mul]
  omega

-- 8.7 Cetus, May 2025: an overflow check with the wrong constant

-- integer-mate's checked_shlw(n): may `n << 64` be computed in 256 bits?
def maskBad : BitVec 256 := 0xffffffffffffffff#256 <<< 192   -- what was compared against
def overflowsBad  (n : BitVec 256) : Bool := decide (n > maskBad)            -- shipped
def overflowsGood (n : BitVec 256) : Bool := decide (n ≥ 1#256 <<< 192)      -- fixed

-- PoC: 2^192 passes the shipped check, and the shift destroys it
example : overflowsBad (1#256 <<< 192) = false ∧ (1#256 <<< 192) <<< 64 = 0#256 := by
  decide

-- the fixed check is exact: whatever it lets through survives the shift
theorem shl_safe (n : BitVec 256) (h : overflowsGood n = false) : (n <<< 64) >>> 64 = n := by
  simp only [overflowsGood, decide_eq_false_iff_not] at h
  bv_decide

end NoSorry.M08
