/-
Module 6 · Arithmetic safety: overflow and rounding
Every code block of course/06-overflow-and-rounding.md lives in this file and is compiled by CI.
-/
import Std.Tactic.BVDecide

namespace NoSorry.M06

-- 6.1 Two models of uint256

def UINT_MAX : Nat := 2^256 - 1

def checkedAdd (a b : Nat) : Except String Nat :=
  if a + b ≤ UINT_MAX then .ok (a + b) else .error "Panic(0x11)"

def checkedSub (a b : Nat) : Except String Nat :=
  if b ≤ a then .ok (a - b) else .error "Panic(0x11)"

theorem checkedAdd_ok {a b c : Nat} (h : checkedAdd a b = .ok c) :
    c = a + b ∧ c ≤ UINT_MAX := by
  unfold checkedAdd at h
  split at h
  next hle => simp at h; subst h; exact ⟨rfl, hle⟩
  next => simp at h

-- 6.2 BitVec and bit-blasting

#eval (255#8) + (1#8)                                  -- 0x00#8
#eval ((BitVec.ofNat 256 (2^256 - 1)) + 1).toNat        -- 0

-- unchecked add then sub round-trips, even across overflow
theorem add_sub_wrap (a b : BitVec 256) : (a + b) - b = a := by
  bv_decide

-- the classic `a + b < a` overflow check is exactly right
theorem add_overflow_check (a b : BitVec 256) :
    a + b < a ↔ a.toNat + b.toNat ≥ 2^256 := by
  bv_omega

#print axioms add_sub_wrap

-- 6.3 Rounding direction

def mulDivDown (x y d : Nat) : Nat := x * y / d
def mulDivUp   (x y d : Nat) : Nat := (x * y + d - 1) / d

-- rounding down never overstates
theorem mulDivDown_le (x y d : Nat) : mulDivDown x y d * d ≤ x * y := by
  unfold mulDivDown
  exact Nat.div_mul_le_self (x * y) d

-- rounding up never understates
theorem mulDivUp_ge (x y d : Nat) (hd : 0 < d) : x * y ≤ mulDivUp x y d * d := by
  unfold mulDivUp
  have h1 := Nat.div_add_mod (x * y + d - 1) d
  have h2 := Nat.mod_lt (x * y + d - 1) hd
  rw [Nat.mul_comm ((x * y + d - 1) / d) d]
  omega

-- 6.4 Vault share math (ERC-4626)

structure Vault where
  totalAssets : Nat
  totalShares : Nat

def convertToShares (v : Vault) (assets : Nat) : Nat :=
  if v.totalShares = 0 then assets else assets * v.totalShares / v.totalAssets

def convertToAssets (v : Vault) (shares : Nat) : Nat :=
  if v.totalShares = 0 then shares else shares * v.totalAssets / v.totalShares

theorem roundtrip_le (A S a : Nat) (hS : 0 < S) : (a * S / A) * A / S ≤ a := by
  have h1 : (a * S / A) * A ≤ a * S := Nat.div_mul_le_self (a * S) A
  have h2 : (a * S / A) * A / S ≤ a * S / S := Nat.div_le_div_right h1
  rw [Nat.mul_div_cancel a hS] at h2
  exact h2

theorem convert_roundtrip (v : Vault) (a : Nat) :
    convertToAssets v (convertToShares v a) ≤ a := by
  unfold convertToAssets convertToShares
  by_cases h : v.totalShares = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact roundtrip_le _ _ _ (Nat.pos_of_ne_zero h)

-- 6.5 The inflation attack, formally

-- state after the attacker deposits 1 and donates 10_000
def attacked : Vault := { totalAssets := 10_001, totalShares := 1 }

#eval convertToShares attacked 10_000    -- 0: the victim's 10_000 buys nothing

-- 6.6 Downcasts

def toUint128 (x : Nat) : Nat := x % 2^128          -- what uint128(x) does

def safeToUint128 (x : Nat) : Except String Nat :=   -- OpenZeppelin SafeCast
  if x < 2^128 then .ok x else .error "SafeCastOverflowedUintDowncast"

#eval toUint128 (2^128 + 5)          -- 5: a huge value silently becomes 5
#eval safeToUint128 (2^128 + 5)      -- Except.error "SafeCastOverflowedUintDowncast"

theorem toUint128_of_lt {x : Nat} (h : x < 2^128) : toUint128 x = x :=
  Nat.mod_eq_of_lt h

-- 6.7 Signed integers

-- int256 is BitVec 256 read in two's complement; `slt` is the signed comparison
#eval (BitVec.intMin 256).toInt == -(2^255 : Int)     -- true

-- negating type(int256).min overflows back to itself
example : -(BitVec.intMin 256) = BitVec.intMin 256 := by decide

-- so an `abs` that negates negatives can return a negative number
def absBad (x : BitVec 256) : BitVec 256 := if x.slt 0 then -x else x

example : (absBad (BitVec.intMin 256)).slt 0 = true := by decide

-- 6.8 Full-precision mulDiv

-- naive: reverts if the intermediate product overflows
def mulDivNaive (a b c : Nat) : Except String Nat :=
  if c = 0 then .error "division by zero"
  else if a * b ≤ UINT_MAX then .ok (a * b / c) else .error "Panic(0x11)"

-- full precision (OpenZeppelin Math.mulDiv): reverts only if the result overflows
def mulDivFull (a b c : Nat) : Except String Nat :=
  if c = 0 then .error "division by zero"
  else if a * b / c ≤ UINT_MAX then .ok (a * b / c) else .error "MathOverflowedMulDiv"

#eval mulDivNaive (2^200) (2^100) (2^150)    -- Except.error "Panic(0x11)"
#eval (mulDivFull (2^200) (2^100) (2^150)).toOption == some (2^150)    -- true

end NoSorry.M06
