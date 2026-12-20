/-
Module 6 exercises. Replace every `sorry`. Solutions: Solutions/M06.lean.
-/
import NoSorry.M06

namespace Exercises.M06
open NoSorry.M06

-- 6.1 ★ Checked subtraction
theorem checkedSub_ok {a b c : Nat} (h : checkedSub a b = .ok c) : c + b = a := sorry
theorem checkedSub_err (a b : Nat) (h : b > a) : checkedSub a b = .error "Panic(0x11)" := sorry

-- 6.2 ★ Checked multiplication
def checkedMul (a b : Nat) : Except String Nat := sorry
theorem checkedMul_ok {a b c : Nat} (h : checkedMul a b = .ok c) : c ≤ UINT_MAX := sorry

-- 6.3 ★★ Bit-level facts
example (a b : BitVec 256) : (a - b) + b = a := sorry
example (a b : BitVec 256) (h : b ≤ a) : (a - b).toNat = a.toNat - b.toNat := sorry
-- which of these is a correct overflow test for a - b? prove one, disprove the other
example (a b : BitVec 256) : a - b > a ↔ b > a := sorry
example (a b : BitVec 256) : a - b ≥ a ↔ b > a := sorry

-- 6.4 ★★ Monotonicity
theorem convertToShares_mono (v : Vault) {a b : Nat} (h : a ≤ b) :
    convertToShares v a ≤ convertToShares v b := sorry

-- 6.5 ★★ The attack and the guard
def depositGuarded (v : Vault) (assets : Nat) : Except String (Vault × Nat) := sorry

example : ∃ (v : Vault) (a : Nat), a > 0 ∧ v.totalShares > 0 ∧ convertToShares v a = 0 := sorry

theorem depositGuarded_pos {v v' : Vault} {a sh : Nat}
    (h : depositGuarded v a = .ok (v', sh)) : sh > 0 := sorry

-- 6.6 ★★★ Rounding up is at most one more
theorem up_le_down_succ (x y d : Nat) (hd : 0 < d) :
    mulDivUp x y d ≤ mulDivDown x y d + 1 := sorry

-- 6.7 ★★★ Virtual shares
def convertToSharesV (v : Vault) (k a : Nat) : Nat :=
  a * (v.totalShares + k) / (v.totalAssets + 1)

theorem virtual_pos (v : Vault) (k a : Nat)
    (h : a * (v.totalShares + k) ≥ v.totalAssets + 1) :
    convertToSharesV v k a > 0 := sorry

-- 6.8 ★ SafeCast
theorem safeToUint128_ok {x r : Nat} (h : safeToUint128 x = .ok r) :
    r = x ∧ toUint128 x = x := sorry

-- 6.9 ★★ Full precision never reverts where the naive version succeeds
theorem mulDiv_refines {a b c r : Nat} (h : mulDivNaive a b c = .ok r) :
    mulDivFull a b c = .ok r := sorry

-- 6.10 ★★ The only bad input to absBad
theorem absBad_nonneg (x : BitVec 256) (h : x ≠ BitVec.intMin 256) :
    (absBad x).slt 0 = false := sorry

end Exercises.M06
