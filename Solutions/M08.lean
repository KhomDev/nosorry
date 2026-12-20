/-
Module 8 solutions. Explained in course/solutions/08-solutions.md.
-/
import NoSorry.M08

namespace Solutions.M08
open NoSorry.M08

-- 8.1
theorem initWalletFixed_spec {w w' : Wallet} {ctx : Ctx} {n : Address}
    (h : initWalletFixed w ctx n = .ok w') :
    w.initialized = false ∧ w'.owner = n ∧ w'.initialized = true := by
  unfold initWalletFixed at h
  split at h
  next => simp at h
  next hi => simp at h; subst h; exact ⟨by simpa using hi, rfl, rfl⟩

-- 8.2
theorem batch_covered (cnt value bal : BitVec 256)
    (hno : cnt.toNat * value.toNat < 2^256) (hle : batchAmount cnt value ≤ bal) :
    cnt.toNat * value.toNat ≤ bal.toNat := by
  rw [← batchAmount_exact cnt value hno]
  exact hle

-- 8.3
theorem burnUp_pos (m : Market) (amount : Nat) (ha : 0 < amount) (hr : 0 < exchangeRate m) :
    0 < burnUp m amount := by
  have h := burnUp_covers m amount hr
  have hpos : 0 < amount * 10^18 := Nat.mul_pos ha (by decide)
  rcases Nat.eq_zero_or_pos (burnUp m amount) with h0 | h0
  · rw [h0, Nat.zero_mul] at h; omega
  · exact h0

-- 8.4
theorem buggy_not_respects : ¬ RespectsKeys buggyLayout := by
  intro h
  have := h .addLiquidity .removeLiquidity rfl
  simp [buggyLayout] at this

-- 8.5
theorem amountInUp_pos (x y dy : Nat) (hx : 0 < x) (hdy : 0 < dy) (hlt : dy < y) :
    0 < amountInUp x y dy := by
  unfold amountInUp
  have hxd : 0 < x * dy := Nat.mul_pos hx hdy
  exact Nat.div_pos (by omega) (by omega)

-- 8.6
theorem cetus_gap (n : BitVec 256) :
    (overflowsBad n = false ∧ overflowsGood n = true) ↔
      (1#256 <<< 192 ≤ n ∧ n ≤ maskBad) := by
  simp only [overflowsBad, overflowsGood, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h2, BitVec.not_lt.mp h1⟩
  · intro ⟨h1, h2⟩; exact ⟨BitVec.not_lt.mpr h2, h1⟩

end Solutions.M08
