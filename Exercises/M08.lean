/-
Module 8 exercises. Replace every `sorry`. Solutions: Solutions/M08.lean.
-/
import NoSorry.M08

namespace Exercises.M08
open NoSorry.M08

-- 8.1 ★ Parity: what a successful initializer did
theorem initWalletFixed_spec {w w' : Wallet} {ctx : Ctx} {n : Address}
    (h : initWalletFixed w ctx n = .ok w') :
    w.initialized = false ∧ w'.owner = n ∧ w'.initialized = true := sorry

-- 8.2 ★★ BEC: with no wrap-around, the balance check really covers the payout
theorem batch_covered (cnt value bal : BitVec 256)
    (hno : cnt.toNat * value.toNat < 2^256) (hle : batchAmount cnt value ≤ bal) :
    cnt.toNat * value.toNat ≤ bal.toNat := sorry

-- 8.3 ★★ Hundred: rounding up never burns zero cTokens for a positive withdrawal
theorem burnUp_pos (m : Market) (amount : Nat) (ha : 0 < amount) (hr : 0 < exchangeRate m) :
    0 < burnUp m amount := sorry

-- 8.4 ★ Vyper: the affected layout breaks the source's promise
theorem buggy_not_respects : ¬ RespectsKeys buggyLayout := sorry

-- 8.5 ★★ Balancer analogue: rounding up never gives output away for free
theorem amountInUp_pos (x y dy : Nat) (hx : 0 < x) (hdy : 0 < dy) (hlt : dy < y) :
    0 < amountInUp x y dy := sorry

-- 8.6 ★★ Cetus: exactly which inputs the shipped check missed
theorem cetus_gap (n : BitVec 256) :
    (overflowsBad n = false ∧ overflowsGood n = true) ↔
      (1#256 <<< 192 ≤ n ∧ n ≤ maskBad) := sorry

end Exercises.M08
