/-
Module 7 exercises. Replace every `sorry`. Solutions: Solutions/M07.lean.
-/
import NoSorry.M07

namespace Exercises.M07
open NoSorry.M07

-- 7.1 ★ Owner never zero
inductive OCall where
  | increment (sender : Address)
  | transferOwnership (sender newOwner : Address)

def ostep (s : OwnedCounter) : OCall → OwnedCounter := sorry

theorem owner_nonzero (init : OwnedCounter) (h0 : init.owner ≠ 0) :
    ∀ s, Reachable ostep init s → s.owner ≠ 0 := sorry

-- 7.2 ★★ Not inductive
def sBad : Bank := { bal := fun a => if a = 1 ∨ a = 2 then 60 else 0, ethHeld := 60 }

example : (∀ a, sBad.bal a ≤ sBad.ethHeld) ∧
    ∃ s' amt, withdrawAll sBad { sender := 1 } = .ok (s', amt) ∧ s'.bal 2 > s'.ethHeld := sorry

theorem deposit_solvent (s : Bank) (ctx : Ctx) (accts : List Address)
    (hocc : occ ctx.sender accts = 1) (hinv : sumOver accts s.bal ≤ s.ethHeld) :
    sumOver accts (deposit s ctx).bal ≤ (deposit s ctx).ethHeld := sorry

-- 7.3 ★★ Withdrawal keeps solvency
theorem withdrawAll_solvent {s s' : Bank} {ctx : Ctx} {amt : Nat} (accts : List Address)
    (hocc : occ ctx.sender accts = 1) (hinv : sumOver accts s.bal ≤ s.ethHeld)
    (h : withdrawAll s ctx = .ok (s', amt)) : sumOver accts s'.bal ≤ s'.ethHeld := sorry

-- 7.4 ★★ Reentrancy guard (GBank is given in NoSorry/M07.lean)
def withdrawGuarded (s : GBank) (a : Address) : Nat → GBank × Nat := sorry

theorem withdrawGuarded_paid (s : GBank) (a : Address) (n : Nat) (h : s.locked = false) :
    (withdrawGuarded s a n).2 = s.bal a := sorry

-- 7.5 ★★★ Cross-function reentrancy
def withdrawCross (s : Bank) (a b : Address) : Bank × Nat := sorry
def withdrawCrossCEI (s : Bank) (a b : Address) : Bank × Nat := sorry

theorem cross_extract (s : Bank) (a b : Address) (hab : a ≠ b) :
    (withdrawCross s a b).2 + (withdrawCross s a b).1.bal b = 2 * s.bal a + s.bal b := sorry

theorem cross_cei (s : Bank) (a b : Address) (hab : a ≠ b) :
    (withdrawCrossCEI s a b).2 + (withdrawCrossCEI s a b).1.bal b = s.bal a + s.bal b := sorry

-- 7.6 ★★★ The callback as an arbitrary trace
theorem inv_foldl {S C : Type} (stepFn : S → C → S) (Inv : S → Prop)
    (hstep : ∀ s c, Inv s → Inv (stepFn s c)) :
    ∀ (cs : List C) (s : S), Inv s → Inv (cs.foldl stepFn s) := sorry

def withdrawCEIWith {C : Type} (stepFn : Bank → C → Bank) (cb : List C)
    (s : Bank) (a : Address) : Bank × Nat :=
  let s1 := { s with bal := setKey s.bal a 0, ethHeld := s.ethHeld - s.bal a }
  (cb.foldl stepFn s1, s.bal a)

theorem withdrawCEIWith_solvent {C : Type} (stepFn : Bank → C → Bank)
    (accts : List Address)
    (hstep : ∀ s c, sumOver accts s.bal ≤ s.ethHeld →
                     sumOver accts (stepFn s c).bal ≤ (stepFn s c).ethHeld)
    (cb : List C) (s : Bank) (a : Address) (hocc : occ a accts = 1)
    (hinv : sumOver accts s.bal ≤ s.ethHeld) :
    sumOver accts (withdrawCEIWith stepFn cb s a).1.bal
      ≤ (withdrawCEIWith stepFn cb s a).1.ethHeld := sorry

-- 7.7 ★★ Read-only reentrancy underprices
theorem removeVuln_underprices (p : Pool) (lp : Nat) :
    lpPrice (removeVuln p lp).1 ≤ lpPrice p := sorry

example : ∃ p lp, lpPrice (removeVuln p lp).1 < lpPrice p := sorry

-- 7.8 ★★ A sandwich turns a guarded swap into a revert
example : ∃ p' out, swap amm0 500 0 = .ok (p', out) ∧ swap p' 100 90 = .error "slippage" := sorry

end Exercises.M07
