/-
Module 7b exercises. Replace every `sorry`. Solutions: Solutions/M07b.lean.
-/
import NoSorry.M07b

namespace Exercises.M07b
open NoSorry.M07b

-- 7b.1 ★ Inductive invariants combine
theorem Inductive.and {σ : Type} {M : System σ} {I J : σ → Prop}
    (hI : M.Inductive I) (hJ : M.Inductive J) : M.Inductive (fun s => I s ∧ J s) := sorry

-- 7b.2 ★★ Find the strengthening
structure Coin where
  supply : Nat
  minted : Nat
  burned : Nat
inductive CoinStep : Coin → Coin → Prop where
  | mint {c} (n : Nat) : CoinStep c { c with supply := c.supply + n, minted := c.minted + n }
  | burn {c} (n : Nat) (h : n ≤ c.supply) :
      CoinStep c { c with supply := c.supply - n, burned := c.burned + n }
def coin : System Coin where
  init := fun c => c.supply = 0 ∧ c.minted = 0 ∧ c.burned = 0
  next := CoinStep
theorem burned_le_minted : coin.Invariant (fun c => c.burned ≤ c.minted) := sorry

-- 7b.3 ★★ Safety properties combine
theorem Safety.and {σ : Type} {P Q : Trace σ → Prop} (hP : Safety P) (hQ : Safety Q) :
    Safety (fun t => P t ∧ Q t) := sorry

-- 7b.4 ★★ Only the trivial property is both
theorem safety_and_liveness {σ : Type} {P : Trace σ → Prop} (hs : Safety P) (hl : Liveness P) :
    ∀ t, P t := sorry

-- 7b.5 ★★★ An exit nobody can close
inductive ExitStep : Safe → Safe → Prop where
  | base {s s'} (h : SafeStep s s') : ExitStep s s'
  | exitAll {s} : ExitStep s { s with bal := 0, cash := s.cash - s.bal }
def withExit : System Safe := { pausable with next := ExitStep }
theorem always_exit : withExit.CanAlways (fun s => s.bal = 0) := sorry
theorem withExit_solvent : withExit.Invariant (fun s => s.bal = s.cash) := sorry

-- 7b.6 ★★ Refinement composes
theorem Simulation.trans {σ α β : Type} {C : System σ} {B : System α} {A : System β}
    {R : σ → α → Prop} {S : α → β → Prop} (h₁ : Simulation C B R) (h₂ : Simulation B A S) :
    Simulation C A (fun c a => ∃ b, R c b ∧ S b a) := sorry

-- 7b.7 ★★ A sound rule for multiplication
def mulItv (i j : Itv) : Itv := ⟨i.lo * j.lo, i.hi * j.hi⟩
theorem mulItv_sound {i j : Itv} {x y : Nat} (hx : i.Has x) (hy : j.Has y) :
    (mulItv i j).Has (x * y) := sorry

-- 7b.8 ★★★ Splitting a deposit never wins shares
def sharesFor (assets totalShares totalAssets : Nat) : Nat := assets * totalShares / totalAssets
theorem split_deposit (a b S A : Nat) (hA : 0 < A) :
    sharesFor a S A + sharesFor b S A ≤ sharesFor (a + b) S A := sorry

end Exercises.M07b
