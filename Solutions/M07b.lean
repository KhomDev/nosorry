/-
Module 7b solutions. Explained in course/solutions/07b-solutions.md.
-/
import NoSorry.M07b

namespace Solutions.M07b
open NoSorry.M07b

-- 7b.1 ★ Inductive invariants combine
theorem Inductive.and {σ : Type} {M : System σ} {I J : σ → Prop}
    (hI : M.Inductive I) (hJ : M.Inductive J) : M.Inductive (fun s => I s ∧ J s) :=
  ⟨fun s h => ⟨hI.init s h, hJ.init s h⟩,
   fun s s' h n => ⟨hI.next s s' h.1 n, hJ.next s s' h.2 n⟩⟩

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
theorem burned_le_minted : coin.Invariant (fun c => c.burned ≤ c.minted) := by
  refine (invariant_iff_strengthening _ _).mpr
    ⟨fun c => c.supply + c.burned = c.minted, ⟨?_, ?_⟩, ?_⟩
  · intro c ⟨h1, h2, h3⟩
    omega
  · intro c c' h n
    cases n <;> simp only <;> omega
  · intro c h
    omega

-- 7b.3 ★★ Safety properties combine
theorem Safety.and {σ : Type} {P Q : Trace σ → Prop} (hP : Safety P) (hQ : Safety Q) :
    Safety (fun t => P t ∧ Q t) := by
  intro t h
  by_cases hp : P t
  · obtain ⟨n, hn⟩ := hQ t (fun hq => h ⟨hp, hq⟩)
    exact ⟨n, fun u hu hpq => hn u hu hpq.2⟩
  · obtain ⟨n, hn⟩ := hP t hp
    exact ⟨n, fun u hu hpq => hn u hu hpq.1⟩

-- 7b.4 ★★ Only the trivial property is both
theorem safety_and_liveness {σ : Type} {P : Trace σ → Prop} (hs : Safety P) (hl : Liveness P) :
    ∀ t, P t := by
  intro t
  apply Classical.byContradiction
  intro h
  obtain ⟨n, hn⟩ := hs t h
  obtain ⟨u, hu, hP⟩ := hl t n
  exact hn u hu hP

-- 7b.5 ★★★ An exit nobody can close
inductive ExitStep : Safe → Safe → Prop where
  | base {s s'} (h : SafeStep s s') : ExitStep s s'
  | exitAll {s} : ExitStep s { s with bal := 0, cash := s.cash - s.bal }
def withExit : System Safe := { pausable with next := ExitStep }
theorem always_exit : withExit.CanAlways (fun s => s.bal = 0) :=
  fun _ _ => ⟨_, .tail .refl .exitAll, rfl⟩
theorem withExit_solvent : withExit.Invariant (fun s => s.bal = s.cash) := by
  apply System.Inductive.invariant
  constructor
  · intro s ⟨hb, hc, _⟩
    omega
  · intro s s' h n
    cases n with
    | base n => cases n <;> simp_all
    | exitAll => simp [h]

-- 7b.6 ★★ Refinement composes
theorem Simulation.trans {σ α β : Type} {C : System σ} {B : System α} {A : System β}
    {R : σ → α → Prop} {S : α → β → Prop} (h₁ : Simulation C B R) (h₂ : Simulation B A S) :
    Simulation C A (fun c a => ∃ b, R c b ∧ S b a) := by
  constructor
  · intro c hc
    obtain ⟨b, hb, hR⟩ := h₁.init c hc
    obtain ⟨a, ha, hS⟩ := h₂.init b hb
    exact ⟨a, ha, b, hR, hS⟩
  · intro c c' a ⟨b, hR, hS⟩ n
    obtain ⟨b', hb, hR'⟩ := h₁.next c c' b hR n
    rcases hb with hb | rfl
    · obtain ⟨a', ha, hS'⟩ := h₂.next b b' a hS hb
      exact ⟨a', ha, b', hR', hS'⟩
    · exact ⟨a, .inr rfl, b', hR', hS⟩

-- 7b.7 ★★ A sound rule for multiplication
def mulItv (i j : Itv) : Itv := ⟨i.lo * j.lo, i.hi * j.hi⟩
theorem mulItv_sound {i j : Itv} {x y : Nat} (hx : i.Has x) (hy : j.Has y) :
    (mulItv i j).Has (x * y) :=
  ⟨Nat.mul_le_mul hx.1 hy.1, Nat.mul_le_mul hx.2 hy.2⟩

-- 7b.8 ★★★ Splitting a deposit never wins shares
def sharesFor (assets totalShares totalAssets : Nat) : Nat := assets * totalShares / totalAssets
theorem split_deposit (a b S A : Nat) (hA : 0 < A) :
    sharesFor a S A + sharesFor b S A ≤ sharesFor (a + b) S A := by
  unfold sharesFor
  rw [Nat.le_div_iff_mul_le hA, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

end Solutions.M07b
