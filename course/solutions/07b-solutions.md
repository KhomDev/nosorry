# Solutions · 07b The theory of verification

Exercises: [07b · The theory of verification](../07b-verification-theory.md#exercises) · Compiled solutions: [`Solutions/M07b.lean`](../../Solutions/M07b.lean)

Try each exercise for at least 20 minutes first. If your proof is different and Lean accepts it, it is right.

---

## 7b.1 ★ Inductive invariants combine

Each half is preserved by its own proof. The converse is false: `I ∧ J` can be inductive while `I` alone is not, because the step for `I` may need `J`. In `lots`, "sold ≠ 105" is not inductive, but together with "sold is a multiple of 10" it is. That is what strengthening means.

```lean
theorem Inductive.and {σ : Type} {M : System σ} {I J : σ → Prop}
    (hI : M.Inductive I) (hJ : M.Inductive J) : M.Inductive (fun s => I s ∧ J s) :=
  ⟨fun s h => ⟨hI.init s h, hJ.init s h⟩,
   fun s s' h n => ⟨hI.next s s' h.1 n, hJ.next s s' h.2 n⟩⟩
```

## 7b.2 ★★ Find the strengthening

A counterexample to induction: `supply = 5, minted = 0, burned = 0`. Burning 5 gives `burned = 5 > 0 = minted`. The state is unreachable, because the supply can only come from minting. That reason is the accounting identity `supply + burned = minted`, which is inductive and implies the goal. Bookkeeping equations are the first thing to try as a strengthening.

```lean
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
```

## 7b.3 ★★ Safety properties combine

If the conjunction fails, one of the two fails, and that one already provides a finite point of no return. The same statement for liveness is *false*: "eventually the state is always 0" and "eventually the state is always 1" are both liveness properties, and no trace satisfies both.

```lean
theorem Safety.and {σ : Type} {P Q : Trace σ → Prop} (hP : Safety P) (hQ : Safety Q) :
    Safety (fun t => P t ∧ Q t) := by
  intro t h
  by_cases hp : P t
  · obtain ⟨n, hn⟩ := hQ t (fun hq => h ⟨hp, hq⟩)
    exact ⟨n, fun u hu hpq => hn u hu hpq.2⟩
  · obtain ⟨n, hn⟩ := hP t hp
    exact ⟨n, fun u hu hpq => hn u hu hpq.1⟩
```

## 7b.4 ★★ Only the trivial property is both

If a trace violated `P`, safety would give a finite prefix that no continuation can repair, and liveness would give a continuation that satisfies `P`. So a specification with real content is pure safety, pure liveness, or a combination of two different parts.

```lean
theorem safety_and_liveness {σ : Type} {P : Trace σ → Prop} (hs : Safety P) (hl : Liveness P) :
    ∀ t, P t := by
  intro t
  apply Classical.byContradiction
  intro h
  obtain ⟨n, hn⟩ := hs t h
  obtain ⟨u, hu, hP⟩ := hl t n
  exact hn u hu hP
```

## 7b.5 ★★★ An exit nobody can close

`always_exit` is one step from anywhere: the exit has no precondition at all. That is the design goal, stated as a proof. `withExit_solvent` shows that the new function pays out exactly what was owed. In a real contract the exit should be per user, and you would have to check that no user's exit depends on another user, on an oracle, or on a token that may refuse the transfer.

```lean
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
```

## 7b.6 ★★ Refinement composes

The composed relation says "there is a state in between". The interesting case is a stuttering step in the first simulation: then the middle state does not move, so the abstract one does not move either.

```lean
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
```

## 7b.7 ★★ A sound rule for multiplication

Multiplication is monotone on naturals, so the smallest product comes from the two lower ends and the largest from the two upper ends. For intervals of naturals, both ends are actually attained. The imprecision is again about lost relations: for `x` in 0 to 10, `x * (10 - x)` is at most 25, but `mulItv ⟨0, 10⟩ ⟨0, 10⟩` reports 0 to 100. With signed numbers this simple rule would be unsound, because a product of two negative ends is positive.

```lean
def mulItv (i j : Itv) : Itv := ⟨i.lo * j.lo, i.hi * j.hi⟩
theorem mulItv_sound {i j : Itv} {x y : Nat} (hx : i.Has x) (hy : j.Has y) :
    (mulItv i j).Has (x * y) :=
  ⟨Nat.mul_le_mul hx.1 hy.1, Nat.mul_le_mul hx.2 hy.2⟩
```

## 7b.8 ★★★ Splitting a deposit never wins shares

Turn "at most the quotient" into "times the divisor is at most the dividend", distribute, and use that `(x / A) * A ≤ x` for each part. So splitting a deposit never gains shares when the conversion rounds down. The theorem compares the calls at a *fixed* exchange rate. In a real vault the first deposit changes `S` and `A`, so a complete analysis must also show that the rate does not move in the depositor's favour in between.

```lean
def sharesFor (assets totalShares totalAssets : Nat) : Nat := assets * totalShares / totalAssets
theorem split_deposit (a b S A : Nat) (hA : 0 < A) :
    sharesFor a S A + sharesFor b S A ≤ sharesFor (a + b) S A := by
  unfold sharesFor
  rw [Nat.le_div_iff_mul_le hA, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
```
