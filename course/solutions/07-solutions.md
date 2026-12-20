# Solutions · 07 Traces and reentrancy

Exercises: [07 · Traces and reentrancy](../07-traces-and-reentrancy.md#exercises) · Compiled solutions: [`Solutions/M07.lean`](../../Solutions/M07.lean)

Try each exercise for at least 20 minutes first. A solution you read teaches far less than one you fight for. There is usually more than one correct proof: if yours is different and Lean accepts it, it is right.

`NoSorry/M07.lean` restates the Module 04 bank and the Module 05 sum lemmas, so everything here imports one file. The solvency proofs (7.2, 7.3, 7.6) reuse the Module 05 recipe: a pointwise equation, `sumOver_shift`, then `omega`.

---

## 7.1 Owner never zero

`ostep` turns each reverting call into a no-op with a `match`. The step lemma has two cases: `increment` never touches the owner, and a successful `transferOwnership` rejects 0 (the second `split` shows the zero-address check). `inv_of_reachable` lifts it to every reachable state.

```lean
inductive OCall where
  | increment (sender : Address)
  | transferOwnership (sender newOwner : Address)

def ostep (s : OwnedCounter) : OCall → OwnedCounter
  | .increment a =>
    match increment s { sender := a } with
    | .ok s'    => s'
    | .error _  => s
  | .transferOwnership a n =>
    match transferOwnership s { sender := a } n with
    | .ok s'    => s'
    | .error _  => s

theorem ostep_owner (s : OwnedCounter) (c : OCall) (h : s.owner ≠ 0) :
    (ostep s c).owner ≠ 0 := by
  cases c with
  | increment a =>
    simp only [ostep]
    split
    next s' hs =>
      unfold increment at hs
      split at hs
      next => simp at hs; subst hs; exact h
      next => simp at hs
    next => exact h
  | transferOwnership a n =>
    simp only [ostep]
    split
    next s' hs =>
      rw [(transferOwnership_post hs).1]
      unfold transferOwnership at hs
      split at hs
      next =>
        split at hs
        next => simp at hs
        next hn => exact hn
      next => simp at hs
    next => exact h

theorem owner_nonzero (init : OwnedCounter) (h0 : init.owner ≠ 0) :
    ∀ s, Reachable ostep init s → s.owner ≠ 0 :=
  inv_of_reachable ostep init (fun s => s.owner ≠ 0) h0 ostep_owner
```

## 7.2 Not inductive

The `∃` is the counterexample state from the module: after Alice withdraws 60, Bob's 60 is owed and nothing is held. The strengthened `sumOver` invariant goes through for `deposit`: the pointwise equation puts `ctx.value` on the *in* side for the sender.

```lean
def sBad : Bank := { bal := fun a => if a = 1 ∨ a = 2 then 60 else 0, ethHeld := 60 }

example : (∀ a, sBad.bal a ≤ sBad.ethHeld) ∧
    ∃ s' amt, withdrawAll sBad { sender := 1 } = .ok (s', amt) ∧ s'.bal 2 > s'.ethHeld := by
  constructor
  · intro a
    simp only [sBad]
    split <;> omega
  · exact ⟨_, _, rfl, by decide⟩

theorem deposit_solvent (s : Bank) (ctx : Ctx) (accts : List Address)
    (hocc : occ ctx.sender accts = 1) (hinv : sumOver accts s.bal ≤ s.ethHeld) :
    sumOver accts (deposit s ctx).bal ≤ (deposit s ctx).ethHeld := by
  have key := sumOver_shift accts s.bal (deposit s ctx).bal (fun _ => 0)
    (ind ctx.sender ctx.value)
    (fun x => by
      by_cases h : x = ctx.sender
      · rw [h]; simp [deposit, ind]
      · simp [deposit, ind, h])
  rw [sumOver_ind, hocc, sumOver_zero] at key
  have he : (deposit s ctx).ethHeld = s.ethHeld + ctx.value := rfl
  omega
```

## 7.3 Withdrawal keeps solvency

Withdrawal zeroes the sender's balance and lowers `ethHeld` by the same amount, so the sum drops by exactly what the contract paid. That is why the *sum* invariant is inductive when the per-account one was not.

```lean
theorem withdrawAll_solvent {s s' : Bank} {ctx : Ctx} {amt : Nat} (accts : List Address)
    (hocc : occ ctx.sender accts = 1) (hinv : sumOver accts s.bal ≤ s.ethHeld)
    (h : withdrawAll s ctx = .ok (s', amt)) : sumOver accts s'.bal ≤ s'.ethHeld := by
  unfold withdrawAll at h
  split at h
  next => simp at h
  next =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have key := sumOver_shift accts s.bal (setKey s.bal ctx.sender 0)
      (ind ctx.sender (s.bal ctx.sender)) (fun _ => 0)
      (fun x => by
        by_cases hx : x = ctx.sender
        · rw [hx]; simp [ind]
        · simp [ind, hx])
    rw [sumOver_ind, hocc, sumOver_zero] at key
    show sumOver accts (setKey s.bal ctx.sender 0) ≤ s.ethHeld - s.bal ctx.sender
    omega
```

## 7.4 Reentrancy guard

`guarded_reentry` is the heart of it: any call while locked returns the state unchanged and pays 0. The outer call then pays `amt + 0`, however deep the attacker tries to go.

```lean
def withdrawGuarded (s : GBank) (a : Address) : Nat → GBank × Nat
  | 0 =>
    if s.locked then (s, 0) else
    ({ s with ethHeld := s.ethHeld - s.bal a, bal := setKey s.bal a 0 }, s.bal a)
  | n + 1 =>
    if s.locked then (s, 0) else
    let amt := s.bal a
    let s1 := { s with ethHeld := s.ethHeld - amt, locked := true }   -- lock, then send
    let r := withdrawGuarded s1 a n                                  -- re-entry hits the lock
    ({ r.1 with bal := setKey r.1.bal a 0, locked := false }, amt + r.2)

theorem guarded_reentry (s : GBank) (a : Address) (n : Nat) (h : s.locked = true) :
    withdrawGuarded s a n = (s, 0) := by
  cases n <;> simp [withdrawGuarded, h]

theorem withdrawGuarded_paid (s : GBank) (a : Address) (n : Nat) (h : s.locked = false) :
    (withdrawGuarded s a n).2 = s.bal a := by
  cases n <;> simp [withdrawGuarded, h, guarded_reentry]
```

## 7.5 Cross-function reentrancy

The attacker's ledger balance is still set when the fallback runs, so `transfer` moves it to `b` while the ETH for it is already on its way: the pair ends with twice the balance. With CEI the balance is 0 before the call and the callback moves nothing. A `nonReentrant` on `withdraw` alone would not help, because the re-entry goes into `transfer`, a different function; the lock has to be shared by every function that reads the state `withdraw` has not yet updated.

```lean
-- a re-enters through transfer, moving its unchanged ledger balance to accomplice b
def move (b : Address → Nat) (src dst : Address) (amt : Nat) : Address → Nat :=
  let b1 := setKey b src (b src - amt)
  setKey b1 dst (b1 dst + amt)

def withdrawCross (s : Bank) (a b : Address) : Bank × Nat :=
  let amt := s.bal a
  let s1 := { s with ethHeld := s.ethHeld - amt }              -- ETH sent
  let s2 := { s1 with bal := move s1.bal a b (s1.bal a) }      -- callback: transfer all to b
  ({ s2 with bal := setKey s2.bal a 0 }, amt)                   -- effect after interaction

theorem cross_extract (s : Bank) (a b : Address) (hab : a ≠ b) :
    (withdrawCross s a b).2 + (withdrawCross s a b).1.bal b = 2 * s.bal a + s.bal b := by
  simp [withdrawCross, move, setKey, Ne.symm hab]
  omega

def withdrawCrossCEI (s : Bank) (a b : Address) : Bank × Nat :=
  let amt := s.bal a
  let s1 := { s with bal := setKey s.bal a 0, ethHeld := s.ethHeld - amt }
  let s2 := { s1 with bal := move s1.bal a b (s1.bal a) }      -- callback moves 0
  (s2, amt)

theorem cross_cei (s : Bank) (a b : Address) (hab : a ≠ b) :
    (withdrawCrossCEI s a b).2 + (withdrawCrossCEI s a b).1.bal b = s.bal a + s.bal b := by
  simp [withdrawCrossCEI, move, setKey, Ne.symm hab]
```

## 7.6 The callback as an arbitrary trace

`inv_foldl` is `inv_of_reachable` for lists. The theorem then reduces to one fact: the state *at the external call* is already solvent. That is CEI stated as a theorem, and it holds for every callback trace the attacker could write.

```lean
theorem inv_foldl {S C : Type} (stepFn : S → C → S) (Inv : S → Prop)
    (hstep : ∀ s c, Inv s → Inv (stepFn s c)) :
    ∀ (cs : List C) (s : S), Inv s → Inv (cs.foldl stepFn s) := by
  intro cs
  induction cs with
  | nil => intro s h; exact h
  | cons c cs ih => intro s h; exact ih _ (hstep s c h)

-- CEI withdrawal whose ETH send runs an arbitrary callback trace `cb`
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
      ≤ (withdrawCEIWith stepFn cb s a).1.ethHeld := by
  apply inv_foldl stepFn (fun t => sumOver accts t.bal ≤ t.ethHeld) hstep
  -- what remains: the state at the external call is already solvent
  have key := sumOver_shift accts s.bal (setKey s.bal a 0) (ind a (s.bal a)) (fun _ => 0)
    (fun x => by
      by_cases hx : x = a
      · subst hx; simp [ind]
      · simp [ind, hx])
  rw [sumOver_ind, hocc, sumOver_zero] at key
  show sumOver accts (setKey s.bal a 0) ≤ s.ethHeld - s.bal a
  omega
```

## 7.7 Read-only reentrancy underprices

Mid-call the reserve has dropped but the supply has not, so the numerator shrinks over the same denominator. A protocol that lends against LP tokens loses when the price is too high (borrowers over-borrow); one that liquidates when collateral looks too cheap loses users' positions when the price is too low, which is what happened with dForce.

```lean
theorem removeVuln_underprices (p : Pool) (lp : Nat) :
    lpPrice (removeVuln p lp).1 ≤ lpPrice p := by
  simp only [removeVuln, lpPrice]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

example : ∃ p lp, lpPrice (removeVuln p lp).1 < lpPrice p :=
  ⟨pool0, 500, by simp [removeVuln, lpPrice, pool0]⟩
```

## 7.8 A sandwich turns a guarded swap into a revert

The attacker's swap of 500 moves the pool to (1500, 667); the victim's 100 then quotes 41, below `minOut = 90`, so the swap reverts. That is the guard working: the victim loses a transaction fee, not 49 tokens. The attacker's profit came from the missing or loose bound, never from the guarded swap.

```lean
example : ∃ p' out, swap amm0 500 0 = .ok (p', out) ∧ swap p' 100 90 = .error "slippage" :=
  ⟨{ x := 1500, y := 667 }, 333, by simp [swap, amountOut, amm0], by simp [swap, amountOut]⟩
```

---

Previous: [06 solutions](./06-solutions.md) · Next: [08 solutions](./08-solutions.md)
