# Solutions · 03 Tactics

Exercises: [03 · Tactics](../03-tactics.md#exercises) · Compiled solutions: [`Solutions/M03.lean`](../../Solutions/M03.lean)

Try each exercise for at least 20 minutes first. A solution you read teaches far less than one you fight for. There is usually more than one correct proof: if yours is different and Lean accepts it, it is right.

---

## 3.1 Omega drills

Linear arithmetic over `Nat` and `Int`, including truncated subtraction and `%`/`/` by literals, is `omega`'s job. If `omega` fails, a hypothesis is missing; it is not a reason to try another tactic.

```lean
example (x y z : Nat) (h1 : x < y) (h2 : y < z) : x + 1 < z := by omega
example (a b : Nat) (h : a ≤ b) : b - a + a = b := by omega
example (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by omega
example (bal amt fee : Nat) (h : amt + fee ≤ bal) : bal - amt - fee + fee + amt = bal := by omega
```

## 3.2 A failed withdrawal means the balance was too small

`split at h` gives one goal per branch of the `if`. In the success branch `h : .ok _ = .error e` is contradictory and `simp` closes it; in the failure branch the negated condition is exactly what `omega` needs.

```lean
theorem withdraw_err {bal amt : Nat} {e : String}
    (h : withdraw bal amt = .error e) : bal < amt := by
  unfold withdraw at h
  split at h
  next => simp at h          -- .ok _ = .error _ is impossible
  next hle => omega          -- hle : ¬ amt ≤ bal
```

## 3.3 Writes to different slots commute

Prove function equality pointwise with `funext`, then split on whether `x` is each key. The case `x = k1 ∧ x = k2` contradicts `hne`; `simp` with both directions of `hne` handles the rest.

```lean
theorem setKey_comm (m : Address → Nat) (k1 k2 : Address) (v1 v2 : Nat)
    (hne : k1 ≠ k2) :
    setKey (setKey m k1 v1) k2 v2 = setKey (setKey m k2 v2) k1 v1 := by
  funext x
  by_cases h1 : x = k1 <;> by_cases h2 : x = k2
  · exact absurd (h1.symm.trans h2) hne
  all_goals simp [setKey, h1, h2, hne, Ne.symm hne]
```

## 3.4 Replaying deposits adds them up (needs `generalizing`)

The starting balance changes on every step, so the induction hypothesis must hold for *every* `b`: that is what `generalizing b` does. Without it the hypothesis is about the original `b` and the step case is stuck.

```lean
theorem replay_deposits (l : List Nat) (b : Nat) :
    replay b (l.map Action.deposit) = b + sumList l := by
  induction l generalizing b with
  | nil => simp [replay, sumList]
  | cons x xs ih =>
    simp only [List.map_cons, replay, applyAction, ih, sumList]
    omega
```

## 3.5 Withdrawals never increase the balance

Same induction shape. Instantiate the hypothesis at `b - x` and `omega` chains the two inequalities.

```lean
theorem replay_withdrawals (l : List Nat) (b : Nat) :
    replay b (l.map Action.withdraw) ≤ b := by
  induction l generalizing b with
  | nil => simp [replay]
  | cons x xs ih =>
    simp only [List.map_cons, replay, applyAction]
    have := ih (b - x)
    omega
```

## 3.6 Two withdrawals in a row

`split at h` on the `match` gives the error case (contradiction) and the success case with the intermediate balance `bal1`. `withdraw_ok` turns both successes into equations, and `omega` solves the system.

```lean
theorem withdrawTwice'_ok {bal a b r : Nat}
    (h : withdrawTwice' bal a b = .ok r) :
    a + b ≤ bal ∧ r = bal - a - b := by
  unfold withdrawTwice' at h
  split at h
  next => simp at h
  next bal1 h1 =>
    have e1 := withdraw_ok h1   -- bal1 + a = bal
    have e2 := withdraw_ok h    -- r + b = bal1
    constructor <;> omega
```

## 3.7 A loop invariant

The loop is a recursion on `n`, so the proof is an induction on `n` generalizing `bal`. `Nat.succ_mul` rewrites `(n + 1) * amt` into the shape `omega` matches.

```lean
theorem drainLoop_eq (bal amt n : Nat) : drainLoop bal amt n = bal - n * amt := by
  induction n generalizing bal with
  | zero => simp [drainLoop]
  | succ n ih =>
    simp only [drainLoop, ih, Nat.succ_mul]
    omega
```

## 3.8 A no-op write

Pointwise again. At `x = k`, `subst` replaces `x` and both sides are `m k`; elsewhere `setKey` returns `m x` directly.

```lean
theorem setKey_self (m : Address → Nat) (k : Address) : setKey m k (m k) = m := by
  funext x
  by_cases h : x = k
  · subst h; simp [setKey]
  · simp [setKey, h]
```

---

Previous: [02 solutions](./02-solutions.md) · Next: [04 solutions](./04-solutions.md)
