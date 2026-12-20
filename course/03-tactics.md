# 03 · The tactic toolkit

**Prerequisites:** [02](./02-propositions-as-types.md).

**This file covers:** choosing a tactic from the shape of the goal, `omega`, `simp`, `rw`, `decide`, reasoning about storage writes, branches, induction, function equality, `calc`, structuring a proof (`have`, `refine`, `rcases`, `<;>`), loops and loop invariants, testing a conjecture before proving it, and what automation adds to your trusted base.

**This file does not cover:** modeling a whole contract. That is [04](./04-modeling-contracts.md).

Code: [`NoSorry/M03.lean`](../NoSorry/M03.lean) · Exercises: [`Exercises/M03.lean`](../Exercises/M03.lean) · Solutions: [explained](./solutions/03-solutions.md), [compiled](../Solutions/M03.lean)

---

Tactics are commands that transform the current goal until nothing is left. About fifteen tactics carry nearly all contract proofs. This module teaches them through the shape of the goal, because the shape tells you which tactic to reach for.

## 3.1 Read the goal, pick the tactic

In the infoview, hypotheses sit above the `⊢` line and the goal sits below it. Look at the outermost symbol.

| Goal looks like | First move | Effect |
| --- | --- | --- |
| `P → Q` or `∀ x, …` | `intro h` / `intro x` | moves it into the hypotheses |
| `P ∧ Q` or `P ↔ Q` | `constructor` | two goals, one per side |
| `P ∨ Q` | `left` or `right` | pick the side you can prove |
| `∃ x, P x` | `exists 5` or `refine ⟨5, ?_⟩` | supply the witness |
| `¬P` | `intro h` | goal becomes `False` |
| `a = b` with a definition inside | `unfold f` or `simp [f]` | expose the body |
| `a = b`, `a ≤ b` over Nat/Int, linear | `omega` | solved outright |
| a concrete closed question | `decide` | solved by evaluation |
| `if c then … else …` or `match` | `split` | one goal per branch |
| about a list or Nat, needs every case | `induction x` | base case + step case |
| about two functions being equal | `funext x` | compare them pointwise |
| exactly a hypothesis `h` | `exact h` | done |

| A hypothesis looks like | Move |
| --- | --- |
| `h : P ∧ Q` | `obtain ⟨hp, hq⟩ := h` |
| `h : P ∨ Q` | `cases h with \| inl hp => … \| inr hq => …` or `rcases h with hp \| hq` |
| `h : ∃ x, P x` | `obtain ⟨x, hx⟩ := h` |
| `h : a = b` | `rw [h]` (or `subst h` when `a` or `b` is a variable) |
| `h : P → Q` and the goal is `Q` | `apply h` |
| `h : False`, or two contradicting hypotheses | `contradiction` or `omega` |
| `h : .ok x = .error e` or another constructor clash | `simp at h` or `cases h` (closes the goal) |
| `h : .ok x = .ok y` | `simp at h` or `injection h` (gives `x = y`) |

## 3.2 The workhorses

**`omega`** decides linear arithmetic over `Nat` and `Int`: `+`, `-` (including truncating `Nat` subtraction), multiplication by numerals, `/` and `%` by numerals, and `∧ ∨ ¬ →` around them. It uses every hypothesis in context. A product of two variables, such as `a * b`, is treated as an opaque atom: `omega` will not multiply, but it will reason about `a * b` as one unknown number.

```lean
example (a b : Nat) (h : a ≤ b) : b - a + a = b := by omega
example (x : Nat) : x * 30 / 10000 ≤ x := by omega
example (bal amt : Nat) (h : ¬ amt ≤ bal) : bal - amt = 0 := by omega
```

**`simp`** rewrites with a large library of simplification lemmas plus any you give it. `simp [f, g]` also unfolds `f` and `g`. `simp only […]` uses only what you list, which makes proofs faster and more stable across Lean versions. `simp at h` simplifies a hypothesis. `simp_all` simplifies everything with everything.

**`rw [h]`** rewrites the goal left to right with the equation `h`. `rw [← h]` goes right to left. Unlike `simp`, it does exactly one thing, so you always know what happened.

**`decide`** evaluates a closed decidable statement. **`exact?`** searches the library for a lemma that closes the goal, and **`simp?`** tells you which lemmas `simp` used so you can make the call explicit.

## 3.3 Reasoning about storage writes

Recall from Module 01:

```lean
abbrev Address := Nat

def setKey (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x = k then v else m x
```

Two lemmas describe it completely: reading the key you wrote gives the new value, and reading any other key gives the old one.

```lean
@[simp] theorem setKey_same (m : Address → Nat) (k : Address) (v : Nat) :
    setKey m k v k = v := by
  simp [setKey]

@[simp] theorem setKey_other (m : Address → Nat) (k x : Address) (v : Nat)
    (h : x ≠ k) : setKey m k v x = m x := by
  simp [setKey, h]
```

The `@[simp]` attribute adds them to `simp`'s lemma set, so later proofs simplify storage reads automatically. In every contract proof you will split on "is this the address that was written?", and these two lemmas handle each side. This pair is the Lean form of what verification people call *frame reasoning*: a write changes one slot and nothing else.

## 3.4 Branches: split and by\_cases

Contract code is full of `require` checks. In the model they become `if`, and proofs must handle each branch.

```lean
def withdraw (bal amt : Nat) : Except String Nat :=
  if amt ≤ bal then .ok (bal - amt) else .error "insufficient balance"

-- postcondition: on success, nothing was created or destroyed
theorem withdraw_ok {bal amt r : Nat} (h : withdraw bal amt = .ok r) :
    r + amt = bal := by
  unfold withdraw at h
  split at h
  next hle =>          -- branch amt ≤ bal; h : .ok (bal - amt) = .ok r
    simp at h          -- h : bal - amt = r
    omega
  next =>              -- branch ¬ amt ≤ bal; h : .error _ = .ok r
    simp at h          -- contradiction, goal closed
```

`split at h` splits on the first `if` or `match` inside `h`; `next hle =>` names the branch condition. `by_cases h : x = k` does the same for any decidable proposition you choose, which is how you split on "same address or not".

## 3.5 Induction

To prove something for every list or every number, prove it for the empty case and show the step preserves it.

```lean
def sumList : List Nat → Nat
  | []      => 0
  | x :: xs => x + sumList xs

theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.cons_append, sumList, ih]
    omega
```

In the `cons` case, `ih` is the statement for the shorter list `xs`. When a proof by induction gets stuck because a fixed argument changes in the recursive call (a running balance, say), add `generalizing b` after `induction xs` so the hypothesis holds for every `b`. Exercise 3.4 needs this, and 3.10 explains why.

## 3.6 Functions equal pointwise

Two mappings are equal when they agree on every key. `funext x` turns `f = g` into `f x = g x`:

```lean
theorem setKey_setKey_same (m : Address → Nat) (k : Address) (v w : Nat) :
    setKey (setKey m k v) k w = setKey m k w := by
  funext x
  by_cases h : x = k <;> simp [setKey, h]
```

This is "a second write to the same slot overwrites the first", a fact you will use when you check that a model does not double-count a storage update. `t₁ <;> t₂` runs `t₂` on every goal `t₁` produces.

## 3.7 Chains of inequalities

`calc` writes a proof as a readable chain, the way you would on paper:

```lean
example (a b c : Nat) (h1 : a ≤ b) (h2 : b < c) : a < c := by
  calc a ≤ b := h1
    _ < c := h2
```

## 3.8 Automation and trust

- **`grind`** (recent Lean versions) combines congruence closure, case splitting and arithmetic. Try it when a goal needs several facts combined; fall back to explicit steps when it fails. Every proof in this repository is written without it, so you can see each step.
- **`native_decide`** evaluates with compiled code instead of the kernel. It is fast, but it adds the compiler to your trusted base and shows up as an extra axiom in `#print axioms`. Avoid it in final deliverables.
- **`bv_decide`** (Module 06) can do the same thing behind your back. Read 6.2.
- **`sorry`** closes any goal and marks the proof incomplete. Use it freely while sketching; a proof is finished only when `#print axioms` no longer lists `sorryAx`.

## 3.9 Structuring a proof

Long proofs stay readable when you state intermediate facts and let a finishing tactic combine them.

```lean
example (a b : Nat) (h : a ≤ b) : a ≤ b + 1 ∧ a - b = 0 := by
  refine ⟨?_, ?_⟩ <;> omega

example (bal amt fee : Nat) : bal - amt - fee ≤ bal := by
  have h1 : bal - amt ≤ bal := Nat.sub_le bal amt
  have h2 : bal - amt - fee ≤ bal - amt := Nat.sub_le (bal - amt) fee
  exact Nat.le_trans h2 h1

example (x : Nat) (h : x = 3 ∨ x = 5) : x % 2 = 1 := by
  rcases h with rfl | rfl <;> decide
```

- `refine ⟨?_, ?_⟩` builds a pair and leaves each `?_` as a new goal.
- `have name : statement := proof` adds a fact. Name the facts the finishing tactic needs; `omega` and `simp` pick them up from the context.
- `rcases h with rfl | rfl` splits an `∨` and substitutes each equation at once.

## 3.10 Loops are recursion; loop invariants are induction hypotheses

Solidity loops become recursive functions. The loop counter becomes the recursion argument, and the variables the loop updates become arguments that change in the recursive call.

```lean
-- for (uint i = 0; i < n; i++) { total += rate; }
def accrueLoop (total rate : Nat) : Nat → Nat
  | 0     => total
  | n + 1 => accrueLoop (total + rate) rate n

theorem accrueLoop_eq (total rate n : Nat) :
    accrueLoop total rate n = total + n * rate := by
  induction n generalizing total with
  | zero => simp [accrueLoop]
  | succ n ih =>
    simp only [accrueLoop, ih, Nat.succ_mul]
    omega
```

The statement is the loop's closed form. The induction hypothesis is the loop invariant. And `generalizing total` is not a trick: it says the invariant must hold *for every starting value of the accumulator*, because the recursive call starts from `total + rate`, not from `total`. If your induction gets stuck with an `ih` about the wrong accumulator, you forgot to generalize. In an audit, a loop whose closed form you cannot state is a loop you do not yet understand.

## 3.11 Test before you prove

Before spending an hour on a proof, check that the statement is true. For anything about wrapping arithmetic, check it on a small word size first: `decide` can enumerate every case of `Fin 16`.

```lean
-- a false conjecture, refuted on a small type by brute force
example : ¬ ∀ a b : Fin 16, a + b ≥ a := by decide

-- a true one, checked on every 4-bit pair before proving it in general
example : ∀ a b : Fin 16, (a + b) - b = a := by decide
```

This does not prove the 256-bit statement, but it costs seconds, and a false claim fails here immediately. The stuck-proof checklist:

1. Is the statement true? `#eval` it on edge cases, `decide` it on a small type.
2. Is the goal what you think? Read the infoview, not your memory of the code.
3. Did `simp` do something unexpected? Replace it with `simp?` and read the lemma list.
4. Is a fact missing? State it with `have`, prove it separately (with `sorry` at first), and see whether the main goal closes.
5. Still stuck? The property may be false in a case you have not imagined. Try to prove its negation.

## Exercises

The stubs are in [`Exercises/M03.lean`](../Exercises/M03.lean). They use `setKey`, `withdraw`, `sumList` from this module and `Action`, `applyAction`, `replay` restated from Module 01.

```lean
-- 3.1 ★ omega drills
example (x y z : Nat) (h1 : x < y) (h2 : y < z) : x + 1 < z := sorry
example (a b : Nat) (h : a ≤ b) : b - a + a = b := sorry
example (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := sorry
example (bal amt fee : Nat) (h : amt + fee ≤ bal) : bal - amt - fee + fee + amt = bal := sorry

-- 3.2 ★ a failed withdrawal means the balance was too small
theorem withdraw_err {bal amt : Nat} {e : String}
    (h : withdraw bal amt = .error e) : bal < amt := sorry

-- 3.3 ★★ writes to different slots commute
theorem setKey_comm (m : Address → Nat) (k1 k2 : Address) (v1 v2 : Nat)
    (hne : k1 ≠ k2) :
    setKey (setKey m k1 v1) k2 v2 = setKey (setKey m k2 v2) k1 v1 := sorry

-- 3.4 ★★ replaying deposits adds them up (needs `generalizing`)
theorem replay_deposits (l : List Nat) (b : Nat) :
    replay b (l.map Action.deposit) = b + sumList l := sorry
```

**3.5 ★★ Withdrawals never increase the balance.**

```lean
theorem replay_withdrawals (l : List Nat) (b : Nat) :
    replay b (l.map Action.withdraw) ≤ b := sorry
```

**3.6 ★★★ Two withdrawals in a row.** `do` notation unfolds to nested `match`. Here it is written out:

```lean
def withdrawTwice' (bal a b : Nat) : Except String Nat :=
  match withdraw bal a with
  | .error e => .error e
  | .ok bal1 => withdraw bal1 b
```

```lean
theorem withdrawTwice'_ok {bal a b r : Nat}
    (h : withdrawTwice' bal a b = .ok r) :
    a + b ≤ bal ∧ r = bal - a - b := sorry
```

Hint: `unfold withdrawTwice' at h`, then `split at h`. In the `.ok` branch, `next bal1 h1 =>` names the equation `h1 : withdraw bal a = .ok bal1`. Use `withdraw_ok` from 3.4 on both `h1` and `h` rather than unfolding again.

**3.7 ★★ A loop invariant.** This loop subtracts `amt` from `bal` `n` times (as a saturating model):

```lean
-- for (uint i = 0; i < n; i++) { bal -= amt; }   (inside `unchecked`, saturating model)
def drainLoop (bal amt : Nat) : Nat → Nat
  | 0     => bal
  | n + 1 => drainLoop (bal - amt) amt n
```

Prove its closed form:

```lean
theorem drainLoop_eq (bal amt n : Nat) : drainLoop bal amt n = bal - n * amt := sorry
```

Then answer: inside a real `unchecked` block, `bal - amt` wraps instead of stopping at 0. Which part of this model would you have to change, and would the closed form survive?

**3.8 ★ A no-op write.** Writing the value a slot already holds changes nothing:

```lean
theorem setKey_self (m : Address → Nat) (k : Address) : setKey m k (m k) = m := sorry
```

## Audit lens

- **`setKey_same` and `setKey_other` are your frame reasoning.** Most real bugs are writes to the wrong slot or a missed write. Proving "every other key is unchanged" is how you show a function has no side effects you did not intend.
- **`split` mirrors `require`.** Each `require` in Solidity becomes one branch in the proof. A branch you cannot close is a path the developers did not think through.
- **Reuse postconditions.** 3.6 is easiest when you reuse `withdraw_ok` instead of unfolding everything. The same habit scales: prove a small lemma per function, then compose them for multi-call flows.
- **Every loop gets a closed form.** Reward accrual, interest compounding, batch distributions: state what the loop computes in one line, then prove it. Loops whose closed form is surprising are where precision and gas findings live.

---

Previous: [02 · Propositions as types](./02-propositions-as-types.md) · Next: [04 · Modeling contracts](./04-modeling-contracts.md)
