# Solutions · 02b Type theory

Exercises: [02b · Type theory](../02b-type-theory.md#exercises) · Compiled solutions: [`Solutions/M02b.lean`](../../Solutions/M02b.lean)

Try each exercise for at least 20 minutes first. If your proof is different and Lean accepts it, it is right.

---

## 2b.1 ★ Predict the universe

| Term | Type | Why |
| --- | --- | --- |
| `List Nat` | `Type` | a list of ordinary data is ordinary data |
| `List Type` | `Type 1` | its elements live in `Type 1` |
| `Nat → Prop` | `Type` | predicates are data; the *result* `Prop` is a universe, not a proposition |
| `∀ n : Nat, n = n` | `Prop` | the result is a proposition, so the whole is one |
| `(α : Type) → List α` | `Type 1` | it ranges over `Type` |
| `Prop → Prop` | `Type` | the same reason as `Nat → Prop` |

The third row is the one people miss. `n = n` is a proposition, so `∀ n, n = n` is one. `Prop` itself is not a proposition, so `Nat → Prop` is not one.

## 2b.2 ★ Appending vectors

In the `cons` case the goal is `Vec α (m + (n + 1))`, and the constructor produces `Vec α ((m + n) + 1)`. Addition recurses on its second argument, so the two are definitionally equal, and no cast is needed. With `n + m` the type would be `Vec α ((n + 1) + m)`, which does not reduce to `(n + m) + 1`. You would need `Nat.succ_add` and a cast.

```lean
def Vec.append {α : Type} {n m : Nat} : Vec α n → Vec α m → Vec α (m + n) :=
  fun v w =>
    match v with
    | .nil       => w
    | .cons a as => .cons a (Vec.append as w)
#eval (Vec.append recipients amounts).toList     -- [7, 9, 100, 50]
```

## 2b.3 ★★ Induction by hand

The recursion is on `b`, because addition computes on its second argument. For `b = 0` both sides reduce to `a + 1`. In the step, `ih` equates the two sides for `k`, and applying `Nat.succ` to both gives the claim for `k + 1`. The `induction` tactic would build the same term.

```lean
theorem succ_add' (a b : Nat) : (a + 1) + b = (a + b) + 1 :=
  Nat.rec (motive := fun k => (a + 1) + k = (a + k) + 1) rfl
    (fun _ ih => congrArg Nat.succ ih) b
```

## 2b.4 ★ Transitivity of your own equality

Read `h₂` as "`c` may replace `b`". The property to transport is `MyEq a x`; it holds for `b` by `h₁`, so it holds for `c`.

```lean
theorem MyEq.trans {α : Type} {a b c : α} (h₁ : MyEq a b) (h₂ : MyEq b c) : MyEq a c :=
  h₂.subst (P := fun x => MyEq a x) h₁
```

## 2b.5 ★ Your own existential

Both directions take the pair apart and rebuild it. This is allowed because the result is again a proposition. Turning `MyExists P` into a subtype would be rejected (2b.8).

```lean
theorem myExists_iff {α : Type} (P : α → Prop) : MyExists P ↔ ∃ x, P x :=
  ⟨fun ⟨w, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, h⟩⟩
```

## 2b.6 ★★ Completeness of an inductive predicate

Induction on `b`. If `a` is exactly one below, use `direct`. Otherwise `a < b`, so the induction hypothesis reaches `b`, and one more `direct` step reaches `b + 1`. Together with `Owes.lt`, the predicate is now known to be *exactly* `<`. For a specification written as an inductive predicate, proving both directions is how you show that the rules are neither too weak nor too strong.

```lean
theorem Owes.of_lt {a b : Nat} (h : a < b) : Owes a b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hab : a = b
    · exact .direct (by omega)
    · exact .via (ih (by omega)) (.direct rfl)
```

## 2b.7 ★★★ A function on a quotient

`Quot.lift` needs a proof that related lists give equal results. After `Quot.sound`, the goal is that the two longer lists agree on every balance. `balanceOf_cons` splits each side into the new entry plus the old balance, and the hypothesis `h a` equates the old balances. The last theorem holds by computation: lifting a function and applying it to `Quot.mk l` reduces to applying it to `l`.

```lean
theorem balanceOf_cons (e : Entry) (l : List Entry) (a : Nat) :
    balanceOf (e :: l) a = (if e.who = a then e.amt else 0) + balanceOf l a := by
  by_cases h : e.who = a <;> simp [balanceOf, h]
def Ledger.post (e : Entry) : Ledger → Ledger :=
  Quot.lift (fun l => Quot.mk sameLedger (e :: l)) (by
    intro l₁ l₂ h
    apply Quot.sound
    intro a
    rw [balanceOf_cons, balanceOf_cons, h a])
theorem Ledger.post_balance (e : Entry) (l : List Entry) (a : Nat) :
    (Ledger.post e (Quot.mk _ l)).balance a =
      (if e.who = a then e.amt else 0) + balanceOf l a :=
  balanceOf_cons e l a
```

## 2b.8 ★ A verified checker

`p.2 * 10 ≤ p.1 * 8` avoids division, and with it a rounding question. The last line is reflection: the kernel evaluates `allHealthy` on the list, gets `true`, and the theorem turns that into the statement about every position.

```lean
def allHealthy (l : List (Nat × Nat)) : Bool := l.all (fun p => p.2 * 10 ≤ p.1 * 8)
theorem allHealthy_iff (l : List (Nat × Nat)) :
    allHealthy l = true ↔ ∀ p ∈ l, p.2 * 10 ≤ p.1 * 8 := by
  simp [allHealthy]
example : ∀ p ∈ [(100, 80), (50, 10)], p.2 * 10 ≤ p.1 * 8 := (allHealthy_iff _).mp rfl
```
