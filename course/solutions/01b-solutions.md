# Solutions · 01b Lean syntax in depth

Exercises: [01b · Lean syntax in depth](../01b-lean-syntax-in-depth.md#exercises) · Compiled solutions: [`Solutions/M01b.lean`](../../Solutions/M01b.lean)

Try each exercise for at least 20 minutes first. If your proof is different and Lean accepts it, it is right.

---

## 1b.1 ★ Associativity of →

Going right, a function that wants a pair is given one: `⟨hp, hq⟩`. Going left, a pair is taken apart. This is currying from Module 01, applied to proofs.

```lean
example (P Q R : Prop) : (P ∧ Q → R) ↔ (P → Q → R) :=
  ⟨fun h hp hq => h ⟨hp, hq⟩, fun h hpq => h hpq.1 hpq.2⟩
```

## 1b.2 ★ Pattern matching

The comparison `amt > cap` is a proposition; Lean turns it into a `Bool` because the expected type is `Bool` and the comparison is decidable. The boundary matters: spending exactly the cap is allowed.

```lean
def spends : Call → Nat → Bool :=
  fun c cap =>
    match c with
    | .transfer _ amt => amt > cap
    | .approve _ amt  => amt > cap
    | .pause          => false
#eval spends (.transfer 1 10) 9     -- true
#eval spends (.approve 1 9) 9       -- false
#eval spends .pause 0               -- false
```

## 1b.3 ★★ Well-founded recursion

The name `h` in `if h : n ≤ 1` is what makes the proof possible. In the `else` branch, `omega` sees `¬ n ≤ 1` and proves `n / 2 < n`. Without the name, the fact would not be available, and for `n = 0` the claim is false. The check uses `simp [halvings]`, because `rfl` does not unfold well-founded recursion.

```lean
def halvings (n : Nat) : Nat :=
  if h : n ≤ 1 then 0 else 1 + halvings (n / 2)
termination_by n
decreasing_by omega
#eval halvings 1024                 -- 10
example : halvings 8 = 3 := by simp [halvings]
```

## 1b.4 ★★ A lawful instance for pairs

Each law for pairs is the same law twice, once per component. For commutativity, `simp` is not given `add_comm`, because rewriting with a commutativity law can go back and forth; `rw` with the explicit first argument applies it exactly once to each side.

```lean
instance {α β : Type} [LawfulAsset α] [LawfulAsset β] : LawfulAsset (α × β) where
  zero_add  := fun a => by simp [Asset.add, Asset.zero, LawfulAsset.zero_add]
  add_comm  := fun a b => by
    simp only [Asset.add]
    rw [LawfulAsset.add_comm a.1, LawfulAsset.add_comm a.2]
  add_assoc := fun a b c => by simp [Asset.add, LawfulAsset.add_assoc]
```

## 1b.5 ★★ Reasoning through do notation

`bind_ok_iff` takes one step off the chain at a time and names the intermediate balance. After two uses, `hx` and `hy` are facts about single `checkedSub` calls, and the rest is arithmetic. The same pattern works for a chain of any length, which unfolding everything does not.

```lean
theorem settle_ok {bal fee amt r : Nat} (h : settle bal fee amt = .ok r) :
    r + fee + amt = bal := by
  rw [settle_eq] at h
  obtain ⟨x, hx, h⟩ := bind_ok_iff.mp h
  obtain ⟨y, hy, h⟩ := bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  unfold checkedSub at hx hy
  split at hx <;> split at hy <;> simp_all
  omega
```

## 1b.6 ★★ The leaky monad keeps the write

Both branches end in the state `s + amt`: the write happened before the check, and `ExceptT` over `StateM` returns the state in either case. The same statement about `payTx` cannot even be written, because a failing `payTx` returns no state.

```lean
theorem payLeaky_state (amt s : Nat) : ((payLeaky amt).run.run s).2 = s + amt := by
  unfold payLeaky
  by_cases h : amt > 10 <;> simp [h] <;> rfl
```

## 1b.7 ★★ Checked subtraction on U8

The result must come with a proof that it is below 2^8. That follows from `a.property`: subtracting makes the value smaller. The specification `c + b = a` rules out both wrapping and truncation, since either would break the equation.

```lean
def subU8 (a b : U8) : Option U8 :=
  if b.val ≤ a.val then some ⟨a.val - b.val, by have := a.property; omega⟩ else none
theorem subU8_spec {a b c : U8} (h : subU8 a b = some c) : c.val + b.val = a.val := by
  unfold subU8 at h
  split at h
  next hle =>
    cases h
    exact Nat.sub_add_cancel hle
  next => cases h
```

## 1b.8 ★ Your own notation

`funext x` reduces the equality of two mappings to one key, and `storage` splits on whether `x` is that key.

```lean
example (m : Nat → Nat) (k v w : Nat) : (m[k ↦ v][k ↦ w]) = m[k ↦ w] := by
  funext x
  storage
```
