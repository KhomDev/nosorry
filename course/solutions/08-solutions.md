# Solutions · 08 Real incidents, formally

Exercises: [08 · Real incidents, formally](../08-real-incidents.md#exercises) · Compiled solutions: [`Solutions/M08.lean`](../../Solutions/M08.lean)

Try each exercise for at least 20 minutes first. A solution you read teaches far less than one you fight for. There is usually more than one correct proof: if yours is different and Lean accepts it, it is right.

Exercise 8.7 has no reference solution. The grading question is in the exercise text.

---

## 8.1 Parity

Two branches; the success branch also tells you the wallet was uninitialized, which is the property the original `initWallet` lacked.

```lean
theorem initWalletFixed_spec {w w' : Wallet} {ctx : Ctx} {n : Address}
    (h : initWalletFixed w ctx n = .ok w') :
    w.initialized = false ∧ w'.owner = n ∧ w'.initialized = true := by
  unfold initWalletFixed at h
  split at h
  next => simp at h
  next hi => simp at h; subst h; exact ⟨by simpa using hi, rfl, rfl⟩
```

## 8.2 BEC

`batchAmount_exact` rewrites the wrapped product into the real one under the no-overflow hypothesis; the balance check then covers the real payout.

```lean
theorem batch_covered (cnt value bal : BitVec 256)
    (hno : cnt.toNat * value.toNat < 2^256) (hle : batchAmount cnt value ≤ bal) :
    cnt.toNat * value.toNat ≤ bal.toNat := by
  rw [← batchAmount_exact cnt value hno]
  exact hle
```

## 8.3 Hundred

`burnUp_covers` says the burned cTokens are worth at least the cash paid. If the burn were 0, the left side `amount * 10^18` would be at most 0, contradicting `amount > 0`.

```lean
theorem burnUp_pos (m : Market) (amount : Nat) (ha : 0 < amount) (hr : 0 < exchangeRate m) :
    0 < burnUp m amount := by
  have h := burnUp_covers m amount hr
  have hpos : 0 < amount * 10^18 := Nat.mul_pos ha (by decide)
  rcases Nat.eq_zero_or_pos (burnUp m amount) with h0 | h0
  · rw [h0, Nat.zero_mul] at h; omega
  · exact h0
```

## 8.4 Vyper

`RespectsKeys` would force the two functions into the same slot, because they share the source key `"lock"`; the buggy layout puts them in slots 0 and 1.

```lean
theorem buggy_not_respects : ¬ RespectsKeys buggyLayout := by
  intro h
  have := h .addLiquidity .removeLiquidity rfl
  simp [buggyLayout] at this
```

## 8.5 Balancer analogue

Ceiling division of a positive numerator is positive. Combined with `k_up`, a user can never take output for free.

```lean
theorem amountInUp_pos (x y dy : Nat) (hx : 0 < x) (hdy : 0 < dy) (hlt : dy < y) :
    0 < amountInUp x y dy := by
  unfold amountInUp
  have hxd : 0 < x * dy := Nat.mul_pos hx hdy
  exact Nat.div_pos (by omega) (by omega)
```

## 8.6 Cetus

The missed inputs are exactly the interval `[2^192, maskBad]`, which is far from empty: it contains nearly every value whose shift by 64 overflows (only the values above `maskBad` were caught). Stating the check's specification as an `↔` is what makes the gap visible.

```lean
theorem cetus_gap (n : BitVec 256) :
    (overflowsBad n = false ∧ overflowsGood n = true) ↔
      (1#256 <<< 192 ≤ n ∧ n ≤ maskBad) := by
  simp only [overflowsBad, overflowsGood, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h2, BitVec.not_lt.mp h1⟩
  · intro ⟨h1, h2⟩; exact ⟨BitVec.not_lt.mpr h2, h1⟩
```

---

Previous: [07 solutions](./07-solutions.md)
