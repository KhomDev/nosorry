# Solutions · 06 Overflow and rounding

Exercises: [06 · Overflow and rounding](../06-overflow-and-rounding.md#exercises) · Compiled solutions: [`Solutions/M06.lean`](../../Solutions/M06.lean)

Try each exercise for at least 20 minutes first. A solution you read teaches far less than one you fight for. There is usually more than one correct proof: if yours is different and Lean accepts it, it is right.

---

## 6.1 Checked subtraction

Checked arithmetic as `Except`: the success lemma is an equation, the failure lemma names the panic code (`0x11` is Solidity's arithmetic overflow/underflow panic).

```lean
theorem checkedSub_ok {a b c : Nat} (h : checkedSub a b = .ok c) : c + b = a := by
  unfold checkedSub at h
  split at h
  next hle => simp at h; omega
  next => simp at h

theorem checkedSub_err (a b : Nat) (h : b > a) : checkedSub a b = .error "Panic(0x11)" := by
  unfold checkedSub
  have : ¬ b ≤ a := by omega
  simp [this]
```

## 6.2 Checked multiplication

The two `#eval` lines are the reason `mulDiv` exists: `2^200 * 2^100` overflows 256 bits, so `checkedMul` reverts, yet the final result `2^150` fits. Computing `a * b / c` as two checked operations reverts on valid inputs.

```lean
def checkedMul (a b : Nat) : Except String Nat :=
  if a * b ≤ UINT_MAX then .ok (a * b) else .error "Panic(0x11)"

theorem checkedMul_ok {a b c : Nat} (h : checkedMul a b = .ok c) : c ≤ UINT_MAX := by
  unfold checkedMul at h
  split at h
  next hle => simp at h; omega
  next => simp at h

#eval checkedMul (2^200) (2^100)                          -- Except.error "Panic(0x11)"
#eval decide (2^200 * 2^100 / 2^150 ≤ 2^256 - 1)          -- true: the final result fits
```

## 6.3 Bit-level facts

`bv_decide` bit-blasts to SAT (it reports a native axiom when it calls the solver; see [06.2](../06-overflow-and-rounding.md#62-bitvec-and-bit-blasting)); `bv_omega` translates to `Nat` with bounds and stays in the kernel. The last example shows why the overflow test must be `a - b > a` and not `≥`: `b = 0` is a counterexample to the `≥` version.

```lean
example (a b : BitVec 256) : (a - b) + b = a := by bv_decide
example (a b : BitVec 256) (h : b ≤ a) : (a - b).toNat = a.toNat - b.toNat := by bv_omega
example (a b : BitVec 256) : a - b > a ↔ b > a := by bv_omega      -- correct test

-- the ≥ variant is wrong: b = 0 gives a - 0 = a ≥ a, yet 0 > a is false
example : ¬ ∀ (a b : BitVec 256), (a - b ≥ a ↔ b > a) := by
  intro h
  exact absurd (h 5#256 0#256) (by decide)
```

## 6.4 Monotonicity

When `totalShares = 0`, shares equal assets; otherwise both sides share the divisor and `Nat.div_le_div_right` applies. Monotonicity is the property that stops a larger deposit from receiving fewer shares.

```lean
theorem convertToShares_mono (v : Vault) {a b : Nat} (h : a ≤ b) :
    convertToShares v a ≤ convertToShares v b := by
  unfold convertToShares
  by_cases hz : v.totalShares = 0
  · simp [hz, h]
  · simp only [hz, ↓reduceIte]
    exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.le_refl _))
```

## 6.5 The attack and the guard

The `∃` reuses the `attacked` vault from the module. The guard turns the silent zero-share mint into a revert, and `depositGuarded_pos` is the theorem that says so. A guard only stops the victim from losing the deposit; it does not stop the donation from distorting the price for later depositors, which is why 6.7 matters.

```lean
def depositGuarded (v : Vault) (assets : Nat) : Except String (Vault × Nat) :=
  let sh := convertToShares v assets
  if sh = 0 then .error "zero shares"
  else .ok ({ totalAssets := v.totalAssets + assets,
              totalShares := v.totalShares + sh }, sh)

-- (a) the attack exists against the unguarded math
example : ∃ (v : Vault) (a : Nat), a > 0 ∧ v.totalShares > 0 ∧ convertToShares v a = 0 :=
  ⟨attacked, 10_000, by decide, by decide, by decide⟩

-- (b) the guard means every successful deposit mints something
theorem depositGuarded_pos {v v' : Vault} {a sh : Nat}
    (h : depositGuarded v a = .ok (v', sh)) : sh > 0 := by
  simp only [depositGuarded] at h
  split at h
  next => simp at h
  next hne =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    omega
```

## 6.6 Rounding up is at most one more

Write both quotients with `Nat.div_add_mod`, bound the remainders with `Nat.mod_lt`, then show `d * up < d * (down + 2)` and cancel `d`. `omega` cannot divide by a variable, so the proof does the division reasoning by hand and leaves only linear facts.

```lean
theorem up_le_down_succ (x y d : Nat) (hd : 0 < d) :
    mulDivUp x y d ≤ mulDivDown x y d + 1 := by
  unfold mulDivUp mulDivDown
  have h1 := Nat.div_add_mod (x * y + d - 1) d
  have h2 := Nat.mod_lt (x * y + d - 1) hd
  have h3 := Nat.div_add_mod (x * y) d
  have h4 := Nat.mod_lt (x * y) hd
  have h5 : d * ((x * y + d - 1) / d) < d * ((x * y) / d + 2) := by
    rw [Nat.mul_add]
    omega
  have h6 := Nat.lt_of_mul_lt_mul_left h5
  omega
```

## 6.7 Virtual shares

`Nat.div_pos` is exactly the hypothesis. The `#eval` lines measure the defence: with `k = 0` an attacker needs to donate about 10^6 units to zero out a 10^6-unit deposit; with `k = 1000` they need about 2 × 10^9 units, a donation roughly 2000 times larger. And the attacker does not get it all back: the 1000 virtual shares capture part of every donation.

```lean
def convertToSharesV (v : Vault) (k a : Nat) : Nat :=
  a * (v.totalShares + k) / (v.totalAssets + 1)

theorem virtual_pos (v : Vault) (k a : Nat)
    (h : a * (v.totalShares + k) ≥ v.totalAssets + 1) :
    convertToSharesV v k a > 0 := by
  unfold convertToSharesV
  exact Nat.div_pos h (by omega)

-- victim deposits 1 token = 1_000_000 units; attacker deposited 1 unit first, then donated
-- k = 0: attacker holds 1 share, needs a donation of 999_999
#eval convertToSharesV { totalAssets := 1 + 999_999, totalShares := 1 } 0 1_000_000          -- 0
-- k = 1000: attacker's first unit minted 1000 shares, needs a donation of 1_999_999_999
#eval convertToSharesV { totalAssets := 1 + 1_999_999_999, totalShares := 1000 } 1000 1_000_000  -- 0
#eval convertToSharesV { totalAssets := 1 + 1_999_999_998, totalShares := 1000 } 1000 1_000_000  -- 1
```

## 6.8 SafeCast

The success branch gives `x < 2^128` and the module's `toUint128_of_lt` does the rest.

```lean
theorem safeToUint128_ok {x r : Nat} (h : safeToUint128 x = .ok r) :
    r = x ∧ toUint128 x = x := by
  unfold safeToUint128 at h
  split at h
  next hlt => simp at h; exact ⟨h.symm, toUint128_of_lt hlt⟩
  next => simp at h
```

## 6.9 Full precision refines naive

Refinement: whenever the naive version succeeds, the full-precision version succeeds with the same result. The key step is that the quotient is no larger than the product (`Nat.div_le_self`), so if the product fit, the quotient fits.

```lean
theorem mulDiv_refines {a b c r : Nat} (h : mulDivNaive a b c = .ok r) :
    mulDivFull a b c = .ok r := by
  unfold mulDivNaive at h
  unfold mulDivFull
  split at h
  next => simp at h
  next hc =>
    split at h
    next hle =>
      have hdiv : a * b / c ≤ UINT_MAX := Nat.le_trans (Nat.div_le_self _ _) hle
      simp [hc, hdiv, h]
    next => simp at h
```

## 6.10 The only bad input

`bv_decide` proves it for all 2^256 inputs at once, and the hypothesis `x ≠ intMin` is the whole story: negating the most negative `int256` overflows back to itself. This proof uses the SAT solver, so the axiom audit lists it.

```lean
theorem absBad_nonneg (x : BitVec 256) (h : x ≠ BitVec.intMin 256) :
    (absBad x).slt 0 = false := by
  unfold absBad
  bv_decide
```

---

Previous: [05 solutions](./05-solutions.md) · Next: [07 solutions](./07-solutions.md)
