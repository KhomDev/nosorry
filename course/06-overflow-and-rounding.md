# 06 · Arithmetic safety: overflow and rounding

**Prerequisites:** [05](./05-erc20-invariants.md).

**This file covers:** two exact models of `uint256`, `BitVec` and bit-blasting (and what `bv_decide` adds to your trusted base), rounding direction, ERC-4626 share math, the inflation attack, downcasts, signed integers, and full-precision `mulDiv`.

**This file does not cover:** fixed-point libraries in depth (PRBMath, ABDKMath) or floating point. The patterns here are the ones you need to read them.

Code: [`NoSorry/M06.lean`](../NoSorry/M06.lean) · Exercises: [`Exercises/M06.lean`](../Exercises/M06.lean) · Solutions: [explained](./solutions/06-solutions.md), [compiled](../Solutions/M06.lean)

---

Most DeFi losses that are not access-control failures are arithmetic: an overflow in an `unchecked` block, a division that rounds the wrong way, a share price that can be pushed until deposits round to zero, a wrong constant in an overflow check. Module [08](./08-real-incidents.md) rebuilds four real incidents of this kind. This module gives you the tools.

## 6.1 Two models of uint256

| Model | Behaviour | Use it for | Main tactic |
| --- | --- | --- | --- |
| `Nat` with explicit checks | Unbounded; you add the revert on overflow yourself | Solidity 0.8 checked arithmetic, high-level accounting | `omega` |
| `BitVec 256` | Exactly 256 bits; `+`, `-`, `*` wrap modulo 2^256 | `unchecked` blocks, assembly, bit tricks, Yul | `bv_decide`, `bv_omega` |

Since 0.8.0, Solidity reverts with `Panic(0x11)` on overflow and underflow outside `unchecked` [Certain: Solidity docs, "Panic via assert and Error via require"]. Model that faithfully:

```lean
def UINT_MAX : Nat := 2^256 - 1

def checkedAdd (a b : Nat) : Except String Nat :=
  if a + b ≤ UINT_MAX then .ok (a + b) else .error "Panic(0x11)"

def checkedSub (a b : Nat) : Except String Nat :=
  if b ≤ a then .ok (a - b) else .error "Panic(0x11)"

theorem checkedAdd_ok {a b c : Nat} (h : checkedAdd a b = .ok c) :
    c = a + b ∧ c ≤ UINT_MAX := by
  unfold checkedAdd at h
  split at h
  next hle => simp at h; subst h; exact ⟨rfl, hle⟩
  next => simp at h
```

Notice the proof never needs to know what `UINT_MAX` is. `omega` and `simp` treat it as an opaque constant, which keeps proofs fast. Unfold it only when a statement truly depends on the number.

**When is the bound worth modeling?** Overflowing a token balance needs more than 10^77 base units, so most models drop the bound and say so. Model it when the code multiplies before dividing (`a * b / c` can overflow in `a * b` even when the result is small), uses `unchecked`, uses assembly, downcasts, or packs several values into one slot.

## 6.2 BitVec and bit-blasting

`BitVec w` is a `w`-bit word. Literals are written `5#8` (the value 5 as 8 bits). Arithmetic wraps exactly like the EVM:

```lean
#eval (255#8) + (1#8)                                  -- 0x00#8
#eval ((BitVec.ofNat 256 (2^256 - 1)) + 1).toNat        -- 0
```

`bv_decide` turns a BitVec goal into a SAT problem, runs a SAT solver, and checks the solver's certificate (an LRAT proof) with a verified checker. It needs `import Std.Tactic.BVDecide` at the top of the file. `bv_omega` rewrites BitVec facts into `Nat` facts about `toNat` and calls `omega`.

```lean
-- unchecked add then sub round-trips, even across overflow
theorem add_sub_wrap (a b : BitVec 256) : (a + b) - b = a := by
  bv_decide

-- the classic `a + b < a` overflow check is exactly right
theorem add_overflow_check (a b : BitVec 256) :
    a + b < a ↔ a.toNat + b.toNat ≥ 2^256 := by
  bv_omega

#print axioms add_sub_wrap
```

The second theorem is worth pausing on. Hand-written overflow checks in assembly (`if lt(add(a, b), a) { revert }`) are everywhere in gas-optimised code. A wrong variant (`le` instead of `lt`, a comparison against the wrong operand, the wrong constant) is a real bug class, and one line of `bv_omega` or `bv_decide` settles which variants are correct. Module 08 shows one that cost about $223M.

**What `bv_decide` adds to the trusted base.** The certificate checker is verified, but `bv_decide` *runs* it as compiled code rather than in the kernel, and records the result as an auxiliary axiom. In this repository, with Lean v4.37.1 [Certain: run here]:

- `add_sub_wrap` above prints only `[propext, Classical.choice, Quot.sound]`, because `bv_decide`'s preprocessing closes the goal before any SAT call.
- `absBad_nonneg` (solution 6.10) and `shl_safe` (Module 08) print an extra axiom named like `…absBad_nonneg._native.bv_decide.ax_1_5`. Those proofs trust the Lean compiler, just as `native_decide` does.

That is a reasonable trade for 256-bit goals, but it is a trade: say so in the report. [`scripts/AxiomAudit.lean`](../scripts/AxiomAudit.lean) lists every theorem in this repository that relies on it. When a goal can be stated about `toNat`, `bv_omega` stays inside the kernel.

`bv_decide` scales well on additions, comparisons, shifts and bit operations. Multiplication and division of two 256-bit variables can be slow for the SAT solver; split those proofs or move them to `Nat`.

## 6.3 Rounding direction

The rule every auditor knows: **round against the user, in favour of the protocol.** Shares minted round down, shares burned for a withdrawal round up, debt rounds up, collateral value rounds down. Two helpers make the direction explicit:

```lean
def mulDivDown (x y d : Nat) : Nat := x * y / d
def mulDivUp   (x y d : Nat) : Nat := (x * y + d - 1) / d

-- rounding down never overstates
theorem mulDivDown_le (x y d : Nat) : mulDivDown x y d * d ≤ x * y := by
  unfold mulDivDown
  exact Nat.div_mul_le_self (x * y) d

-- rounding up never understates
theorem mulDivUp_ge (x y d : Nat) (hd : 0 < d) : x * y ≤ mulDivUp x y d * d := by
  unfold mulDivUp
  have h1 := Nat.div_add_mod (x * y + d - 1) d
  have h2 := Nat.mod_lt (x * y + d - 1) hd
  rw [Nat.mul_comm ((x * y + d - 1) / d) d]
  omega
```

The second proof shows the standard trick for division by a variable. `omega` cannot reason about `… / d` when `d` is unknown, so you hand it the two facts that define division (`d * q + r = n` and `r < d`) and it treats `d * q` and `r` as unknown numbers. You will reuse this trick in every rounding proof, including three in Module 08.

## 6.4 Vault share math (ERC-4626)

```lean
structure Vault where
  totalAssets : Nat
  totalShares : Nat

def convertToShares (v : Vault) (assets : Nat) : Nat :=
  if v.totalShares = 0 then assets else assets * v.totalShares / v.totalAssets

def convertToAssets (v : Vault) (shares : Nat) : Nat :=
  if v.totalShares = 0 then shares else shares * v.totalAssets / v.totalShares
```

The property that stops the simplest vault exploits: converting assets to shares and straight back can never give you more than you started with.

```lean
theorem roundtrip_le (A S a : Nat) (hS : 0 < S) : (a * S / A) * A / S ≤ a := by
  have h1 : (a * S / A) * A ≤ a * S := Nat.div_mul_le_self (a * S) A
  have h2 : (a * S / A) * A / S ≤ a * S / S := Nat.div_le_div_right h1
  rw [Nat.mul_div_cancel a hS] at h2
  exact h2

theorem convert_roundtrip (v : Vault) (a : Nat) :
    convertToAssets v (convertToShares v a) ≤ a := by
  unfold convertToAssets convertToShares
  by_cases h : v.totalShares = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact roundtrip_le _ _ _ (Nat.pos_of_ne_zero h)
```

If either conversion rounded up instead, this theorem would fail, and the failing goal would show you the one-wei-per-call leak that attackers loop. ERC-4626 itself specifies the directions: `convertToShares`, `previewDeposit` and `previewRedeem` round down, `previewMint` and `previewWithdraw` round up [Certain: [EIP-4626](https://eips.ethereum.org/EIPS/eip-4626), "Security Considerations"].

## 6.5 The inflation attack, formally

The attack: be the first depositor, mint 1 share, then donate a large amount of the asset directly to the vault. Now `totalShares = 1` and `totalAssets` is huge, so the next depositor's `assets * 1 / totalAssets` rounds to 0 and their deposit is absorbed by the attacker's single share.

```lean
-- state after the attacker deposits 1 and donates 10_000
def attacked : Vault := { totalAssets := 10_001, totalShares := 1 }

#eval convertToShares attacked 10_000    -- 0: the victim's 10_000 buys nothing
```

In Lean the attack is an existence statement, and the fixes are universal statements:

- **Revert on zero shares** (`require(shares != 0)`): prove that a successful deposit always mints at least one share. This stops the total loss but not partial losses from rounding (exercise 6.5).
- **Virtual shares and assets** (OpenZeppelin's decimals offset): compute with `assets * (S + 10^k) / (A + 1)`. Exercise 6.7 asks you to prove how this bounds the attacker's profit.
- **Dead shares**: mint a fixed amount of shares to an unreachable address at deployment (Uniswap V2 burns `MINIMUM_LIQUIDITY = 1000` LP tokens on the first mint for the same reason [Certain]).

The same mechanism, with a lending market's exchange rate in place of a vault's share price, drained Compound v2 forks in 2023; Module [08.4](./08-real-incidents.md#84-hundred-finance-april-2023-a-donation-plus-a-rounding-direction) rebuilds one. The point is not the specific attack. It is that every "rounds to zero" finding is a small `∃`, and every fix you recommend should come with a `∀` that shows it works.

## 6.6 Downcasts

`uint128(x)` in Solidity does not revert when `x` does not fit; it keeps the low 128 bits [Certain: Solidity docs, explicit conversions]. A huge value silently becomes a small one. OpenZeppelin's `SafeCast` reverts instead.

```lean
def toUint128 (x : Nat) : Nat := x % 2^128          -- what uint128(x) does

def safeToUint128 (x : Nat) : Except String Nat :=   -- OpenZeppelin SafeCast
  if x < 2^128 then .ok x else .error "SafeCastOverflowedUintDowncast"

#eval toUint128 (2^128 + 5)          -- 5: a huge value silently becomes 5
#eval safeToUint128 (2^128 + 5)      -- Except.error "SafeCastOverflowedUintDowncast"

theorem toUint128_of_lt {x : Nat} (h : x < 2^128) : toUint128 x = x :=
  Nat.mod_eq_of_lt h
```

Packed structs (`uint128 reserve0; uint128 reserve1;`, `uint96` balances, `uint40` timestamps) are full of downcasts. For each one, the audit question is the hypothesis of `toUint128_of_lt`: what guarantees the value fits? If the answer is "nothing", you have a finding.

## 6.7 Signed integers

`int256` is the same 256 bits read in two's complement. `BitVec` models it directly; `slt` is the signed comparison. The range is asymmetric: `type(int256).min = -2^255` has no positive counterpart.

```lean
-- int256 is BitVec 256 read in two's complement; `slt` is the signed comparison
#eval (BitVec.intMin 256).toInt == -(2^255 : Int)     -- true

-- negating type(int256).min overflows back to itself
example : -(BitVec.intMin 256) = BitVec.intMin 256 := by decide

-- so an `abs` that negates negatives can return a negative number
def absBad (x : BitVec 256) : BitVec 256 := if x.slt 0 then -x else x

example : (absBad (BitVec.intMin 256)).slt 0 = true := by decide
```

In checked Solidity, `-x` for `x = type(int256).min` reverts; inside `unchecked`, in assembly, or in a language without checked arithmetic, it returns `x` itself. Signed math appears in perpetuals (funding, PnL), concentrated-liquidity ticks and interest-rate models. Exercise 6.10 proves that `intMin` is the *only* bad input.

## 6.8 Full-precision mulDiv

`a * b / c` overflows in the product even when the result fits. Libraries such as OpenZeppelin's `Math.mulDiv`, Uniswap V3's `FullMath.mulDiv` and Solady's `FixedPointMathLib.fullMulDiv` compute the 512-bit product and revert only if the *result* overflows [Certain: the libraries' source comments].

```lean
-- naive: reverts if the intermediate product overflows
def mulDivNaive (a b c : Nat) : Except String Nat :=
  if c = 0 then .error "division by zero"
  else if a * b ≤ UINT_MAX then .ok (a * b / c) else .error "Panic(0x11)"

-- full precision (OpenZeppelin Math.mulDiv): reverts only if the result overflows
def mulDivFull (a b c : Nat) : Except String Nat :=
  if c = 0 then .error "division by zero"
  else if a * b / c ≤ UINT_MAX then .ok (a * b / c) else .error "MathOverflowedMulDiv"

#eval mulDivNaive (2^200) (2^100) (2^150)    -- Except.error "Panic(0x11)"
#eval (mulDivFull (2^200) (2^100) (2^150)).toOption == some (2^150)    -- true
```

This `Nat` model is the *specification* of `mulDiv`. Verifying the 512-bit assembly implementation against it is a `BitVec` proof and a serious project; exercise 6.9 proves the property an integrator actually relies on: replacing the naive version with the full one never introduces a new revert or changes a result.

## Exercises

The stubs are in [`Exercises/M06.lean`](../Exercises/M06.lean).

**6.1 ★ Checked subtraction.** Prove `checkedSub a b = .ok c → c + b = a`, and `b > a → checkedSub a b = .error "Panic(0x11)"`.

**6.2 ★ Checked multiplication.** Define `checkedMul` in the same style and prove that a successful result is at most `UINT_MAX`. Then `#eval` a pair of inputs where `checkedMul a b` reverts but `a * b / c` would have fit in 256 bits for some `c`.

**6.3 ★★ Bit-level facts.** Prove with `bv_decide` or `bv_omega`:

```lean
example (a b : BitVec 256) : (a - b) + b = a := sorry
example (a b : BitVec 256) (h : b ≤ a) : (a - b).toNat = a.toNat - b.toNat := sorry
-- which of these is a correct overflow test for a - b? prove one, disprove the other
example (a b : BitVec 256) : a - b > a ↔ b > a := sorry
example (a b : BitVec 256) : a - b ≥ a ↔ b > a := sorry
```

For the false one, `bv_decide` prints a counterexample. Read it and explain the bug in one sentence. Run `#print axioms` on each proof you finish: which ones trust native code?

**6.4 ★★ Monotonicity.** Depositing more never gives fewer shares:

```lean
theorem convertToShares_mono (v : Vault) {a b : Nat} (h : a ≤ b) :
    convertToShares v a ≤ convertToShares v b := sorry
```

Hint: `Nat.mul_le_mul` and `Nat.div_le_div_right`.

**6.5 ★★ The attack and the guard.** Write `depositGuarded (v : Vault) (assets : Nat) : Except String (Vault × Nat)` that reverts with `"zero shares"` when `convertToShares v assets = 0`. Prove (a) the attack exists against the unguarded version: `∃ v a, a > 0 ∧ v.totalShares > 0 ∧ convertToShares v a = 0`; and (b) the guarded version never mints zero: `depositGuarded v a = .ok (v', sh) → sh > 0`.

**6.6 ★★★ Rounding up is at most one more.** Prove for `d > 0`:

```lean
theorem up_le_down_succ (x y d : Nat) (hd : 0 < d) :
    mulDivUp x y d ≤ mulDivDown x y d + 1 := sorry
```

Hint: get the `div_add_mod` facts for both divisions, then show `d * q₁ < d * (q₂ + 2)` and cancel `d` with `Nat.lt_of_mul_lt_mul_left`.

**6.7 ★★★ Virtual shares.** With

```lean
def convertToSharesV (v : Vault) (k a : Nat) : Nat :=
  a * (v.totalShares + k) / (v.totalAssets + 1)
```

prove that if `a * (S + k) ≥ A + 1` then the victim gets at least one share. Then compute, for `k = 1000`, how much an attacker must donate to make a 1-token deposit (10^6 units) round to zero, and compare with `k = 0`. Write the comparison as `#eval` lines.

**6.8 ★ SafeCast.** Prove that a successful `safeToUint128 x` returns `x` and that `toUint128 x = x` in that case.

**6.9 ★★ Full precision refines naive.**

```lean
theorem mulDiv_refines {a b c r : Nat} (h : mulDivNaive a b c = .ok r) :
    mulDivFull a b c = .ok r := sorry
```

**6.10 ★★ The only bad input.**

```lean
theorem absBad_nonneg (x : BitVec 256) (h : x ≠ BitVec.intMin 256) :
    (absBad x).slt 0 = false := sorry
```

## Audit lens

- **Annotate every division with its direction.** On your first pass through a codebase, mark each `/`, `mulDiv` and `mulDivUp` with who it favours. Then write the one-line theorem that says it favours the protocol. Disagreements between the comment and the theorem are findings.
- **Pick the integer model per function, not per project.** Accounting in `Nat` with `omega`; assembly and `unchecked` blocks in `BitVec` with `bv_decide`. Connect them with a lemma such as `(a - b).toNat = a.toNat - b.toNat` under `b ≤ a`.
- **Round-trip theorems catch most share-math bugs.** `convert_roundtrip` and its variants (`previewDeposit` vs `deposit`, `previewRedeem` vs `redeem`) are cheap to state and fail loudly when a rounding direction is wrong.
- **Every downcast and every hand-written overflow check gets a theorem.** They are short, they are where real money was lost, and `bv_decide` settles them in seconds.
- **Report the trust base of bit-blasted proofs.** If a theorem depends on a `bv_decide` native axiom, the report says so.

---

Previous: [05 · ERC-20 invariants](./05-erc20-invariants.md) · Next: [07 · Traces and reentrancy](./07-traces-and-reentrancy.md)
