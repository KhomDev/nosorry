# 08 · Real incidents, formally

**Prerequisites:** [04](./04-modeling-contracts.md)–[07](./07-traces-and-reentrancy.md).

**This file covers:** seven real exploits, each rebuilt as the smallest Lean model that keeps its mechanism, with a kernel-checked proof of concept (`∃`) and a theorem that the fix works (`∀`): The DAO, Parity, BeautyChain, Hundred Finance, Curve/Vyper, Balancer V2 and Cetus.

**This file does not cover:** full post-mortems. Each section links its sources; read them. The models here are deliberately tiny and leave out everything the mechanism does not need.

Code: [`NoSorry/M08.lean`](../NoSorry/M08.lean) · Exercises: [`Exercises/M08.lean`](../Exercises/M08.lean) · Solutions: [explained](./solutions/08-solutions.md), [compiled](../Solutions/M08.lean)

---

## 8.1 How to read an incident formally

Every section follows the same five steps, and you should follow them for any post-mortem you read:

1. **What happened**, with sources and confidence tags. Loss figures differ between sources; where they do, the range is given.
2. **The mechanism**, in one sentence. If you cannot say it in one sentence, you do not understand it yet.
3. **The model**: the smallest Lean definition that has the mechanism. Everything else is cut.
4. **The PoC**: an `∃` statement, proved by giving the witness. It is the exploit, checked by the kernel.
5. **The fix**: a `∀` theorem about the patched model. It is the evidence the recommendation works, *within the model*.

The gap between step 3 and the real code is exactly the abstraction list from [04.7](./04-modeling-contracts.md#47-what-every-model-abstracts-and-why-it-matters). A model this small cannot prove the real contract safe. What it can do is make the mechanism impossible to misunderstand, and give you a property to check in the next codebase you audit.

All models share:

```lean
abbrev Address := Nat

structure Ctx where
  sender : Address
```

**The DAO, June 2016** is already in [07.5](./07-traces-and-reentrancy.md#75-reentrancy-the-call-that-is-not-atomic): `withdrawVuln_paid` is the PoC (n re-entries pay n + 1 times) and `withdrawCEI_paid` is the fix. About 3.6 million ETH was moved, and the response was the hard fork that created Ethereum and Ethereum Classic [Certain].

## 8.2 Parity multisig, July 2017: an initializer anyone could call again

**What happened.** On 18–19 July 2017 an attacker took ownership of three Parity multisig wallets and drained 153,037 ETH, then about $30M [Certain: [OpenZeppelin analysis](https://www.openzeppelin.com/news/on-the-parity-wallet-multisig-hack-405a8c12e8f7)]. Each wallet forwarded unknown calls by `delegatecall` to a shared library, and the library's `initWallet` (which sets the owners) had no check that the wallet was already initialized [Certain: [Hacking, Distributed](https://hackingdistributed.com/2017/07/22/deep-dive-parity-bug)].

**Mechanism.** The function that sets the owners could be called again after deployment, by anyone.

```lean
structure Wallet where
  owner       : Address
  initialized : Bool
  deriving Repr

-- the library's initWallet: no check that the wallet was already set up
def initWalletVuln (_w : Wallet) (_ctx : Ctx) (newOwner : Address) : Wallet :=
  { owner := newOwner, initialized := true }

-- the fix: an initializer runs once
def initWalletFixed (w : Wallet) (_ctx : Ctx) (newOwner : Address) : Except String Wallet :=
  if w.initialized then .error "already initialized"
  else .ok { owner := newOwner, initialized := true }

-- PoC: an outsider takes over a wallet that was set up long ago
example : ∃ (w : Wallet) (attacker : Address),
    w.initialized = true ∧ w.owner ≠ attacker ∧
    (initWalletVuln w { sender := attacker } attacker).owner = attacker :=
  ⟨{ owner := 1, initialized := true }, 666, rfl, by decide, rfl⟩

theorem initWalletFixed_once {w : Wallet} {ctx : Ctx} {n : Address}
    (hi : w.initialized = true) : initWalletFixed w ctx n = .error "already initialized" := by
  simp [initWalletFixed, hi]
```

**The property that would have caught it** is the trace theorem from [07.4](./07-traces-and-reentrancy.md#74-access-control-over-sequences): "no sequence of calls by non-owners changes the owner". Model the wallet's interface as an `inductive`, *including the functions reachable through the fallback*, and `initWallet` is the constructor whose case you cannot prove. Four months later, on 6 November 2017, a second Parity incident froze about 513,700 ETH when a user initialized the *library contract itself*, became its owner and self-destructed it [Likely: [Parity post-mortem](https://medium.com/paritytech/a-postmortem-on-the-parity-multi-sig-library-self-destruct-63daca3a4cf7)]. Same root cause, different contract: "who can call the initializer, on which contract, how many times" is a question for every proxy and every implementation behind it. OpenZeppelin's `Initializable` and `_disableInitializers()` exist for this.

## 8.3 BeautyChain (BEC), April 2018: one unchecked multiplication

**What happened.** CVE-2018-10299, named *batchOverflow*: BEC's `batchTransfer` computed `uint256 amount = uint256(cnt) * _value;` without SafeMath. An attacker passed two receivers and `_value = 2^255`; the product wrapped to 0, the balance check `balances[msg.sender] >= amount` passed, and each receiver was credited 2^255 tokens. Exchanges suspended BEC deposits and trading [Certain: [NVD](https://nvd.nist.gov/vuln/detail/CVE-2018-10299), [PeckShield](https://peckshield.medium.com/alert-new-batchoverflow-bug-in-multiple-erc20-smart-contracts-cve-2018-10299-511067db6536)].

**Mechanism.** The check was on the wrapped product; the payout was the unwrapped one.

```lean
-- uint256 amount = uint256(cnt) * _value;   (no SafeMath on this line)
def batchAmount (cnt value : BitVec 256) : BitVec 256 := cnt * value

-- require(cnt > 0 && cnt <= 20); require(_value > 0 && balances[msg.sender] >= amount);
def batchChecksPass (senderBal cnt value : BitVec 256) : Bool :=
  decide (0#256 < cnt) && decide (cnt ≤ 20#256) && decide (0#256 < value) &&
    decide (batchAmount cnt value ≤ senderBal)

def half : BitVec 256 := BitVec.ofNat 256 (2^255)

-- PoC: an empty account sends 2^255 tokens to each of two receivers
example : batchAmount 2#256 half = 0#256 ∧ batchChecksPass 0#256 2#256 half = true := by
  decide

-- without wrap-around, the amount the code checks is the amount it pays
theorem batchAmount_exact (cnt value : BitVec 256) (h : cnt.toNat * value.toNat < 2^256) :
    (batchAmount cnt value).toNat = cnt.toNat * value.toNat := by
  simp only [batchAmount, BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h
```

`batchAmount_exact` is the fix theorem in disguise: under the no-overflow hypothesis (which checked arithmetic enforces by reverting), the checked number and the paid number are the same. Solidity 0.8 made the hypothesis the default; the bug class survives in `unchecked` blocks, assembly, and languages without checked arithmetic.

## 8.4 Hundred Finance, April 2023: a donation plus a rounding direction

**What happened.** On 15 April 2023 Hundred Finance, a Compound v2 fork, lost about $7M on Optimism (reported figures range from $6.8M to $7.4M) [Likely: [Halborn](https://www.halborn.com/blog/post/explained-the-hundred-finance-hack-april-2023), [Decrypt](https://decrypt.co/136918/hacker-exploits-hundred-finance-protocol-in-7-4-million-heist)]. The widely cited mechanism: in an *empty* market, the attacker held a tiny amount of cTokens (hTokens), donated underlying (200 WBTC per PeckShield) to inflate the exchange rate, borrowed against the inflated collateral, then redeemed most of the cash while `redeemUnderlying` burned too few cTokens because its division rounded down [Likely]. Numen's analysis puts the emphasis on the empty market (no borrowers in hWBTC) rather than on rounding [Likely: [Numen](https://medium.com/numen-cyber-labs/hundred-finance-exploited-for-7-million-in-latest-attack-95c1b5905c22)]; both conditions appear in the model below. BlockSec describes it as the first of a wave of precision-loss attacks on Compound forks [Likely: [BlockSec](https://blocksec.com/blog/6-hundred-finance-incident-catalyzing-the-wave-of-precision-related-exploits-in-vulnerable-forked-protocols)].

**Mechanism.** Converting "underlying to withdraw" into "cTokens to burn" rounded in the user's favour, and an inflated exchange rate made one rounding step worth an entire cToken.

```lean
structure Market where
  cash   : Nat   -- underlying held by the market
  supply : Nat   -- cTokens outstanding

-- underlying per cToken, 1e18-scaled
def exchangeRate (m : Market) : Nat := m.cash * 10^18 / m.supply

-- Compound v2 redeemUnderlying: cTokens to burn = amount / rate, rounded DOWN
def burnDown (m : Market) (amount : Nat) : Nat := amount * 10^18 / exchangeRate m

-- the fix: round the burn UP
def burnUp (m : Market) (amount : Nat) : Nat :=
  (amount * 10^18 + exchangeRate m - 1) / exchangeRate m

-- an empty market after the attacker minted 2 cTokens and donated 200 WBTC (8 decimals)
def inflated : Market := { cash := 200 * 10^8 + 2, supply := 2 }

#eval burnDown inflated (inflated.cash - 1)   -- 1: half the cTokens buy almost all the cash
#eval burnUp   inflated (inflated.cash - 1)   -- 2

-- rounding up: the cTokens burned are always worth at least the cash paid out
theorem burnUp_covers (m : Market) (amount : Nat) (hr : 0 < exchangeRate m) :
    amount * 10^18 ≤ burnUp m amount * exchangeRate m := by
  unfold burnUp
  have h1 := Nat.div_add_mod (amount * 10^18 + exchangeRate m - 1) (exchangeRate m)
  have h2 := Nat.mod_lt (amount * 10^18 + exchangeRate m - 1) hr
  rw [Nat.mul_comm ((amount * 10^18 + exchangeRate m - 1) / exchangeRate m) (exchangeRate m)]
  omega
```

With 2 cTokens backed by about 200 WBTC, each cToken is worth about 100 WBTC, and the rounding error of one burn is up to one whole cToken: about 100 WBTC. The same `div_add_mod` trick from [06.3](./06-overflow-and-rounding.md#63-rounding-direction) proves the fix. The defences that would each have stopped this: round burns up, never let a market be empty (mint dead shares at listing), and do not let a fresh market be used as collateral before it has real supply.

## 8.5 Curve pools and Vyper, July 2023: the lock was in the source, not in the bytecode

**What happened.** On 30 July 2023 several Curve pools written in Vyper were drained through cross-function reentrancy. The source code was correct: `add_liquidity` and `remove_liquidity` both carried `@nonreentrant("lock")`. But Vyper 0.2.15, 0.2.16 and 0.3.0 allocated a *separate* storage slot per function for named locks, so the shared key protected nothing across functions [Certain: [CVE-2023-39363](https://nvd.nist.gov/vuln/detail/CVE-2023-39363), [Vyper post-mortem](https://hackmd.io/@vyperlang/HJUgNMhs2)]. Fixed in 0.3.1, which had shipped long before the attack; the affected pools were older deployments [Certain]. Reported gross losses range from about $47M (first estimates) to about $69M (CertiK), and a large part was later returned by white hats and the attackers, so net figures are much lower and differ by source and date [Likely: [CertiK](https://www.certik.com/blog/vyper-incident-anaylsis), [LlamaRisk](https://hackmd.io/@LlamaRisk/BJzSKHNjn)].

**Mechanism.** The compiler did not preserve the meaning of the source: two functions that share a lock key in the source did not share a lock slot in the bytecode.

```lean
inductive Fn where
  | addLiquidity
  | removeLiquidity
  deriving DecidableEq, Repr

-- the source: both functions carry @nonreentrant("lock")
def sourceKey : Fn → String := fun _ => "lock"

-- a storage layout says which slot guards each function
def RespectsKeys (layout : Fn → Nat) : Prop :=
  ∀ f g, sourceKey f = sourceKey g → layout f = layout g

-- re-entering g while f holds its lock reverts iff they share a slot
def reentryBlocked (layout : Fn → Nat) (f g : Fn) : Bool := layout f == layout g

def intended : Fn → Nat := fun _ => 0                -- one key, one slot
def buggyLayout : Fn → Nat                           -- one slot per function
  | .addLiquidity    => 0
  | .removeLiquidity => 1

-- a compiler that respects the keys blocks every cross-function re-entry
theorem blocked_of_respects (layout : Fn → Nat) (h : RespectsKeys layout) (f g : Fn) :
    reentryBlocked layout f g = true := by
  simp [reentryBlocked, h f g rfl]

-- the affected compiler output let remove_liquidity's callback enter add_liquidity
example : reentryBlocked buggyLayout .removeLiquidity .addLiquidity = false := rfl
```

**This is the most important incident in the module for anyone writing proofs.** A source-level proof that "the lock blocks cross-function reentrancy" would have been *correct* and the pools would still have been drained. `blocked_of_respects` makes the hidden premise explicit: the theorem holds only for a compiler whose output `RespectsKeys`. That premise is part of the trusted base in [00](./00-start-here.md#what-a-proof-buys-an-auditor-and-what-it-does-not), and it is why the bytecode-level tools in [09](./09-real-ecosystem.md) exist: a proof about the bytecode does not depend on the compiler being right. The Blanc/Jaune paper does exactly this for Curve: on pool bytecode compiled with the affected Vyper, its EVM semantics executes the reentrancy, and for bytecode from a fixed compiler it proves the lock excludes it [Certain: [arXiv 2610.19764](https://arxiv.org/abs/2610.19764), abstract].

## 8.6 Balancer V2, November 2025: rounding in favour of the user (a toy analogue)

**What happened.** On 3 November 2025 Balancer V2 Composable Stable Pools were exploited across several chains. Balancer's post-mortem attributes it to incorrect rounding in the exact-out swap path of Stable Pools; the attacker first pushed pools into a low-liquidity state where rounding errors are proportionally large, then repeated small swaps [Certain: [Balancer post-mortem](https://medium.com/balancer-protocol/nov-3-exploit-post-mortem-51dcbeb6b020)]. Loss estimates range from about $95M (Balancer's post-mortem) to $128M (Check Point) [Likely: [Check Point](https://research.checkpoint.com/2025/how-an-attacker-drained-128m-from-balancer-through-rounding-error-exploitation/), [Trail of Bits](https://blog.trailofbits.com/2025/11/07/balancer-hack-analysis-and-guidance-for-the-defi-ecosystem/), [OpenZeppelin](https://www.openzeppelin.com/news/understanding-the-balancer-v2-exploit)].

**Mechanism.** On an exact-out swap, the amount the user pays was rounded down; on a tiny pool, that rounding is worth more than the swap.

Balancer's stable math (the StableSwap invariant) is far too large for this module. The model below is an **analogue**, not a reconstruction: the same mistake (rounding the user's payment down on an exact-out swap) on the simpler constant-product invariant `x * y = k`.

```lean
-- exact-out swap on x * y = k: the user takes dy, pays amountIn of x
def amountInDown (x y dy : Nat) : Nat := x * dy / (y - dy)
def amountInUp   (x y dy : Nat) : Nat := (x * dy + (y - dy) - 1) / (y - dy)

-- on a tiny pool, rounding down lets the user take 1 for free and k falls
example : amountInDown 1 10 1 = 0 ∧ (1 + amountInDown 1 10 1) * (10 - 1) < 1 * 10 := by
  decide

-- rounding up: k never decreases, at any pool size
theorem k_up (x y dy : Nat) (hdy : dy < y) :
    x * y ≤ (x + amountInUp x y dy) * (y - dy) := by
  have hd : 0 < y - dy := by omega
  have hq : x * dy ≤ amountInUp x y dy * (y - dy) := by
    unfold amountInUp
    have h1 := Nat.div_add_mod (x * dy + (y - dy) - 1) (y - dy)
    have h2 := Nat.mod_lt (x * dy + (y - dy) - 1) hd
    rw [Nat.mul_comm ((x * dy + (y - dy) - 1) / (y - dy)) (y - dy)]
    omega
  have hy : x * y = x * (y - dy) + x * dy := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [hy, Nat.add_mul]
  omega
```

Two lessons carry over to the real invariant. First, "the invariant never decreases" is the property to state for every pool operation, and the rounding direction of every intermediate step is what decides it. Second, the PoC used a pool of size 10: rounding bugs that are harmless on a deep pool become exploits once the attacker can make the pool shallow. When you test a rounding claim, test it at the smallest pool the contract allows. Trail of Bits states that the exploited pools used the same rounding vulnerability it had reported, with undetermined severity, in an earlier Balancer review [Likely: Trail of Bits link above]. A finding marked "undetermined" is one that a PoC or a theorem would have settled.

## 8.7 Cetus, May 2025: an overflow check with the wrong constant

**What happened.** On 22 May 2025 Cetus, a concentrated-liquidity DEX on Sui, lost about $223M (some sources give up to $260M) [Likely: [Cetus via The Block](https://www.theblock.co/post/355795/sui-dex-cetus-open-source-library-flaw-smart-contract-223-million-usd-exploit), [Dedaub](https://dedaub.com/blog/the-cetus-amm-200m-hack-how-a-flawed-overflow-check-led-to-catastrophic-loss/)]. The root cause was in the shared `integer-mate` library: `checked_shlw`, which must reject any value whose left shift by 64 would overflow 256 bits, compared against `0xffffffffffffffff << 192` instead of `1 << 192`. Values in between passed the check, the shift silently dropped their high bits, and a liquidity calculation produced a tiny required deposit for a huge position [Certain: [Halborn](https://www.halborn.com/blog/post/explained-the-cetus-hack-may-2025), [BlockSec](https://blocksec.com/blog/cetus-incident-one-unchecked-shift-drains-223m-largest), [Cyfrin](https://www.cyfrin.io/blog/inside-the-223m-cetus-exploit-root-cause-and-impact-analysis)].

**Mechanism.** The overflow guard used the wrong threshold, so some overflowing inputs were accepted.

```lean
-- integer-mate's checked_shlw(n): may `n << 64` be computed in 256 bits?
def maskBad : BitVec 256 := 0xffffffffffffffff#256 <<< 192   -- what was compared against
def overflowsBad  (n : BitVec 256) : Bool := decide (n > maskBad)            -- shipped
def overflowsGood (n : BitVec 256) : Bool := decide (n ≥ 1#256 <<< 192)      -- fixed

-- PoC: 2^192 passes the shipped check, and the shift destroys it
example : overflowsBad (1#256 <<< 192) = false ∧ (1#256 <<< 192) <<< 64 = 0#256 := by
  decide

-- the fixed check is exact: whatever it lets through survives the shift
theorem shl_safe (n : BitVec 256) (h : overflowsGood n = false) : (n <<< 64) >>> 64 = n := by
  simp only [overflowsGood, decide_eq_false_iff_not] at h
  bv_decide
```

The fix theorem is one line of `bv_decide` (which trusts native code here; see [06.2](./06-overflow-and-rounding.md#62-bitvec-and-bit-blasting)). The bug survived because nobody stated the check's *specification*: "`n` passes if and only if `n << 64` loses no bits". Exercise 8.6 asks you to characterize exactly which inputs the shipped check let through. Every hand-written overflow check in a math library is a two-minute theorem; write it.

## 8.8 What the seven have in common

| Incident | Year | Bug class | The theorem that fails on the buggy code |
| --- | --- | --- | --- |
| The DAO | 2016 | Reentrancy | `withdraw` pays each balance at most once |
| Parity | 2017 | Access control | No non-owner call sequence changes the owner |
| BEC | 2018 | Overflow | The checked amount equals the paid amount |
| Hundred Finance | 2023 | Rounding + donation | Burned shares are worth at least the cash paid |
| Curve/Vyper | 2023 | Compiler | The bytecode's locks respect the source's lock keys |
| Cetus | 2025 | Wrong constant in a guard | The overflow check accepts exactly the safe inputs |
| Balancer V2 | 2025 | Rounding direction | Every swap leaves the pool invariant at least as large |

Each property fits on one line. None of them is exotic; you have proved every one of them, in a small model, in this course. The hard part in a real audit is not the proof technique. It is deciding to write the property down.

## Exercises

The stubs are in [`Exercises/M08.lean`](../Exercises/M08.lean).

**8.1 ★ Parity.** Prove what a successful fixed initializer did:

```lean
theorem initWalletFixed_spec {w w' : Wallet} {ctx : Ctx} {n : Address}
    (h : initWalletFixed w ctx n = .ok w') :
    w.initialized = false ∧ w'.owner = n ∧ w'.initialized = true := sorry
```

**8.2 ★★ BEC.** With no wrap-around, the balance check really covers the payout:

```lean
theorem batch_covered (cnt value bal : BitVec 256)
    (hno : cnt.toNat * value.toNat < 2^256) (hle : batchAmount cnt value ≤ bal) :
    cnt.toNat * value.toNat ≤ bal.toNat := sorry
```

**8.3 ★★ Hundred.** Rounding up never burns zero cTokens for a positive withdrawal:

```lean
theorem burnUp_pos (m : Market) (amount : Nat) (ha : 0 < amount) (hr : 0 < exchangeRate m) :
    0 < burnUp m amount := sorry
```

**8.4 ★ Vyper.** The affected layout breaks the source's promise:

```lean
theorem buggy_not_respects : ¬ RespectsKeys buggyLayout := sorry
```

**8.5 ★★ Balancer analogue.** Rounding up never gives output away for free:

```lean
theorem amountInUp_pos (x y dy : Nat) (hx : 0 < x) (hdy : 0 < dy) (hlt : dy < y) :
    0 < amountInUp x y dy := sorry
```

**8.6 ★★ Cetus.** Characterize exactly which inputs the shipped check missed:

```lean
theorem cetus_gap (n : BitVec 256) :
    (overflowsBad n = false ∧ overflowsGood n = true) ↔
      (1#256 <<< 192 ≤ n ∧ n ≤ maskBad) := sorry
```

**8.7 ★★★ Your own incident.** Pick a post-mortem published in the last twelve months. Write the five steps of 8.1 for it: sourced summary with tags, one-sentence mechanism, the smallest model, the `∃` PoC and the `∀` fix theorem. There is no reference solution; the grading question is whether someone who never read the post-mortem understands the bug from your Lean file alone.

## Audit lens

- **Every post-mortem is a property you forgot to state.** After reading one, write the one-line property and add it to your checklist. Section 8.8 is the start of that list.
- **Small models first.** If you cannot make the mechanism happen in twenty lines of Lean, you do not understand it well enough to find it in someone else's code.
- **The compiler, the library and the audit scope are in the trust base.** Curve/Vyper failed in the compiler and Cetus in a shared library that the protocol imported. Your report should say what was outside the reviewed code.

---

Previous: [07 · Traces and reentrancy](./07-traces-and-reentrancy.md) · Next: [09 · The real ecosystem](./09-real-ecosystem.md)
