# 05 · Specifications and invariants: an ERC-20

**Prerequisites:** [04](./04-modeling-contracts.md).

**This file covers:** postconditions, frame conditions and invariants; summing an unbounded mapping; the conservation proof for `transfer` in three lemmas; reading a theorem's hypotheses; the self-transfer bug found by a failed proof; the approve race as a trace; fee-on-transfer tokens breaking an integration invariant.

**This file does not cover:** invariants over arbitrary call sequences. Here each proof is about one call; [07](./07-traces-and-reentrancy.md) lifts them to every sequence.

Code: [`NoSorry/M05.lean`](../NoSorry/M05.lean) · Exercises: [`Exercises/M05.lean`](../Exercises/M05.lean) · Solutions: [explained](./solutions/05-solutions.md), [compiled](../Solutions/M05.lean)

---

This module proves that an ERC-20 `transfer` conserves the sum of all balances, and shows how the same proof fails on a common buggy implementation. It is the template for every accounting proof you will write: tokens, vault shares, debt, rewards.

## 5.1 Three kinds of specification

| Kind | Question it answers | Example for `transfer` |
| --- | --- | --- |
| **Postcondition** | What does one call do? | sender loses `amt`, recipient gains `amt` |
| **Frame condition** | What does one call *not* touch? | every other balance, all allowances, the supply |
| **Invariant** | What is true in every reachable state? | sum of balances = total supply |

Postconditions and frame conditions are about one call. Invariants are about the whole life of the contract: true after construction, and preserved by every function. An invariant proof is "base case + step case", the same induction you learned in Module 03, applied to transactions (Module 07 makes this explicit).

Auditors care most about invariants, because exploits usually break one: an accounting identity, a solvency condition, a monotonic counter. Tools that fuzz invariants (Foundry's invariant tests, Echidna, Medusa) test the same statements you will prove here; a proof covers the cases the fuzzer did not happen to generate.

## 5.2 The model

```lean
abbrev Address := Nat

structure Ctx where
  sender : Address

def setKey (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x = k then v else m x

structure Token where
  bal    : Address → Nat
  allow  : Address → Address → Nat
  supply : Nat

-- move `amt` from `src` to `dst`, reading `dst` AFTER the first write
def move (b : Address → Nat) (src dst : Address) (amt : Nat) : Address → Nat :=
  let b1 := setKey b src (b src - amt)
  setKey b1 dst (b1 dst + amt)

def transfer (s : Token) (ctx : Ctx) (dst : Address) (amt : Nat) : Except String Token :=
  if dst = 0 then .error "ERC20: transfer to the zero address"
  else if amt ≤ s.bal ctx.sender then .ok { s with bal := move s.bal ctx.sender dst amt }
  else .error "ERC20: transfer amount exceeds balance"
```

Two naming notes. `from` is a Lean keyword, so the code uses `src` and `dst`. And `move` is pulled out of `transfer` on purpose: `transferFrom`, `mint` and `burn` reuse it, so you prove its properties once.

The important detail is in `move`: the second write reads `b1 dst`, the balance *after* the first write. When `src = dst`, that sees the reduced balance and the net effect is zero. Section 5.6 shows what happens when code reads both balances up front instead.

## 5.3 Summing an infinite mapping

"Sum of all balances" is a sum over every address, and there are infinitely many `Nat` values. You cannot compute it. Real projects solve this three ways:

1. **Sum over a finite list of accounts** (this course). The invariant is stated for any list of addresses; you pick "every address that ever held tokens".
2. **Finite-support maps** from Mathlib (`Finsupp`, `Finset.sum`), where the sum is over the finitely many non-zero keys.
3. **A ghost variable**: an extra field that the model updates alongside the mapping, then an invariant relating the two. Certora's ghost-and-hook pattern and most Lean frameworks do this.

Option 1 needs only core Lean:

```lean
def sumOver : List Address → (Address → Nat) → Nat
  | [],      _ => 0
  | x :: xs, f => f x + sumOver xs f

-- how many times `a` appears in a list
def occ (a : Address) : List Address → Nat
  | []      => 0
  | x :: xs => (if x = a then 1 else 0) + occ a xs

-- "k at address a, 0 elsewhere"
def ind (a : Address) (k : Nat) : Address → Nat :=
  fun x => if x = a then k else 0
```

## 5.4 The proof, in three lemmas

The idea: show a balance equation that holds at every single address, then sum it over the list.

**Lemma 1 (pointwise).** At every address `x`, the new balance plus what left `x` equals the old balance plus what arrived at `x`:

```lean
theorem move_pointwise (b : Address → Nat) (src dst : Address) (amt : Nat)
    (hle : amt ≤ b src) (x : Address) :
    move b src dst amt x + ind src amt x = b x + ind dst amt x := by
  unfold move ind
  by_cases h1 : x = dst <;> by_cases h2 : x = src
  · subst h1; subst h2; simp [setKey]; omega        -- self-transfer: x = src = dst
  · subst h1; simp [setKey, h2]                     -- x is the recipient
  · subst h2; simp [setKey, h1]; omega              -- x is the sender
  · simp [setKey, h1, h2]                           -- x is a bystander
```

The four cases are the four roles an address can play. The `hle` hypothesis (the `require`) is used in exactly the two cases where the sender's balance is reduced, which is where `Nat` subtraction would otherwise lie.

**Lemma 2 (summing a pointwise equation).** If `g x + d₁ x = f x + d₂ x` at every address, the same holds for the sums:

```lean
theorem sumOver_shift (l : List Address) (f g d₁ d₂ : Address → Nat)
    (h : ∀ x, g x + d₁ x = f x + d₂ x) :
    sumOver l g + sumOver l d₁ = sumOver l f + sumOver l d₂ := by
  induction l with
  | nil => simp [sumOver]
  | cons x xs ih =>
    simp only [sumOver]
    have hx := h x
    omega
```

**Lemma 3 (summing an indicator).** Summing `ind a k` counts how often `a` appears:

```lean
theorem sumOver_ind (l : List Address) (a : Address) (k : Nat) :
    sumOver l (ind a k) = occ a l * k := by
  induction l with
  | nil => simp [sumOver, occ]
  | cons x xs ih =>
    simp only [sumOver, occ, ih]
    by_cases h : x = a <;> simp [ind, h, Nat.add_mul]
```

**The theorem.** For any list in which the sender and recipient appear equally often (in practice: each exactly once), a successful transfer leaves the sum unchanged.

```lean
theorem transfer_preserves_sum {s s' : Token} {ctx : Ctx} {dst : Address} {amt : Nat}
    (accts : List Address) (hocc : occ ctx.sender accts = occ dst accts)
    (h : transfer s ctx dst amt = .ok s') :
    sumOver accts s'.bal = sumOver accts s.bal := by
  unfold transfer at h
  split at h
  next => simp at h
  next =>
    split at h
    next hle =>
      simp at h
      subst h
      show sumOver accts (move s.bal ctx.sender dst amt) = sumOver accts s.bal
      have key := sumOver_shift accts s.bal (move s.bal ctx.sender dst amt)
        (ind ctx.sender amt) (ind dst amt) (move_pointwise s.bal ctx.sender dst amt hle)
      rw [sumOver_ind, sumOver_ind, hocc] at key
      omega
    next => simp at h

theorem transfer_supply {s s' : Token} {ctx : Ctx} {dst : Address} {amt : Nat}
    (h : transfer s ctx dst amt = .ok s') : s'.supply = s.supply := by
  unfold transfer at h
  split at h
  next => simp at h
  next =>
    split at h
    next => simp at h; subst h; rfl
    next => simp at h
```

Put together, the invariant is preserved:

```lean
def Inv (accts : List Address) (s : Token) : Prop :=
  sumOver accts s.bal = s.supply

theorem transfer_preserves_inv {s s' : Token} {ctx : Ctx} {dst : Address} {amt : Nat}
    (accts : List Address) (hocc : occ ctx.sender accts = occ dst accts)
    (hinv : Inv accts s) (h : transfer s ctx dst amt = .ok s') : Inv accts s' := by
  unfold Inv at *
  rw [transfer_preserves_sum accts hocc h, transfer_supply h, hinv]

#print axioms transfer_preserves_inv
```

The last line prints `'NoSorry.M05.transfer_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound]`: only the standard three. That line is what goes in the report.

## 5.5 Reading the hypotheses like an auditor

Every hypothesis is an assumption the guarantee depends on:

- `hocc` says the account list is well formed. If the list contained the sender twice and the recipient once, the "sum" would change, which is a fact about the list, not a bug in the token. Real proofs fix the list once (all holders, no duplicates) and prove `hocc` from that.
- `h` says the call succeeded. Reverts change nothing, so they trivially preserve everything.
- Nothing says `src ≠ dst`. The theorem covers self-transfers, which is exactly the case the next section breaks.

## 5.6 The self-transfer bug, found by a failed proof

Many hand-written tokens and vault ledgers cache both balances first:

```solidity
uint256 srcBal = balances[src];
uint256 dstBal = balances[dst];
require(srcBal >= amt);
balances[src] = srcBal - amt;
balances[dst] = dstBal + amt;   // if src == dst, this overwrites the first write
```

```lean
def moveCached (b : Address → Nat) (src dst : Address) (amt : Nat) : Address → Nat :=
  let srcBal := b src
  let dstBal := b dst
  setKey (setKey b src (srcBal - amt)) dst (dstBal + amt)

-- self-transfer of 30 from a balance of 100 leaves 130
example : moveCached (fun _ => 100) 1 1 30 1 = 130 := by decide
```

Try to prove `move_pointwise` for `moveCached`. Three of the four cases go through. In the self-transfer case Lean leaves you a goal of the shape

```text
b x + amt + amt = b x + amt
```

which is false whenever `amt > 0`. You can make that failure itself a theorem:

```lean
-- the stuck goal, made explicit: in the self-transfer case the pointwise equation is false
example : ¬ ∀ (b : Address → Nat) (a amt : Nat), amt ≤ b a →
    moveCached b a a amt a + ind a amt a = b a + ind a amt a := by
  intro h
  have := h (fun _ => 100) 1 30 (by decide)
  simp [moveCached, setKey, ind] at this
```

That unprovable goal *is* the finding: anyone can mint tokens by transferring to themselves. The `decide` line is the proof of concept. This is how formal verification finds bugs in practice: not by a tool announcing "bug", but by a proof obligation you cannot discharge, whose shape tells you the exploit.

## 5.7 The approve race

Not every token bug is in the arithmetic. `approve(spender, v)` *overwrites* the allowance. If Alice lowers Bob's allowance from 100 to 50, Bob can watch the mempool, spend the old 100 first, and then spend the new 50: 150 in total, though Alice never meant more than 100. The ERC-20 standard itself warns about this and tells interfaces to set the allowance to 0 before setting a new value [Certain: [EIP-20](https://eips.ethereum.org/EIPS/eip-20), `approve`].

The bug is about *ordering*, so the model is a sequence of calls:

```lean
structure Allowance where
  allowance : Nat
  spent     : Nat
  deriving Repr

inductive ACall where
  | approve (v : Nat)        -- owner sets the allowance
  | spend (amt : Nat)        -- spender pulls tokens
  deriving Repr, DecidableEq

def astep (s : Allowance) : ACall → Allowance
  | .approve v => { s with allowance := v }
  | .spend amt =>
    if amt ≤ s.allowance then { allowance := s.allowance - amt, spent := s.spent + amt }
    else s

def arun (s : Allowance) (cs : List ACall) : Allowance := cs.foldl astep s

-- the owner meant to lower the allowance from 100 to 50
def before : Allowance := { allowance := 100, spent := 0 }

#eval (arun before [.approve 50, .spend 50]).spent                 -- 50: what the owner expected
#eval (arun before [.spend 100, .approve 50, .spend 50]).spent     -- 150: the spender front-ran

example : ∃ cs : List ACall, ACall.approve 50 ∈ cs ∧ (arun before cs).spent > 100 :=
  ⟨[.spend 100, .approve 50, .spend 50], by decide, by decide⟩
```

No single call is wrong. Every per-call lemma you could write about `approve` holds. The property that fails ("the spender never gets more than the larger of the two allowances the owner set") is about a trace. Exercise 5.7 proves a compare-and-set fix. In practice the mitigations are `increaseAllowance`/`decreaseAllowance` (removed from OpenZeppelin Contracts in 5.0 [Likely]), approving 0 first, or signed permits with nonces.

## 5.8 Fee-on-transfer tokens

The second classic integration bug: a vault calls `token.transferFrom(user, vault, amt)` and credits the user `amt`. With a fee-on-transfer or deflationary token, fewer than `amt` tokens arrive. Every deposit makes the vault a little more insolvent.

```lean
-- a vault that credits what the user asked to send, not what arrived
structure FVault where
  held     : Nat   -- token.balanceOf(vault)
  credited : Nat   -- sum of user credits

def tokenFee (amt : Nat) : Nat := amt / 100   -- the token burns 1% on transfer

def depositNaive (v : FVault) (amt : Nat) : FVault :=
  { held := v.held + (amt - tokenFee amt), credited := v.credited + amt }

-- measure the balance before and after, credit the difference
def depositMeasured (v : FVault) (amt : Nat) : FVault :=
  let received := (v.held + (amt - tokenFee amt)) - v.held
  { held := v.held + (amt - tokenFee amt), credited := v.credited + received }

example : ∃ v amt, v.credited ≤ v.held ∧
    ¬ (depositNaive v amt).credited ≤ (depositNaive v amt).held :=
  ⟨{ held := 0, credited := 0 }, 100, by decide, by decide⟩

theorem depositMeasured_solvent (v : FVault) (amt : Nat) (h : v.credited ≤ v.held) :
    (depositMeasured v amt).credited ≤ (depositMeasured v amt).held := by
  simp only [depositMeasured]
  omega
```

Real-world context: in June 2020, Balancer pools holding the deflationary token STA were drained of roughly $500k by repeatedly swapping against pools whose accounting assumed full transfers [Likely]. Uniswap V2 ships separate router functions (`…SupportingFeeOnTransferTokens`) for the same reason [Certain]. The lesson for a proof: a model of `transferFrom` that moves exactly `amt` is an *assumption about the token*, and it belongs on the abstraction list from [04.7](./04-modeling-contracts.md#47-what-every-model-abstracts-and-why-it-matters).

## Exercises

The stubs are in [`Exercises/M05.lean`](../Exercises/M05.lean).

**5.1 ★ Postconditions.** Prove that for `src ≠ dst`, `move b src dst amt src = b src - amt` and `move b src dst amt dst = b dst + amt`. Do you need `amt ≤ b src`?

**5.2 ★★ Frame conditions.** Prove that a successful `transfer` leaves every allowance unchanged and every bystander's balance unchanged:

```lean
theorem transfer_frame {s s' : Token} {ctx : Ctx} {dst x : Address} {amt : Nat}
    (h : transfer s ctx dst amt = .ok s') (hx1 : x ≠ ctx.sender) (hx2 : x ≠ dst) :
    s'.bal x = s.bal x ∧ s'.allow = s.allow := sorry
```

**5.3 ★★ Minting.** For a token with an owner,

```lean
structure TokenO where
  owner  : Address
  bal    : Address → Nat
  supply : Nat
```

write `mint (s : TokenO) (ctx : Ctx) (dst : Address) (amt : Nat)` (owner only, reverts on `dst = 0`) that adds `amt` to `dst` and to `supply`. Prove it preserves `sumOver accts s.bal = s.supply` when `occ dst accts = 1`. Hint: the pointwise equation is `s'.bal x + 0 = s.bal x + ind dst amt x`; use `sumOver_shift` with `d₁ := fun _ => 0`, and prove `sumOver l (fun _ => 0) = 0` first.

**5.4 ★★ Burning.** Same for `burn` (caller burns their own tokens, reverts if `amt > s.bal ctx.sender`). What goes wrong in your proof if `burn` forgets the balance check? Find the `∃` counterexample. (Careful: with a single holder, `Nat` truncation can hide the bug.)

**5.5 ★★★ transferFrom with infinite approval.** Model OpenZeppelin's behaviour: `transferFrom src dst amt` called by `spender` requires `amt ≤ allow src spender` and `amt ≤ bal src`, moves the tokens with `move`, and decreases the allowance by `amt` *unless* the allowance equals `MAX = 2^256 - 1`. Prove:

- the sum is conserved (reuse `move_pointwise`, `sumOver_shift`, `sumOver_ind`);
- if the allowance was below `MAX`, it decreases by exactly `amt`;
- no other allowance changes.

**5.6 ★★★ Prove the bug.** State and prove that `moveCached` does *not* conserve the sum, with a kernel-checked witness:

```lean
example : ∃ (b : Address → Nat) (a amt : Nat),
    amt ≤ b a ∧ sumOver [a] (moveCached b a a amt) ≠ sumOver [a] b := sorry
```

**5.7 ★★ Compare-and-set approve.** Add a call `approveIf expected v` that sets the allowance to `v` only if it currently equals `expected`:

```lean
inductive ACall' where
  | approve   (v : Nat)
  | approveIf (expected v : Nat)    -- sets v only if the allowance is still `expected`
  | spend     (amt : Nat)
```

Define `astep'` and prove that a front-running spend makes the owner's `approveIf 100 50` a no-op:

```lean
theorem approveIf_blocks_frontrun (amt : Nat) (h0 : 0 < amt) (h1 : amt ≤ 100) :
    (astep' (astep' before (.spend amt)) (.approveIf 100 50)).allowance = 100 - amt := sorry
```

**5.8 ★★ Fee-on-transfer, quantified.** Prove that `depositMeasured` credits exactly what arrived, and that `depositNaive` breaks solvency from an empty vault for *every* deposit of at least 100 units:

```lean
theorem depositMeasured_credit (v : FVault) (amt : Nat) :
    (depositMeasured v amt).credited = v.credited + (amt - tokenFee amt) := sorry

theorem depositNaive_breaks (amt : Nat) (h : 100 ≤ amt) :
    ¬ (depositNaive { held := 0, credited := 0 } amt).credited ≤
      (depositNaive { held := 0, credited := 0 } amt).held := sorry
```

## Audit lens

- **Pointwise first, then sum.** Almost every accounting proof (tokens, vault shares, debt, rewards) is "an equation at each address" plus "sum it". Learn this pattern and you can verify most ledgers.
- **Self-interaction is the edge case to check first.** `src = dst`, `liquidator = borrower`, `from = to` in a swap, a vault depositing into itself. Cached reads break exactly there. In a proof the case split makes it impossible to forget.
- **State the ghost.** If the code keeps `totalSupply` separately from the mapping, the invariant "they agree" is the first thing to prove. If they can drift, find the call sequence that makes them drift: that is a finding even before you know how to profit from it.
- **Some properties only exist on traces.** The approve race has no buggy line. If you only ever prove per-call lemmas, you will never see it. Ask of every privileged setter: what can the other party do between my two calls?
- **Every token transfer is an assumption.** Write down which token behaviours the model assumes (exact amounts, no hooks, no rebasing, no blocklist) and check each one against the tokens the protocol actually accepts.

---

Previous: [04 · Modeling contracts](./04-modeling-contracts.md) · Next: [06 · Overflow and rounding](./06-overflow-and-rounding.md)
