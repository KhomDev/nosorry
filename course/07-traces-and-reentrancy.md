# 07 · Adversarial properties: traces, access control, reentrancy

**Prerequisites:** [04](./04-modeling-contracts.md), [05](./05-erc20-invariants.md).

**This file covers:** calls as data, reachable states, the invariant principle, why inductive invariants must be strong enough, access control over sequences, reentrancy (single-function, cross-function and read-only), callbacks as arbitrary traces, and transaction-ordering guarantees (slippage).

**This file does not cover:** concurrency inside a block beyond ordering, or MEV economics.

Code: [`NoSorry/M07.lean`](../NoSorry/M07.lean) · Exercises: [`Exercises/M07.lean`](../Exercises/M07.lean) · Solutions: [explained](./solutions/07-solutions.md), [compiled](../Solutions/M07.lean)

---

So far every theorem was about one call. Attackers use sequences: set up a state over several transactions, then strike. This module lifts single-call lemmas to every possible sequence of calls, and then breaks the assumption that a call runs without interruption.

## 7.1 Calls as data

Turn the contract's external interface into an `inductive`, one constructor per function, with the caller and arguments as fields. A reverted call is a no-op on the trace level: the transaction happened, but changed nothing.

```lean
abbrev Address := Nat

structure Fees where
  owner  : Address
  feeBps : Nat

inductive FCall where
  | setFee (sender : Address) (f : Nat)
  | poke   (sender : Address)

def callerOf : FCall → Address
  | .setFee a _ => a
  | .poke a     => a

-- one transaction; a failed require leaves the state unchanged
def fstep (s : Fees) : FCall → Fees
  | .setFee sndr f => if sndr = s.owner ∧ f ≤ 1000 then { s with feeBps := f } else s
  | .poke _        => s

def run (s : Fees) (cs : List FCall) : Fees := cs.foldl fstep s
```

## 7.2 Reachable states

The set of states an attacker can reach is defined inductively: the initial state is reachable, and one more call from a reachable state is reachable. This works for any contract, so write it once, generically:

```lean
inductive Reachable {S C : Type} (stepFn : S → C → S) (init : S) : S → Prop where
  | start : Reachable stepFn init init
  | after {s : S} (c : C) : Reachable stepFn init s → Reachable stepFn init (stepFn s c)

-- the invariant principle: holds initially + preserved by every call = holds forever
theorem inv_of_reachable {S C : Type} (stepFn : S → C → S) (init : S) (Inv : S → Prop)
    (h0 : Inv init) (hstep : ∀ s c, Inv s → Inv (stepFn s c)) :
    ∀ s, Reachable stepFn init s → Inv s := by
  intro s hr
  induction hr with
  | start => exact h0
  | after c _ ih => exact hstep _ c ih
```

`inv_of_reachable` is the whole theory of invariants in seven lines. Everything else is proving `hstep` for your contract, which is one lemma per external function, exactly the lemmas Modules 04–06 taught you to write.

```lean
def FeeOk (s : Fees) : Prop := s.feeBps ≤ 1000

theorem fstep_feeOk (s : Fees) (c : FCall) (h : FeeOk s) : FeeOk (fstep s c) := by
  cases c with
  | setFee a f =>
    simp only [FeeOk] at h ⊢
    simp only [fstep]
    split
    next hc => exact hc.2
    next => exact h
  | poke a => exact h

theorem fee_always_ok (init : Fees) (h0 : FeeOk init) :
    ∀ s, Reachable fstep init s → FeeOk s :=
  inv_of_reachable fstep init FeeOk h0 fstep_feeOk
```

`Reachable` and `run` describe the same states. The link is worth proving once, because some properties read better as "after any list of calls" and others as "in any reachable state":

```lean
-- the trace view and the Reachable view agree
theorem foldl_reachable (init : Fees) (cs : List FCall) :
    ∀ s, Reachable fstep init s → Reachable fstep init (cs.foldl fstep s) := by
  induction cs with
  | nil => intro s h; exact h
  | cons c cs ih => intro s h; exact ih (fstep s c) (.after c h)

theorem run_reachable (init : Fees) (cs : List FCall) : Reachable fstep init (run init cs) :=
  foldl_reachable init cs init .start
```

## 7.3 Inductive invariants must be strong enough

Not every true property can be proved this way on its own. Take the bank from Module 04 and the property "the contract holds at least as much ETH as any single user's balance":

```lean
def Weak (s : Bank) : Prop := ∀ a, s.bal a ≤ s.ethHeld

def Solvent (accts : List Address) (s : Bank) : Prop := sumOver accts s.bal ≤ s.ethHeld
```

`Weak` may be true in every reachable state, but it is not *inductive*: a state where Alice and Bob each have 60 and the contract holds 60 satisfies `Weak`, and Alice's withdrawal leaves Bob with 60 owed and 0 held. The step lemma fails, and the failing goal points at the missing fact: the contract must cover the *sum* of balances, not each one separately. Strengthening to `Solvent` gives an invariant that is inductive and implies `Weak` (for any address in the list).

This is the most common experience in real verification. The property the client cares about is a consequence of a stronger invariant that nobody wrote down. Finding that stronger invariant is understanding the protocol. It also finds bugs: if no strengthening is preserved, some call sequence breaks the property.

## 7.4 Access control over sequences

A trace-level access-control guarantee: if the owner never calls, nothing changes, however many calls others make, in any order.

```lean
theorem fstep_nonowner (s : Fees) (c : FCall) (h : callerOf c ≠ s.owner) :
    fstep s c = s := by
  cases c with
  | setFee a f =>
    simp only [callerOf] at h
    simp [fstep, h]
  | poke a => rfl

theorem nonowner_cannot_change (s : Fees) (cs : List FCall)
    (h : ∀ c ∈ cs, callerOf c ≠ s.owner) : run s cs = s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have hc : fstep s c = s := fstep_nonowner s c (h c (by simp))
    show List.foldl fstep (fstep s c) cs = s
    rw [hc]
    exact ih s (fun c' hc' => h c' (by simp [hc']))
```

This is the statement behind "only the owner can change the fee", made watertight: no sequence of non-owner calls, however long, can do it. In a real contract this is the theorem that catches the second path to privilege: an `initialize` that can be called again ([08.2](./08-real-incidents.md#82-parity-multisig-july-2017-an-initializer-anyone-could-call-again)), a role-granting function with a weaker check, a `delegatecall` to user-supplied code.

## 7.5 Reentrancy: the call that is not atomic

Every model so far assumed an external call returns without running any code. On the EVM, sending ETH with `call` runs the recipient's fallback, which can call back into the contract before the first call finishes.

```solidity
function withdraw() external {
    uint256 amt = bal[msg.sender];
    (bool ok,) = msg.sender.call{value: amt}("");   // attacker code runs here
    require(ok);
    bal[msg.sender] = 0;                              // effect after interaction
}
```

Model the attacker's fallback explicitly. A `depth` argument says how many more times the attacker re-enters before letting the calls unwind:

```lean
-- interaction before effect
def withdrawVuln (s : Bank) (a : Address) : Nat → Bank × Nat
  | 0 =>
    let amt := s.bal a
    ({ s with ethHeld := s.ethHeld - amt, bal := setKey s.bal a 0 }, amt)
  | n + 1 =>
    let amt := s.bal a
    let s1 := { s with ethHeld := s.ethHeld - amt }   -- ETH sent, balance still set
    let r := withdrawVuln s1 a n                     -- attacker re-enters
    ({ r.1 with bal := setKey r.1.bal a 0 }, amt + r.2)

-- checks-effects-interactions
def withdrawCEI (s : Bank) (a : Address) : Nat → Bank × Nat
  | 0 =>
    let amt := s.bal a
    ({ s with bal := setKey s.bal a 0, ethHeld := s.ethHeld - amt }, amt)
  | n + 1 =>
    let amt := s.bal a
    let s1 := { s with bal := setKey s.bal a 0, ethHeld := s.ethHeld - amt }
    let r := withdrawCEI s1 a n
    (r.1, amt + r.2)
```

The second component is the total paid to the attacker. Two theorems tell the whole story:

```lean
-- vulnerable: re-entering n times pays the balance n + 1 times
theorem withdrawVuln_paid (s : Bank) (a : Address) (n : Nat) :
    (withdrawVuln s a n).2 = (n + 1) * s.bal a := by
  induction n generalizing s with
  | zero => simp [withdrawVuln]
  | succ n ih => simp [withdrawVuln, ih, Nat.add_mul]; omega

-- CEI: however deep the attacker re-enters, they get their balance once
theorem withdrawCEI_paid (s : Bank) (a : Address) (n : Nat) :
    (withdrawCEI s a n).2 = s.bal a := by
  induction n generalizing s with
  | zero => simp [withdrawCEI]
  | succ n ih => simp [withdrawCEI, ih]
```

And the concrete drain, for the report:

```lean
def victimBank : Bank := { bal := fun a => if a = 7 then 10 else 0, ethHeld := 100 }
#eval (withdrawVuln victimBank 7 9).2     -- 100: attacker's 10 deposit drains 100
#eval (withdrawCEI  victimBank 7 9).2     -- 10
```

(The model saturates `ethHeld` at 0 rather than failing the send when the contract runs dry; on chain the tenth re-entry would fail. The theorem is about what the code *tries* to pay.)

This is The DAO's bug: in June 2016 an attacker re-entered its `splitDAO` path and moved about 3.6 million ETH, which led to the Ethereum hard fork [Certain]. The bug class has never gone away; it has moved to new entry points.

**The general principle.** At the moment of an external call, the attacker can run any sequence of calls to any function. So the contract's invariant must already hold at every external call, not just at the end of the function. CEI is the coding rule that makes this true; a reentrancy guard is the other way, since it turns every re-entrant call into a revert. In Lean you can state it directly: model the callback as an arbitrary `List Call` run in the middle of the function, and prove the invariant for every such list (exercise 7.6).

The variants are the same idea with a different function called back:

- **Cross-function reentrancy**: the callback calls a *different* function that reads the stale state (exercise 7.5). A `nonReentrant` modifier on one function does not protect the others.
- **Cross-contract reentrancy**: the stale state is read by another contract of the same protocol.
- **Read-only reentrancy**: the callback calls a *view* function, or another protocol reads one, and gets an inconsistent answer (7.6).

## 7.6 Read-only reentrancy

A view function cannot change state, so it is easy to think it cannot be part of an attack. But if another protocol uses it as a price oracle, a stale answer mid-call is enough. Curve pools' `get_virtual_price` could be read while `remove_liquidity` was sending ETH and before it had finished updating its state; ChainSecurity documented the pattern in its [Curve LP oracle post-mortem](https://www.chainsecurity.com/blog/curve-lp-oracle-manipulation-post-mortem) [Certain]. In February 2023 dForce, which valued Curve LP collateral with that price, lost about $3.6M to it: the stale price enabled artificial liquidations [Likely: [The Block](https://www.theblock.co/post/210518/dforce-protocol-drained-of-3-6-million-in-reentrancy-attack), [CertiK](https://www.certik.com/blog/curve-conundrum-the-dforce-attack-via-a-read-only-reentrancy-vector-exploit)].

```lean
structure Pool where
  reserve : Nat     -- ETH in the pool
  supply  : Nat     -- LP tokens outstanding

-- the price other protocols read as an oracle (1e18-scaled)
def lpPrice (p : Pool) : Nat := p.reserve * 10^18 / p.supply

-- remove `lp` tokens; returns (state seen by the callback, final state)
def removeVuln (p : Pool) (lp : Nat) : Pool × Pool :=
  let out := p.reserve * lp / p.supply
  let atCall := { p with reserve := p.reserve - out }      -- ETH sent first
  (atCall, { atCall with supply := p.supply - lp })        -- LP burned after

def removeCEI (p : Pool) (lp : Nat) : Pool × Pool :=
  let out := p.reserve * lp / p.supply
  let done := { reserve := p.reserve - out, supply := p.supply - lp }
  (done, done)                                             -- burn, then send

def pool0 : Pool := { reserve := 1000, supply := 1000 }

#eval lpPrice pool0                          -- 1000000000000000000
#eval lpPrice (removeVuln pool0 500).1       -- 500000000000000000: half price mid-call
#eval lpPrice (removeVuln pool0 500).2       -- 1000000000000000000

-- with CEI the callback sees exactly the final state
theorem removeCEI_consistent (p : Pool) (lp : Nat) :
    (removeCEI p lp).1 = (removeCEI p lp).2 := rfl
```

Before and after the call, the price is the same. Only *during* the call is it wrong, and that is exactly when the attacker's code runs. The audit question for every view function another protocol might read: is it consistent at every external call inside this contract?

## 7.7 Ordering: slippage guards

Transactions in a block are ordered by whoever builds the block. A swap's output depends on every swap before it, so a searcher can buy before the victim and sell after (a *sandwich*). No contract can stop reordering; what it can guarantee is a bound the user chooses.

```lean
def amountOut (x y dx : Nat) : Nat := y * dx / (x + dx)   -- constant product, no fee

structure Amm where
  x : Nat
  y : Nat
  deriving Repr

def swap (p : Amm) (dx minOut : Nat) : Except String (Amm × Nat) :=
  let out := amountOut p.x p.y dx
  if minOut ≤ out then .ok ({ x := p.x + dx, y := p.y - out }, out)
  else .error "slippage"

def amm0 : Amm := { x := 1000, y := 1000 }

-- the victim's quote, and what happens after an attacker swaps first
#eval amountOut amm0.x amm0.y 100                         -- 90
#eval (swap amm0 500 0).toOption.map (fun r => amountOut r.1.x r.1.y 100)   -- some 41

-- whatever ran before, a successful guarded swap pays at least minOut
theorem swap_guard {p p' : Amm} {dx minOut out : Nat}
    (h : swap p dx minOut = .ok (p', out)) : minOut ≤ out := by
  simp only [swap] at h
  split at h
  next hle =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hle
  next => simp at h
```

The theorem quantifies over the pool state `p`, which is the point: it holds *whatever* transactions came first. That is the only kind of guarantee ordering allows. The findings in this area are the functions that call a swap with `minOut = 0`, compute `minOut` on chain from the same manipulable pool, or omit a deadline.

## Exercises

The stubs are in [`Exercises/M07.lean`](../Exercises/M07.lean). `NoSorry/M07.lean` restates `OwnedCounter`, `increment`, `transferOwnership`, `transferOwnership_post` from Module 04 and `sumOver`, `occ`, `ind`, `sumOver_shift`, `sumOver_ind`, `sumOver_zero` from Module 05.

**7.1 ★ Owner never zero.** Define `ostep` for

```lean
inductive OCall where
  | increment (sender : Address)
  | transferOwnership (sender newOwner : Address)
```

where reverts are no-ops, and prove with `inv_of_reachable` that every reachable state has `owner ≠ 0` if the initial one does.

**7.2 ★★ Not inductive.** Show that `Weak` is not preserved with a concrete state and call, then prove that the strengthened invariant is preserved by `deposit` when the sender appears exactly once:

```lean
def sBad : Bank := { bal := fun a => if a = 1 ∨ a = 2 then 60 else 0, ethHeld := 60 }

example : (∀ a, sBad.bal a ≤ sBad.ethHeld) ∧
    ∃ s' amt, withdrawAll sBad { sender := 1 } = .ok (s', amt) ∧ s'.bal 2 > s'.ethHeld := sorry

theorem deposit_solvent (s : Bank) (ctx : Ctx) (accts : List Address)
    (hocc : occ ctx.sender accts = 1) (hinv : sumOver accts s.bal ≤ s.ethHeld) :
    sumOver accts (deposit s ctx).bal ≤ (deposit s ctx).ethHeld := sorry
```

**7.3 ★★ Withdrawal keeps solvency.**

```lean
theorem withdrawAll_solvent {s s' : Bank} {ctx : Ctx} {amt : Nat} (accts : List Address)
    (hocc : occ ctx.sender accts = 1) (hinv : sumOver accts s.bal ≤ s.ethHeld)
    (h : withdrawAll s ctx = .ok (s', amt)) : sumOver accts s'.bal ≤ s'.ethHeld := sorry
```

**7.4 ★★ Reentrancy guard.** `GBank` adds `locked : Bool` to the bank. Write `withdrawGuarded` in the vulnerable order (interaction before effect) but where any re-entrant call while `locked = true` reverts, which you model as paying 0 and changing nothing. Prove `(withdrawGuarded s a n).2 = s.bal a` for every depth `n` when `s.locked = false`.

**7.5 ★★★ Cross-function reentrancy.** In the vulnerable `withdraw`, the attacker's fallback does not call `withdraw` again. Instead it calls `transfer`, moving the attacker's still-unchanged ledger balance to an accomplice. Model this one-callback scenario and prove the pair extracts twice the attacker's balance:

```lean
theorem cross_extract (s : Bank) (a b : Address) (hab : a ≠ b) :
    (withdrawCross s a b).2 + (withdrawCross s a b).1.bal b = 2 * s.bal a + s.bal b := sorry
```

Then show that CEI blocks it (`cross_cei`). Write one sentence explaining why `nonReentrant` on `withdraw` alone would not have helped if `transfer` lacked the guard.

**7.6 ★★★ The callback as an arbitrary trace.** Let the callback be any list of calls executed between the ETH transfer and the end of a CEI withdrawal:

```lean
def withdrawCEIWith {C : Type} (stepFn : Bank → C → Bank) (cb : List C)
    (s : Bank) (a : Address) : Bank × Nat :=
  let s1 := { s with bal := setKey s.bal a 0, ethHeld := s.ethHeld - s.bal a }
  (cb.foldl stepFn s1, s.bal a)
```

First prove `inv_foldl`: an invariant preserved by every step is preserved by any list of steps. Then prove `withdrawCEIWith_solvent`: for every callback list, solvency holds after the withdrawal, assuming every step preserves it.

**7.7 ★★ Read-only reentrancy underprices.** Prove that the state the callback sees never has a *higher* price than before, and that it can have a strictly lower one:

```lean
theorem removeVuln_underprices (p : Pool) (lp : Nat) :
    lpPrice (removeVuln p lp).1 ≤ lpPrice p := sorry

example : ∃ p lp, lpPrice (removeVuln p lp).1 < lpPrice p := sorry
```

Which kind of protocol loses money when this price is too low, and which when it is too high?

**7.8 ★★ A sandwich turns a guarded swap into a revert.**

```lean
example : ∃ p' out, swap amm0 500 0 = .ok (p', out) ∧ swap p' 100 90 = .error "slippage" := sorry
```

Explain why the revert is the guard *working*.

## Audit lens

- **Write `inv_of_reachable` once per engagement.** Then every function lemma you prove plugs straight into a whole-protocol guarantee. The report can say "holds in every reachable state", not "holds after each function in isolation".
- **A failed step proof is either a bug or a missing invariant.** Before reporting, try to strengthen. If the strengthened invariant goes through, you have learned the real design invariant and should document it for the team. If no strengthening works, the failed goal tells you the attack state to construct.
- **Every external call is a place where the attacker runs code.** List them: ETH sends, token transfers with hooks (ERC-777 `tokensReceived`, ERC-721 `onERC721Received`, ERC-1155 `onERC1155Received`), oracle calls, flash-loan callbacks. For each, ask which invariant must hold at that line, and check it does, including for the view functions other protocols read.
- **Ordering guarantees are user-chosen bounds.** Look for every swap, liquidation and auction where the bound is missing, zero, or computed from the state the attacker controls.

---

Previous: [06 · Overflow and rounding](./06-overflow-and-rounding.md) · Next: [07b · The theory of verification](./07b-verification-theory.md), or skip ahead to [08 · Real incidents, formally](./08-real-incidents.md)
