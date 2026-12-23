# 04 · Modeling contracts

**Prerequisites:** [03](./03-tactics.md).

**This file covers:** a fixed recipe for translating Solidity into Lean, three worked contracts (an ownable counter, an ETH bank, a crowdfund with a deadline), modifiers as higher-order functions, events, and the list of things every model leaves out.

**This file does not cover:** properties over sequences of calls ([07](./07-traces-and-reentrancy.md)) or bounded integers ([06](./06-overflow-and-rounding.md)).

Code: [`NoSorry/M04.lean`](../NoSorry/M04.lean) · Exercises: [`Exercises/M04.lean`](../Exercises/M04.lean) · Solutions: [explained](./solutions/04-solutions.md), [compiled](../Solutions/M04.lean)

---

A model is a Lean function that does what one external function of the contract does. Get the model right and the proofs are routine; get it wrong and every proof is about the wrong program. This module gives you a fixed recipe and three worked contracts.

## 4.1 The translation recipe

| Solidity | Lean model | Notes |
| --- | --- | --- |
| Storage variables | one `structure State` | one field per variable |
| `mapping(K => V)` | a function `K → V` | every key defaults to 0; write with `setKey` |
| `address` | `abbrev Address := Nat` | `address(0)` is `0` |
| `msg.sender`, `msg.value`, `block.timestamp` | a `Ctx` structure passed to every call | never read them from state |
| `require(c, "msg")` / `revert` | `if c then … else .error "msg"` | `Except String` |
| external function | `def f (s : State) (ctx : Ctx) (args) : Except String State` | add `× α` for a return value |
| modifier (`onlyOwner`) | an `if` at the top, or a higher-order function (4.5) | prove its lemma once |
| `emit Event(…)` | return a `List Event` next to the state (4.6) | optional |
| `uint256` arithmetic | `Nat` + explicit bound checks ([06](./06-overflow-and-rounding.md)) | never rely on `Nat` `-` |
| ETH balance of the contract | a field `ethHeld : Nat` | updated by `msg.value` and transfers |
| external calls | not yet ([07](./07-traces-and-reentrancy.md)) | assume no callback for now |

Three rules that save hours:

1. **Write models in flat `if … then … else .error` style.** `do` notation reads better but makes proofs unfold monad binds. Use `do` only for composing already-verified calls.
2. **Put the checks in the same order as the Solidity.** Owner check first, then input checks, then effects, line for line, so a reviewer can compare the two side by side. Reordering checks changes which error a failing call returns, and sometimes whether it reverts at all.
3. **A revert has no state.** With `Except`, the error branch carries only a message. This matches the EVM: a reverted call leaves storage untouched. You get that property for free.

## 4.2 Worked contract 1: Ownable counter

```solidity
contract OwnedCounter {
    address public owner;
    uint256 public counter;

    function increment() external {
        require(msg.sender == owner, "not owner");
        counter += 1;
    }

    function transferOwnership(address newOwner) external {
        require(msg.sender == owner, "not owner");
        require(newOwner != address(0), "zero address");
        owner = newOwner;
    }
}
```

```lean
abbrev Address := Nat

structure Ctx where
  sender : Address
  value  : Nat := 0
  time   : Nat := 0

structure OwnedCounter where
  owner   : Address
  counter : Nat
  deriving Repr

def increment (s : OwnedCounter) (ctx : Ctx) : Except String OwnedCounter :=
  if ctx.sender = s.owner then .ok { s with counter := s.counter + 1 }
  else .error "not owner"

def transferOwnership (s : OwnedCounter) (ctx : Ctx) (newOwner : Address) :
    Except String OwnedCounter :=
  if ctx.sender = s.owner then
    if newOwner = 0 then .error "zero address"
    else .ok { s with owner := newOwner }
  else .error "not owner"
```

The `:= 0` after `value` and `time` are default values: `{ sender := 1 }` is a complete `Ctx`.

Run it before proving anything:

```lean
def s0 : OwnedCounter := { owner := 1, counter := 0 }
#eval increment s0 { sender := 1 }              -- Except.ok { owner := 1, counter := 1 }
#eval increment s0 { sender := 2 }              -- Except.error "not owner"
#eval transferOwnership s0 { sender := 1 } 0    -- Except.error "zero address"
```

Now the two properties an auditor actually cares about: who can call it, and what it changes.

```lean
-- access control: success implies the caller was the owner
theorem transferOwnership_auth {s s' : OwnedCounter} {ctx : Ctx} {n : Address}
    (h : transferOwnership s ctx n = .ok s') : ctx.sender = s.owner := by
  unfold transferOwnership at h
  split at h
  next hown => exact hown
  next => simp at h

-- effect + frame: the owner changes, the counter does not
theorem transferOwnership_post {s s' : OwnedCounter} {ctx : Ctx} {n : Address}
    (h : transferOwnership s ctx n = .ok s') :
    s'.owner = n ∧ s'.counter = s.counter := by
  unfold transferOwnership at h
  split at h
  next =>
    split at h
    next => simp at h
    next =>
      simp at h      -- h : { s with owner := n } = s'
      subst h
      simp
  next => simp at h
```

These statements have a theory, Hoare logic, which [04b](./04b-program-logic.md) develops. The proof pattern is always the same: unfold, split on each `require`, close the revert branches with `simp at h`, and in the success branch turn `h` into an equation for the new state.

## 4.3 Worked contract 2: a bank with ETH

```solidity
contract Bank {
    mapping(address => uint256) public bal;

    function deposit() external payable {
        bal[msg.sender] += msg.value;
    }

    function withdrawAll() external {
        uint256 amt = bal[msg.sender];
        require(amt > 0, "nothing to withdraw");
        bal[msg.sender] = 0;
        payable(msg.sender).transfer(amt);
    }
}
```

The model tracks the contract's own ETH next to the ledger, because the key safety property ("the contract can always pay everyone") relates the two.

```lean
-- from Module 3, with its two simp lemmas
def setKey (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x = k then v else m x
@[simp] theorem setKey_same (m : Address → Nat) (k : Address) (v : Nat) :
    setKey m k v k = v := by simp [setKey]
@[simp] theorem setKey_other (m : Address → Nat) (k x : Address) (v : Nat)
    (h : x ≠ k) : setKey m k v x = m x := by simp [setKey, h]

structure Bank where
  bal     : Address → Nat
  ethHeld : Nat

def deposit (s : Bank) (ctx : Ctx) : Bank :=
  { s with bal     := setKey s.bal ctx.sender (s.bal ctx.sender + ctx.value),
           ethHeld := s.ethHeld + ctx.value }

-- returns the new state and the ETH sent out
def withdrawAll (s : Bank) (ctx : Ctx) : Except String (Bank × Nat) :=
  if s.bal ctx.sender = 0 then .error "nothing to withdraw"
  else .ok ({ s with bal     := setKey s.bal ctx.sender 0,
                     ethHeld := s.ethHeld - s.bal ctx.sender },
            s.bal ctx.sender)
```

`deposit` cannot revert, so it returns `Bank` directly. Its full specification is two lemmas: the sender gains exactly `msg.value`, everyone else is untouched.

```lean
theorem deposit_sender (s : Bank) (ctx : Ctx) :
    (deposit s ctx).bal ctx.sender = s.bal ctx.sender + ctx.value := by
  simp [deposit]

theorem deposit_other (s : Bank) (ctx : Ctx) (a : Address) (h : a ≠ ctx.sender) :
    (deposit s ctx).bal a = s.bal a := by
  simp [deposit, h]
```

Notice what the model leaves out: the actual ETH transfer can fail or call back into the contract. For now the model assumes it succeeds with no callback. Module 07 removes that assumption and shows why it matters. (`transfer` forwards only 2300 gas, which historically blocked most reentrancy. Gas costs have changed across forks, and current guidance is to stop relying on that stipend; a model should not rely on it either.)

## 4.4 Worked contract 3: a crowdfund with a deadline

Time-dependent logic is where many logic bugs live: an inclusive bound where the spec meant exclusive, a claim and a refund both open at the same moment, a state that is never closed.

```solidity
contract Crowdfund {
    address public owner; uint256 public goal; uint256 public deadline;
    uint256 public raised; bool public claimed;
    mapping(address => uint256) public pledged;

    function pledge() external payable {
        require(block.timestamp < deadline, "campaign over");
        pledged[msg.sender] += msg.value;
        raised += msg.value;
    }
    function claim() external {
        require(msg.sender == owner, "not owner");
        require(block.timestamp >= deadline, "campaign running");
        require(raised >= goal, "goal not reached");
        require(!claimed, "already claimed");
        claimed = true;
        payable(owner).transfer(raised);
    }
    function refund() external {
        require(block.timestamp >= deadline, "campaign running");
        require(raised < goal, "goal reached");
        uint256 amt = pledged[msg.sender];
        pledged[msg.sender] = 0;
        payable(msg.sender).transfer(amt);
    }
}
```

```lean
structure Crowdfund where
  owner    : Address
  goal     : Nat
  deadline : Nat
  raised   : Nat
  claimed  : Bool
  pledged  : Address → Nat

def pledge (s : Crowdfund) (ctx : Ctx) : Except String Crowdfund :=
  if ctx.time < s.deadline then
    .ok { s with pledged := setKey s.pledged ctx.sender (s.pledged ctx.sender + ctx.value),
                 raised  := s.raised + ctx.value }
  else .error "campaign over"

-- returns the new state and the ETH paid out
def claim (s : Crowdfund) (ctx : Ctx) : Except String (Crowdfund × Nat) :=
  if ctx.sender = s.owner then
    if s.deadline ≤ ctx.time then
      if s.goal ≤ s.raised then
        if s.claimed = false then .ok ({ s with claimed := true }, s.raised)
        else .error "already claimed"
      else .error "goal not reached"
    else .error "campaign running"
  else .error "not owner"

def refund (s : Crowdfund) (ctx : Ctx) : Except String (Crowdfund × Nat) :=
  if s.deadline ≤ ctx.time then
    if s.raised < s.goal then
      .ok ({ s with pledged := setKey s.pledged ctx.sender 0 }, s.pledged ctx.sender)
    else .error "goal reached"
  else .error "campaign running"
```

The property that matters most: the owner's payout and the backers' refunds are never both possible. If they were, the same ETH could leave twice.

```lean
-- the owner's payout and the backers' refunds can never both be open
theorem claim_excludes_refund {s s' : Crowdfund} {c1 c2 : Ctx} {paid : Nat}
    (h : claim s c1 = .ok (s', paid)) : refund s c2 = .error "goal reached" ∨
      refund s c2 = .error "campaign running" := by
  unfold claim at h
  split at h
  next =>
    split at h
    next =>
      split at h
      next hgoal =>
        unfold refund
        have hnot : ¬ s.raised < s.goal := by omega
        by_cases ht : s.deadline ≤ c2.time
        · left; simp [ht, hnot]
        · right; simp [ht]
      next => simp at h
    next => simp at h
  next => simp at h
```

Two things to notice. First, the theorem is about the *same* state `s`; the two calls race against the same storage. Second, it holds because `claim` uses `goal ≤ raised` and `refund` uses `raised < goal`: exact complements. Change either comparison to the other strictness and the proof breaks at the boundary `raised = goal`, which is the finding. Exercise 4.7 asks what `refund` does to `raised`, and why that matters for this theorem after a refund.

## 4.5 Modifiers as higher-order functions

A Solidity modifier wraps a function body. In Lean that is a function that takes a function. Prove the modifier's lemma once and every function that uses it gets the lemma for free:

```lean
def onlyOwner {σ : Type} (owner : σ → Address) (f : σ → Ctx → Except String σ) :
    σ → Ctx → Except String σ :=
  fun s ctx => if ctx.sender = owner s then f s ctx else .error "not owner"

theorem onlyOwner_auth {σ : Type} {owner : σ → Address} {f : σ → Ctx → Except String σ}
    {s s' : σ} {ctx : Ctx} (h : onlyOwner owner f s ctx = .ok s') : ctx.sender = owner s := by
  unfold onlyOwner at h
  split at h
  next hc => exact hc
  next => simp at h

def increment' : OwnedCounter → Ctx → Except String OwnedCounter :=
  onlyOwner OwnedCounter.owner (fun s _ => .ok { s with counter := s.counter + 1 })

theorem increment'_auth {s s' : OwnedCounter} {ctx : Ctx}
    (h : increment' s ctx = .ok s') : ctx.sender = s.owner :=
  onlyOwner_auth h
```

`σ` is any state type, so `onlyOwner` works for every contract in this course. The access-control lemma for `increment'` is one line. In a codebase with forty `onlyOwner` functions, this is forty one-line lemmas, and the forty-first function that forgot the modifier is the one whose lemma you cannot write.

## 4.6 Events

Events do not change storage, but off-chain systems (indexers, bridges, monitoring) depend on them. A missing or wrong event is usually a low-severity finding, but a bridge relayer that trusts events can turn it into a critical one. Model them as a log returned next to the state:

```lean
inductive Event where
  | ownershipTransferred (previous next : Address)
  deriving Repr, DecidableEq

def transferOwnershipE (s : OwnedCounter) (ctx : Ctx) (newOwner : Address) :
    Except String (OwnedCounter × List Event) :=
  if ctx.sender = s.owner then
    if newOwner = 0 then .error "zero address"
    else .ok ({ s with owner := newOwner }, [.ownershipTransferred s.owner newOwner])
  else .error "not owner"

theorem transferOwnershipE_emits {s s' : OwnedCounter} {ctx : Ctx} {n : Address}
    {log : List Event} (h : transferOwnershipE s ctx n = .ok (s', log)) :
    log = [.ownershipTransferred s.owner n] := by
  unfold transferOwnershipE at h
  split at h
  next =>
    split at h
    next => simp at h
    next =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  next => simp at h
```

The theorem says the event carries the *old* owner. Emitting `owner` after the assignment, so that both fields hold the new owner, is a real and common slip, and this lemma catches it.

## 4.7 What every model abstracts, and why it matters

A model always leaves things out. List them in your notes for every engagement:

- **Gas.** A loop over an unbounded array is fine in Lean and a denial of service on chain.
- **Bounded integers.** `Nat` never overflows; `uint256` does ([06](./06-overflow-and-rounding.md)).
- **External calls and callbacks.** Reentrancy lives here ([07](./07-traces-and-reentrancy.md)).
- **Storage layout and proxies.** Two variables sharing a slot after an upgrade is invisible to a `structure`.
- **ABI encoding, `abi.encodePacked` collisions, signatures.** Out of scope of a functional model.
- **`msg.sender` realism.** The model allows `sender = 0`; the chain does not. Either add the assumption to your theorems or justify why it does not matter.
- **Token behaviour.** A model that treats an ERC-20 `transfer` as "balance moves by exactly `amt`" is wrong for fee-on-transfer, rebasing and hook-bearing tokens ([05](./05-erc20-invariants.md#58-fee-on-transfer-tokens)).
- **Compiler behaviour.** The model is of the Solidity you read, not the bytecode that runs. [08.5](./08-real-incidents.md#85-curve-pools-and-vyper-july-2023-the-lock-was-in-the-source-not-in-the-bytecode) shows a real case where that gap cost money, and [09](./09-real-ecosystem.md) covers tools that close it.

A proof never covers what the model leaves out. Your report should say so plainly ([Appendix B](./B-report-template.md)).

## Exercises

The stubs are in [`Exercises/M04.lean`](../Exercises/M04.lean).

**4.1 ★ Revert lemma.** Prove that a non-owner can never increment:

```lean
theorem increment_nonowner (s : OwnedCounter) (ctx : Ctx) (h : ctx.sender ≠ s.owner) :
    increment s ctx = .error "not owner" := sorry
```

**4.2 ★ Pausable.** Fill in `pause`, `unpause` (owner only) and `incrementP`, which reverts with `"paused"` when paused, for this state:

```lean
structure Pausable where
  owner   : Address
  paused  : Bool
  counter : Nat
```

Prove: if `incrementP` succeeds then `s.paused = false`.

**4.3 ★★ Bank withdrawal spec.** Prove the full specification of `withdrawAll`:

```lean
theorem withdrawAll_spec {s s' : Bank} {ctx : Ctx} {amt : Nat}
    (h : withdrawAll s ctx = .ok (s', amt)) :
    amt = s.bal ctx.sender ∧
    s'.bal ctx.sender = 0 ∧
    (∀ a, a ≠ ctx.sender → s'.bal a = s.bal a) := sorry
```

Hint: after `simp at h`, Lean may give you `h : (…, …) = (s', amt)`. `Prod.mk.injEq` splits it, or use `obtain ⟨rfl, rfl⟩ := h`.

**4.4 ★★ Two-step ownership.** Model OpenZeppelin's `Ownable2Step`: `transferOwnership2` sets `pendingOwner` (owner only); `acceptOwnership` sets `owner := pendingOwner` and clears it, callable only by `pendingOwner`. Prove:

```lean
theorem accept_spec {s s' : Owned2} {ctx : Ctx}
    (h : acceptOwnership s ctx = .ok s') :
    ctx.sender = s.pendingOwner ∧ s'.owner = s.pendingOwner ∧ s'.pendingOwner = 0 := sorry
```

Then ask yourself: what happens if `pendingOwner = 0` and someone calls `acceptOwnership` from address 0? Can that happen on chain? Should the model reject it?

**4.5 ★★★ Timelock.** Model a timelock that `queue`s an action id with an `eta` (admin only, requires `eta ≥ ctx.time + delay`) and `execute`s it (anyone, requires `ctx.time ≥ eta`, then clears it). Use `queued : Nat → Option Nat` for the id-to-eta map. Prove that no action can run before the delay has passed since it was queued:

```lean
theorem timelock_delay {s s1 s2 : Timelock} {c1 c2 : Ctx} {id eta : Nat}
    (h1 : queue s c1 id eta = .ok s1)
    (h2 : execute s1 c2 id = .ok s2) :
    c2.time ≥ c1.time + s.delay := sorry
```

Think about what this theorem does **not** say: could the admin change `delay` or re-queue the same id between the two calls? Write the stronger statement you would want in an audit report.

**4.6 ★ Late pledges revert.**

```lean
theorem pledge_late (s : Crowdfund) (ctx : Ctx) (h : s.deadline ≤ ctx.time) :
    pledge s ctx = .error "campaign over" := sorry
```

**4.7 ★★ The refund spec.**

```lean
theorem refund_spec {s s' : Crowdfund} {ctx : Ctx} {paid : Nat}
    (h : refund s ctx = .ok (s', paid)) :
    paid = s.pledged ctx.sender ∧ s'.pledged ctx.sender = 0 ∧
    s'.raised = s.raised ∧ s.raised < s.goal := sorry
```

`refund` never lowers `raised`. Is that a bug? Consider what `claim_excludes_refund` needs after several refunds, and what would happen if `refund` did decrease `raised` below a goal that had been reached.

**4.8 ★ A modifier, reused.** Define `setGoal (g : Nat)` with `onlyOwner` and prove its access-control lemma in one line with `onlyOwner_auth`. Then write one sentence for the report: why is an owner who can change `goal` after pledges arrive a finding even though only the owner can do it?

## Audit lens

- **Model each external function separately, then prove three lemmas per function.** Access control (who can call), effect (what changes), frame (what stays). Three lemmas per function is a clean audit artifact.
- **Mutual exclusion is a property, not a comment.** Claim versus refund, liquidate versus repay, finalize versus cancel: whenever two paths spend the same money, state that they cannot both succeed on one state, and prove it.
- **The abstraction list is part of the deliverable.** Section 4.7 is not a disclaimer; it tells the client which bug classes the proof covers and which still need manual review or fuzzing.
- **Exercise 4.5 is a pattern.** A two-call theorem ("if A then later B, then C") is how you capture timing and ordering guarantees: timelocks, cooldowns, vesting, oracle staleness.

---

Previous: [03 · The tactic toolkit](./03-tactics.md) · Next: [04b · Program logic](./04b-program-logic.md), or skip ahead to [05 · ERC-20 invariants](./05-erc20-invariants.md)
