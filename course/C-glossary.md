# Appendix C · Glossary

Terms from Lean, formal verification and smart-contract security, as this course uses them. The module that introduces each term is in brackets.

Back to [00 · Start here](./00-start-here.md)

**Abstraction (of a model).** Something the model deliberately leaves out or simplifies, such as gas, events or token callbacks. Every abstraction is a place where a proof about the model might not hold for the contract. [04]

**Axiom.** A statement Lean accepts without proof. Lean's standard three are `propext`, `Classical.choice` and `Quot.sound`. `sorry` and `bv_decide`'s native-code axiom also appear in `#print axioms`. [02, 06]

**Basis point (bps).** One hundredth of a percent; 10,000 bps is 100%. [01]

**`BitVec n`.** Lean's type of `n`-bit words with wrapping arithmetic; `BitVec 256` models `uint256` inside `unchecked`. [06]

**Bit-blasting.** Turning a `BitVec` goal into a Boolean satisfiability problem, which is what `bv_decide` does. [06]

**CEI (checks-effects-interactions).** The coding rule that a function does its checks, then updates its own state, and only then calls other contracts. It makes the contract's invariant hold at every external call. [07]

**Checked arithmetic.** Solidity 0.8's default: an overflow or underflow reverts with `Panic(0x11)`. Modeled with `Except`. [06]

**Counterexample / PoC.** A concrete state and inputs that violate a property. In Lean, a proof of `∃ …, ¬ property` or of `¬ ∀ …`. [02]

**`decide`.** A tactic that proves a decidable proposition by evaluating it in the kernel. [02]

**Differential testing.** Running the model and the real contract on the same inputs and comparing outputs, to find modeling mistakes. [09]

**Donation attack / inflation attack.** Sending assets directly to a vault or market to change its exchange rate, so that someone else's deposit or withdrawal rounds in the attacker's favour. [06, 08]

**`Except ε α`.** Lean's type for a computation that either succeeds with `.ok a` or fails with `.error e`; models a function that can revert. [01, 04]

**Frame condition.** The part of a specification that says what a function does *not* change. The most often forgotten part. [02, 04]

**Inductive invariant.** A property that holds initially and is preserved by every call, so it holds in every reachable state. A true property may need strengthening before it is inductive. [07]

**Kernel.** The small core of Lean that checks every proof. Tactics, automation and AI can write proofs; only the kernel accepts them. [00]

**`Nat` subtraction.** Truncates at zero: `3 - 5 = 0`. No Solidity type behaves like this, so every `Nat` subtraction in a model needs a check before it. [01]

**`omega`.** A decision procedure for linear arithmetic over `Nat` and `Int`. [03]

**Pointwise equation.** An equation `new x + out x = old x + in x` holding at every address `x`; summed over the account list it gives conservation. [05]

**`Prop`.** The type of propositions. A proof of `P` is a value of type `P`. [02]

**Read-only reentrancy.** Another protocol reads a view function of a contract while that contract is mid-call and its state is inconsistent. [07]

**`Reachable`.** The inductively defined set of states the contract can reach from its initial state by any sequence of calls. [07]

**Reentrancy.** An external call that lets the callee call back into the caller before the caller has finished updating its state. [07]

**Refinement.** One program refines another if, whenever the first succeeds, the second succeeds with the same result (or, in general, behaves as the specification allows). [06, 09]

**Revert lemma.** A theorem stating exactly when a call fails, and with which error. [04]

**Rounding direction.** Whether an integer division rounds down or up. The safe rule: round against the user, in the protocol's favour. [06]

**`setKey`.** The course's model of writing one mapping slot: a function that returns the new value at the key and the old value elsewhere. [01]

**Slippage guard.** A user-chosen bound (`minOut`, a deadline) that makes a transaction revert if the price moved too far before it ran. [07]

**`sorry`.** A placeholder that makes Lean accept an unfinished proof. It shows up in `#print axioms` as `sorryAx`. A theorem that depends on it proves nothing. [02]

**Specification.** The precise statement of what a contract must do. The proof shows the code meets it; nothing shows the specification is the right one. That judgment is the auditor's. [02]

**Tactic.** A command that transforms a proof goal. A tactic proof is a script that builds a proof term. [03]

**Trusted base.** Everything a proof's conclusion depends on that is not itself proved: the kernel, axioms, the semantics, the compiler, the premises. [00, 09]

**Witness.** The concrete value you supply to prove an existential statement. [02]
