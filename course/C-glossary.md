# Appendix C · Glossary

Terms from Lean, formal verification and smart-contract security, as this course uses them. The module that introduces each term is in brackets.

Back to [00 · Start here](./00-start-here.md)

**Abstract interpretation.** Running a program on descriptions of values, such as ranges, that are guaranteed to cover all real values. Sound, with false alarms. [07b]

**Abstraction (of a model).** Something the model deliberately leaves out or simplifies, such as gas, events or token callbacks. Every abstraction is a place where a proof about the model might not hold for the contract. [04]

**Axiom.** A statement Lean accepts without proof. Lean's standard three are `propext`, `Classical.choice` and `Quot.sound`. `sorry` and `bv_decide`'s native-code axiom also appear in `#print axioms`. [02, 06]

**Basis point (bps).** One hundredth of a percent; 10,000 bps is 100%. [01]

**Bit-blasting.** Turning a `BitVec` goal into a Boolean satisfiability problem, which is what `bv_decide` does. [06]

**`BitVec n`.** Lean's type of `n`-bit words with wrapping arithmetic; `BitVec 256` models `uint256` inside `unchecked`. [06]

**Bounded model checking.** Exploring every call sequence up to a fixed length. A violation comes with a trace; the absence of one says nothing beyond the bound. [07b]

**CEI (checks-effects-interactions).** The coding rule that a function does its checks, then updates its own state, and only then calls other contracts. It makes the contract's invariant hold at every external call. [07]

**Checked arithmetic.** Solidity 0.8's default: an overflow or underflow reverts with `Panic(0x11)`. Modeled with `Except`. [06]

**Coercion.** A conversion Lean inserts by itself, shown as `↑`. `↑(a - b)` and `↑a - ↑b` are different numbers when `a < b` in `Nat`. [01b]

**Counterexample / PoC.** A concrete state and inputs that violate a property. In Lean, a proof of `∃ …, ¬ property` or of `¬ ∀ …`. [02]

**Counterexample to induction.** A state that satisfies a property and has a successor that does not. If it is reachable, it is an exploit; if not, the invariant needs strengthening. [07b]

**Curry–Howard.** The correspondence between propositions and types, and between proofs and programs. [02]

**`decide`.** A tactic that proves a decidable proposition by evaluating it in the kernel. [02]

**Deep and shallow embedding.** Representing programs as data with a separate semantics (deep), or directly as Lean functions (shallow). [04b]

**Definitional equality.** Equality the kernel decides by computing. `n + 0` and `n` are definitionally equal; `0 + n` and `n` are not, though they are provably equal. [02b]

**Differential testing.** Running the model and the real contract on the same inputs and comparing outputs, to find modeling mistakes. [09]

**Donation attack / inflation attack.** Sending assets directly to a vault or market to change its exchange rate, so that someone else's deposit or withdrawal rounds in the attacker's favour. [06, 08]

**Elaborator.** The part of Lean that turns source text into fully explicit terms. It is not trusted; the kernel checks its output. [02b]

**`Except ε α`.** Lean's type for a computation that either succeeds with `.ok a` or fails with `.error e`; models a function that can revert. [01, 04]

**Frame condition.** The part of a specification that says what a function does *not* change. The most often forgotten part. [02, 04]

**Frame rule.** If a command does not write what `R` depends on, `R` survives it. [04b]

**Ghost state.** Variables that exist only in the proof, such as total deposits ever made. They may observe the real state and never influence it. [04b]

**Hoare triple.** `{P} c {Q}`: if `P` holds before `c`, then `Q` holds after it. [04b]

**Hyperproperty.** A property that compares several executions, such as "splitting a trade saves nothing". [07b]

**Impredicativity.** A statement in `Prop` may quantify over anything, including all types, and still be in `Prop`. [02b]

**Inductive invariant.** A property that holds initially and is preserved by every call, so it holds in every reachable state. A true property may need strengthening before it is inductive. [07]

**Kernel.** The small core of Lean that checks every proof. Tactics, automation and AI can write proofs; only the kernel accepts them. [00]

**Liveness.** Something good eventually happens. No finite execution refutes it. [07b]

**Loop invariant.** A fact that holds before a loop and is preserved by each iteration. [03, 04b]

**`Nat` subtraction.** Truncates at zero: `3 - 5 = 0`. No Solidity type behaves like this, so every `Nat` subtraction in a model needs a check before it. [01]

**Non-interference.** What an attacker controls does not influence a protected value. [07b]

**`omega`.** A decision procedure for linear arithmetic over `Nat` and `Int`. [03]

**Partial and total correctness.** Partial: *if* the call succeeds, the result is right. Total: it also succeeds. [04b]

**Pointwise equation.** An equation `new x + out x = old x + in x` holding at every address `x`; summed over the account list it gives conservation. [05]

**`Prop`.** The type of propositions. A proof of `P` is a value of type `P`. [02]

**Quotient.** A type in which related values are made equal; functions on it must respect the relation. [02b]

**`Reachable`.** The inductively defined set of states the contract can reach from its initial state by any sequence of calls. [07]

**Read-only reentrancy.** Another protocol reads a view function of a contract while that contract is mid-call and its state is inconsistent. [07]

**Recursor.** The one primitive way to use a value of an inductive type. Recursion and induction are both instances of it. [02b]

**Reentrancy.** An external call that lets the callee call back into the caller before the caller has finished updating its state. [07]

**Refinement.** One program refines another if, whenever the first succeeds, the second succeeds with the same result (or, in general, behaves as the specification allows). [06, 09]

**Rely/guarantee.** Reasoning about a contract among others: what it relies on them not doing, and what it guarantees itself. [07b]

**Revert lemma.** A theorem stating exactly when a call fails, and with which error. [04]

**Rounding direction.** Whether an integer division rounds down or up. The safe rule: round against the user, in the protocol's favour. [06]

**Safety.** Nothing bad happens. A violation is visible after finitely many steps. [07b]

**`setKey`.** The course's model of writing one mapping slot: a function that returns the new value at the key and the old value elsewhere. [01]

**Simulation.** A relation between two systems under which each step of one is matched by the other; the usual way to prove refinement. [07b]

**Slippage guard.** A user-chosen bound (`minOut`, a deadline) that makes a transaction revert if the price moved too far before it ran. [07]

**`sorry`.** A placeholder that makes Lean accept an unfinished proof. It shows up in `#print axioms` as `sorryAx`. A theorem that depends on it proves nothing. [02]

**Specification.** The precise statement of what a contract must do. The proof shows the code meets it; nothing shows the specification is the right one. That judgment is the auditor's. [02]

**Subtype.** `{ x : α // P x }`: a value packed with a proof about it. [01b]

**Tactic.** A command that transforms a proof goal. A tactic proof is a script that builds a proof term. [03]

**Trusted base.** Everything a proof's conclusion depends on that is not itself proved: the kernel, axioms, the semantics, the compiler, the premises. [00, 09]

**Type class.** An interface that Lean finds by type, such as `Repr` or `Decidable`. A class may include laws. [01, 01b]

**Universe.** The type of a type: `Prop`, `Type`, `Type 1`, … [02b]

**Vacuous.** True because its hypotheses can never hold. The kernel accepts such theorems; a reader must not. [02b, 07b]

**Variant.** A natural number that drops on every iteration, which proves that a loop ends. [04b]

**Weakest precondition.** The least a caller must guarantee so that a command ends with `Q`. The liberal version, `wlp`, tolerates reverts. [04b]

**Well-founded recursion.** Recursion justified by a measure that drops, given with `termination_by`. [01b]

**Witness.** The concrete value you supply to prove an existential statement. [02]
