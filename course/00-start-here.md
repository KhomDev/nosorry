# 00 · Start here

**Prerequisites:** you read Solidity, you know the common bug classes (reentrancy, rounding, access control, accounting drift), and you have written some code in any language. No Lean, type theory or proof experience is assumed.

**This file covers:** what the course teaches, how to install Lean, how the repository is laid out, and what a proof can and cannot buy an auditor.

**This file does not cover:** Lean itself. That starts in [01](./01-lean-as-a-language.md).

---

## What this course teaches

By the end you can model a Solidity contract in Lean 4, write its security properties as theorems, prove them, turn a failed proof into a concrete exploit, and read real Lean verification projects such as Nethermind's EVMYulLean, Verity, or the Blanc/Jaune bytecode stack.

Every module has four parts:

- **Theory**: the concepts, explained from zero and tied back to auditing.
- **Worked examples**: Lean code that compiles in this repository. Nothing is decorative.
- **Exercises**: graded from ★ (drill) to ★★★ (real proof work). Each one is a Lean statement with `sorry` where your proof goes, in [`Exercises/`](../Exercises).
- **Audit lens**: what the module changes about how you review a real codebase.

Worked solutions, with the reasoning written out, are in [`course/solutions/`](./solutions) and compiled in [`Solutions/`](../Solutions). Try each exercise for at least 20 minutes before you look.

## Setup

1. **Install elan**, the Lean version manager.

   macOS or Linux:

   ```bash
   curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
   ```

   Windows (PowerShell):

   ```powershell
   curl -O --location https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1
   powershell -ExecutionPolicy Bypass -f elan-init.ps1
   ```

   Or follow [lean-lang.org/install](https://lean-lang.org/install/).

2. **Install VS Code and the Lean 4 extension.** The extension shows the *infoview*, a side panel with the current proof goal. You will live in that panel.

3. **Clone and build:**

   ```bash
   git clone https://github.com/KhomDev/nosorry.git
   cd nosorry
   lake build
   ```

   elan reads [`lean-toolchain`](../lean-toolchain) and installs the pinned Lean version (**v4.37.1**) on first use. The build compiles every worked example, every exercise stub and every solution. The exercise stubs print ``declaration uses `sorry` `` warnings; that is expected.

4. **Open the folder in VS Code**, open `Exercises/M01.lean`, and put your cursor on a `sorry`. The infoview shows what is left to prove. Errors are red underlines; a finished proof shows "No goals".

5. **Check one file from the terminal:** `lake env lean Exercises/M01.lean`.

**No Mathlib.** Every example uses only core Lean 4, so the project builds in under a minute. Mathlib is the large community mathematics library; you will meet it in real projects ([09](./09-real-ecosystem.md)).

**Keyboard.** In VS Code type `\to` for →, `\and` for ∧, `\or` for ∨, `\not` for ¬, `\forall` for ∀, `\exists` for ∃, `\le` for ≤, `\ne` for ≠, `\<` and `\>` for ⟨ ⟩. Hover any symbol to see how to type it.

## Repository layout

| Path | What it holds |
| --- | --- |
| `course/NN-*.md` | The text of module NN; `NNb` is the deep dive that follows it |
| `NoSorry/MNN.lean` | Every worked example of module NN, compiled |
| `Exercises/MNN.lean` | The exercises of module NN, each with `sorry` |
| `Solutions/MNN.lean` | Reference solutions, compiled with no `sorry` |
| `course/solutions/NN-solutions.md` | The solutions explained |
| `scripts/check_course.py` | CI check: every Lean snippet in the text is compiled, every `#eval` comment is the real output |
| `scripts/AxiomAudit.lean` | CI check: no theorem in `NoSorry` or `Solutions` uses `sorry` or an unexpected axiom |

Each module lives in its own namespace (`NoSorry.M05`, `Exercises.M05`, `Solutions.M05`), so modules can reuse names such as `setKey` or `Bank` without clashing. When a module needs a definition from an earlier one, it restates it; you can always read one module file on its own.

## Roadmap

Ten core modules take you from zero to verifying a lending pool, in about 70–90 hours of focused work. Do them in order.

Four deep dives, marked **b**, add the theory: about 25 more hours. The core path does not depend on them. Read each one after its core module if you like to know why things work, or come back later. If you plan to put proofs into client reports, do not skip [07b](./07b-verification-theory.md).

| # | Module | You will be able to | Hours |
| --- | --- | --- | --- |
| 01 | [Lean as a programming language](./01-lean-as-a-language.md) | Write and run functions, structures, inductive types and folds | 6–8 |
| 01b | [Lean syntax in depth](./01b-lean-syntax-in-depth.md) | Read any Lean file: binders, precedence, termination, type classes, monad stacks, custom notation, error messages | 5–7 |
| 02 | [Propositions as types](./02-propositions-as-types.md) | Read and write logical statements; prove them by hand; turn a failed guarantee into an exploit | 8–10 |
| 02b | [Type theory: the foundation](./02b-type-theory.md) | Explain what the kernel checks: universes, recursors, the two equalities, the three axioms, quotients | 6–8 |
| 03 | [The tactic toolkit](./03-tactics.md) | Use `simp`, `omega`, `split`, `induction`, `funext` fluently; prove loop invariants | 8–10 |
| 04 | [Modeling contracts](./04-modeling-contracts.md) | Turn Solidity state, calls, modifiers, events and reverts into Lean | 6–8 |
| 04b | [Program logic](./04b-program-logic.md) | Use Hoare triples and weakest preconditions, compute a missing `require`, verify loops, apply the frame rule | 6–8 |
| 05 | [ERC-20 invariants](./05-erc20-invariants.md) | Prove a token conserves supply; catch a self-transfer bug, the approve race and fee-on-transfer insolvency | 8–10 |
| 06 | [Overflow and rounding](./06-overflow-and-rounding.md) | Prove overflow freedom, rounding direction, safe downcasts and signed edge cases | 8–10 |
| 07 | [Traces and reentrancy](./07-traces-and-reentrancy.md) | Prove invariants over every transaction sequence; model reentrancy, read-only reentrancy and slippage | 8–10 |
| 07b | [The theory of verification](./07b-verification-theory.md) | Tell safety from liveness, prove refinement, compare runs, judge what each kind of tool can claim, test a specification | 6–8 |
| 08 | [Real incidents, formally](./08-real-incidents.md) | Rebuild seven real exploits as Lean models, each with a kernel-checked PoC and a fix theorem | 6–8 |
| 09 | [The real ecosystem](./09-real-ecosystem.md) | Read EVMYulLean, Verity, Blanc/Jaune and Aeneas; read a trust base; place Lean in an audit | 4–6 |
| 10 | [Capstone: a lending pool](./10-capstone.md) | Specify and verify a small lending pool on your own | 10+ |

Appendices: [A · Tactic cheat sheet](./A-tactic-cheatsheet.md) · [B · Formal verification section of an audit report](./B-report-template.md) · [C · Glossary](./C-glossary.md)

**How to work an exercise.** Open the exercise file. `sorry` stands for a missing proof; Lean accepts the file but warns. Replace each `sorry` until the warning is gone. A file with no `sorry` and no errors is fully checked: nobody, you included, can fool the kernel.

**When you are stuck.** Look at the goal first. What is its outermost shape (→, ∧, ∀, ∃, =, ≤)? The shape tells you the next tactic. [Module 03](./03-tactics.md#31-read-the-goal-pick-the-tactic) and [Appendix A](./A-tactic-cheatsheet.md) have the table.

## What a proof buys an auditor, and what it does not

A fuzzer checks many inputs. A symbolic executor checks paths up to a bound. A proof covers every input, every path and every sequence of transactions, with no bound. That is the payoff.

The price is that you must say precisely what "correct" means, and that is where most bugs are found. Writing the specification forces you to answer questions the developers never asked: what happens on a self-transfer, with a zero amount, with an empty vault, when the recipient's fallback calls back in?

A proof is only as good as three things:

1. **The model.** If your Lean model of the contract differs from the deployed bytecode, the proof is about a different program. Hand-written models (Modules 04–07) are fast but can drift. Models extracted from Yul or bytecode ([09](./09-real-ecosystem.md)) close the gap at a large cost.
2. **The specification.** A proof of the wrong property proves nothing useful. "Total supply is conserved" says nothing about who may call `mint`.
3. **The trusted base.** The Lean kernel, any `axiom`, any tactic that runs compiled code (`native_decide`, and `bv_decide` when it calls its SAT solver; see [06](./06-overflow-and-rounding.md#62-bitvec-and-bit-blasting)), and every tool in the chain (the Solidity compiler, an extraction tool). Run `#print axioms myTheorem` on every final theorem. With only `propext`, `Classical.choice` and `Quot.sound` listed, the kernel checked everything. `sorryAx` means the proof is incomplete.

**The working rule of this course: a failed proof is a finding.** When a proof will not go through, either the property is false (you found a bug, and the stuck goal usually shows you the counterexample) or your invariant is too weak (you learned something about the code). Both belong in the report. That is also where the name comes from: in Lean, `sorry` is how you skip a proof. The deliverable has none.

## How to read the confidence tags

Claims about the outside world (incidents, tools, versions) carry a tag:

- **[Certain]**: checked against a primary source, or run in this repository.
- **[Likely]**: strong secondary evidence; may drift or be disputed.
- **[Guessing]**: the author's inference. Verify before relying on it.

Lean code needs no tag: CI compiles it.

---

Next: [01 · Lean as a programming language](./01-lean-as-a-language.md)
