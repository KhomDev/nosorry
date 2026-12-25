<h1 align="center">No Sorry</h1>

<p align="center">
  <b>A failed proof is a finding.</b><br>
  A free, open course in Lean 4 formal verification for smart-contract auditors: from your first <code>#eval</code> to kernel-checked exploits of real incidents.
</p>

<p align="center">
  <a href="https://github.com/KhomDev/nosorry/actions/workflows/ci.yml"><img src="https://github.com/KhomDev/nosorry/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="./LICENSE"><img src="https://img.shields.io/badge/license-MITNC--1.1-blue" alt="License: MITNC-1.1"></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-informative" alt="Lean v4.37.1">
</p>

---

Fuzzers check many inputs. Proofs check all of them. Most formal-verification material is written for mathematicians or for compiler engineers; this course is written for auditors. It assumes you read Solidity and know the bug classes, and assumes nothing about Lean, logic or type theory.

You learn to model a contract in Lean 4, write its security properties as theorems, prove them, and, when a proof will not go through, turn the stuck goal into a concrete exploit. In Lean, `sorry` is how you skip a proof. The deliverable has none.

## The path

```mermaid
flowchart LR
    A["01–03 · Lean<br/>programs, logic, tactics"] --> B["04–05 · Models<br/>contracts, ERC-20 invariants"]
    B --> C["06–07 · Attacks<br/>overflow, rounding, reentrancy"]
    C --> D["08 · Incidents<br/>seven real exploits in Lean"]
    D --> E["09 · Ecosystem<br/>EVMYulLean, Verity, Jaune"]
    E --> F["10 · Capstone<br/>a verified lending pool"]
```

| # | Module | You will be able to | Hours |
| --- | --- | --- | --- |
| 00 | [Start here](./course/00-start-here.md) | Install Lean, read the repository, know what a proof does and does not buy you | 1 |
| 01 | [Lean as a programming language](./course/01-lean-as-a-language.md) | Write and run functions, structures, inductive types, folds and fixed-width integers | 6–8 |
| 01b | [Lean syntax in depth](./course/01b-lean-syntax-in-depth.md) | Read any Lean file: binders, precedence, termination, type classes, monad stacks, custom notation, error messages | 5–7 |
| 02 | [Propositions as types](./course/02-propositions-as-types.md) | Read and write logical statements, prove them by hand, refute a false guarantee | 8–10 |
| 02b | [Type theory: the foundation](./course/02b-type-theory.md) | Explain what the kernel checks: universes, recursors, the two equalities, the three axioms, quotients | 6–8 |
| 03 | [The tactic toolkit](./course/03-tactics.md) | Use `simp`, `omega`, `split`, `induction`, `funext`; prove loop invariants | 8–10 |
| 04 | [Modeling contracts](./course/04-modeling-contracts.md) | Turn Solidity state, calls, modifiers, events and reverts into Lean | 6–8 |
| 04b | [Program logic](./course/04b-program-logic.md) | Use Hoare triples and weakest preconditions, compute a missing `require`, verify loops, apply the frame rule | 6–8 |
| 05 | [ERC-20 invariants](./course/05-erc20-invariants.md) | Prove supply conservation; catch a self-transfer bug, the approve race and fee-on-transfer insolvency | 8–10 |
| 06 | [Overflow and rounding](./course/06-overflow-and-rounding.md) | Prove overflow freedom, rounding direction, safe downcasts and `mulDiv`; break the vault inflation attack | 8–10 |
| 07 | [Traces and reentrancy](./course/07-traces-and-reentrancy.md) | Prove invariants over every call sequence; model reentrancy, read-only reentrancy and slippage | 8–10 |
| 07b | [The theory of verification](./course/07b-verification-theory.md) | Tell safety from liveness, prove refinement, compare runs, judge what each kind of tool can claim, test a specification | 6–8 |
| 08 | [Real incidents, formally](./course/08-real-incidents.md) | Rebuild The DAO, Parity, BeautyChain, Hundred Finance, Curve/Vyper, Balancer V2 and Cetus, each with a kernel-checked PoC and a fix theorem | 6–8 |
| 09 | [The real ecosystem](./course/09-real-ecosystem.md) | Place EVMYulLean, Verity, Solidus, Blanc/Jaune, EquiVM and Aeneas; read a trust base; use Lean in a time-boxed audit | 4–6 |
| 10 | [Capstone: a lending pool](./course/10-capstone.md) | Specify, verify and attack a lending pool on your own | 10+ |

Modules marked **b** are deep dives. The core path 01–10 does not depend on them, so you can skip them on a first pass.

Appendices: [A · Tactic cheat sheet](./course/A-tactic-cheatsheet.md) · [B · Report template](./course/B-report-template.md) · [C · Glossary](./course/C-glossary.md)

Every module has **theory** explained from zero, **worked examples** that compile, **exercises** graded ★ to ★★★ with `sorry` where your proof goes, and an **audit lens** on what it changes in a real review. Worked solutions, with the reasoning written out, are in [`course/solutions/`](./course/solutions/01-solutions.md).

## What is inside

- **99 graded exercises**: 67 in modules 01–08 and 32 in the deep dives, plus five engineering exercises in 09 and an open-ended capstone.
- **Four deep dives into the theory** (01b, 02b, 04b, 07b): Lean's syntax, its type theory, program logic, and the theory of verification. Every rule is itself a theorem checked in this repository, from the soundness of Hoare's loop rule to the safety/liveness decomposition.
- **Seven real incidents** modeled in Lean, from The DAO (2016) to Cetus (2025): what happened (sourced, with confidence tags), the mechanism in one sentence, the smallest model, an `∃` proof of concept and a `∀` fix theorem.
- **A whole-repository axiom audit** that lists every theorem that trusts anything beyond Lean's three standard axioms. Two do, on purpose: they use `bv_decide`, and the course explains why that matters.
- **No Mathlib.** Core Lean 4 only, so the project builds in minutes, not hours.

## Who it's for

- **Smart-contract auditors** who want to state a property precisely and prove it, not just fuzz it
- **Security researchers** who want to read Lean verification work (EVMYulLean, Verity, the bytecode-level papers) and judge what it actually guarantees
- **Solidity developers** who want to know what "formally verified" should mean before they pay for it
- **Lean users** who want a realistic, adversarial application domain

## Run it

You need [elan](https://lean-lang.org/install/), the Lean version manager. It installs the pinned Lean (**v4.37.1**) from [`lean-toolchain`](./lean-toolchain) on first use.

```bash
git clone https://github.com/KhomDev/nosorry.git
cd nosorry
lake build                                  # examples, exercise stubs and solutions
lake env lean scripts/AxiomAudit.lean       # which theorems trust what
python3 scripts/check_course.py             # every snippet in the text compiles, every #eval comment is true
```

The exercise stubs print ``declaration uses `sorry` `` warnings: that is the work left for you. Open the folder in VS Code with the Lean 4 extension, open [`Exercises/M01.lean`](./Exercises/M01.lean), and put your cursor on a `sorry`.

| Path | What it is |
| --- | --- |
| [`course/`](./course/00-start-here.md) | The text: modules 00–10, appendices, solution walkthroughs |
| [`NoSorry/`](./NoSorry) | Every worked example, one file per module, compiled by CI |
| [`Exercises/`](./Exercises) | Exercise stubs with `sorry`, and the capstone starter |
| [`Solutions/`](./Solutions) | Reference solutions, compiled by CI |
| [`scripts/`](./scripts) | The axiom audit and the course checker |

## Why you can trust the text

- **The code is compiled, not pasted.** CI fails if a Lean snippet in the text is not, line for line, in a compiled file; if an `#eval` comment differs from what Lean prints; if a relative link or anchor is broken; or if any example or solution uses `sorry`.
- **Claims about the outside world are tagged.** **[Certain]**: checked against a primary source or run here. **[Likely]**: strong secondary evidence, may drift or be disputed. **[Guessing]**: the author's inference. Loss figures for incidents are given as ranges where sources disagree.
- **Models are labeled as models.** A proof here is about a small Lean model of a contract, never about deployed bytecode. Module 09 explains what it takes to close that gap.

## Contributing

Found an error, a proof that could be clearer, or an out-of-date tool status? Issues and PRs are welcome. See [CONTRIBUTING.md](./CONTRIBUTING.md). Corrections with a source link get merged fastest.

Finished the capstone? Open an issue with a link to your repository.

## License

Code and course text are both under the **MIT + No Capture License (MITNC-1.1)**: [LICENSE](./LICENSE) for the code, [LICENSE-CONTENT](./LICENSE-CONTENT) for the text. The two files have the same terms.

You may use, change, share and sell the work if you keep the copyright and license notices. The license grants no rights to an AI developer that trains on public works and then restricts lawful research on its public model, or limits a frontier model to selected partners; Section 2 has the exact definition and the exceptions. This summary is not the license: the license files are what counts.

## Disclaimer

No Sorry is educational material. It is **not** an audit, not legal or financial advice, and no guarantee that code following it is secure. The incident models are deliberately small reconstructions of the cited public post-mortems, not the original contracts; vulnerable examples are for learning, not deployment.

## Credits

Written by [KhomDev](https://khomdev.org), with AI assistance for research, drafting and proof engineering; every Lean line is checked by the kernel and every incident fact against the linked source.

Built on the work of the Lean community and the [Lean FRO](https://lean-fro.org), the authors of [EVMYulLean](https://github.com/NethermindEth/EVMYulLean), [Verity](https://github.com/lfglabs-dev/verity), [Solidus](https://www.paradigm.xyz/writing/solidus), [Jaune](https://github.com/skbaek/jaune), EquiVM and [Aeneas](https://github.com/AeneasVerif/aeneas), and the security teams whose public post-mortems are cited in Module 08.

See also: [Rugproof](https://github.com/KhomDev/rugproof), the KhomDev path for Solana security.
