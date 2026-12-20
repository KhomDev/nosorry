# 09 · The real ecosystem: from models to deployed bytecode

**Prerequisites:** [04](./04-modeling-contracts.md)–[08](./08-real-incidents.md).

**This file covers:** the gap between a hand-written model and deployed code, the three ways to close it, the Lean tools for EVM verification as of December 2026 and their trust bases, how AI agents are changing the work, verification outside the EVM, and a workflow for using Lean in a time-boxed audit.

**This file does not cover:** how to use any one tool in depth. Each has its own documentation; this module tells you which one to open and what to check before you rely on it.

There is no Lean code in this module. The exercises are reading and engineering tasks.

---

Modules 04–08 verified models you wrote by hand. A client deploys bytecode, not your model. The question this module answers is what it takes to make a theorem about the model say something about the deployed contract, and what each step costs.

## 9.1 Three ways to close the model gap

A proof about a hand-written model says nothing if the model differs from the contract. There are three strategies, in increasing cost and assurance:

1. **Hand model plus differential testing.** Keep the model, run it and the real contract on the same call sequences, and compare. Cheap, catches most modeling mistakes, guarantees nothing. This is what fits in a normal audit.
2. **Write the contract in Lean and compile it with a verified compiler.** The model *is* the source code, and a compiler-correctness proof connects it to Yul or bytecode. Only works for new code written in that language.
3. **Verify the deployed artifact.** Give Lean a formal semantics of Yul or EVM bytecode, then prove theorems about the real artifact. Highest assurance, highest effort, and the only option for code that is already deployed and immutable.

The Curve/Vyper incident ([08.5](./08-real-incidents.md#85-curve-pools-and-vyper-july-2023-the-lock-was-in-the-source-not-in-the-bytecode)) is the argument for strategy 3: a correct source-level proof did not protect the pools, because the compiler broke the property.

## 9.2 The tools

Status checked on 20 December 2026.

| Tool | Level | What it gives you | Trusted base | Status |
| --- | --- | --- | --- | --- |
| [EVMYulLean](https://github.com/NethermindEth/EVMYulLean) (Nethermind) | EVM and Yul semantics | An executable formal model of the EVM and Yul for the Cancun fork. Passes 22,330 of 22,332 Cancun conformance tests; Nethermind describes the two remaining tests as unclear and possibly non-deterministic [Certain: [Nethermind blog](https://www.nethermind.io/blog/a-trustworthy-formal-model-of-evm-yul-in-lean), Feb 2026] | Lean kernel; precompiles run as external Python or C code through Lean's FFI | Not archived; last commit 19 November 2025 [Certain: GitHub API]. Others build on it (Solidus, EVM-Smith) |
| [Clear](https://github.com/NethermindEth/Clear) (Nethermind) | Yul | A Yul model in Lean plus a verification-condition generator that turns a `.yul` file into Lean goals | Lean kernel, its Yul model, the generator, `solc` for Yul to bytecode | **Archived (read-only)**; last commit 19 November 2025 [Certain: GitHub API]. Still worth reading for its design |
| [Verity](https://github.com/lfglabs-dev/verity) (LFG Labs) | Lean contract language to Yul | Write contracts in a Lean embedded language, prove properties, compile to Yul with layered correctness proofs | Lean kernel, `solc` for Yul to bytecode, and the assumptions in its [`TRUST_ASSUMPTIONS.md`](https://github.com/lfglabs-dev/verity/blob/main/docs/TRUST_ASSUMPTIONS.md) and [`AXIOMS.md`](https://github.com/lfglabs-dev/verity/blob/main/docs/AXIOMS.md) | Active |
| [Solidus](https://www.paradigm.xyz/writing/solidus) (Paradigm) | Yul to EVM compiler | A compiler whose correctness is one Lean theorem, `Solidus.compile_correct`: compiled programs have the same outputs as the Yul input, ignoring gas. Uses a modified fork of Nethermind's semantics. Paradigm reports output almost 3× larger than `solc`'s on its test suite [Certain: Paradigm announcement] | Lean kernel and the pinned EVM/Yul semantics | Announced 2026, with a public challenge to optimize it |
| [EVM-Smith](https://reservoir.lean-lang.org/@leonardoalt/evmSmith) | EVM bytecode | Scaffolding to write bytecode directly and prove properties against EVMYulLean; examples include WETH solvency | Lean kernel, EVMYulLean, two stated axioms beyond Lean's foundations, and per-example hypotheses [Certain: its Reservoir page] | Experimental |
| Blanc / Jaune ([arXiv 2610.19764](https://arxiv.org/abs/2610.19764), [code](https://github.com/skbaek/jaune)) | Deployed bytecode | Proofs about fixed mainnet bytecode with exact gas and **no axioms beyond Lean's own**. Jaune passes all 34,205 blockchain tests of Ethereum fixture release v20.0.2 that involve forks governing mainnet since May 2025. Eight artifacts from seven compiler versions and an assembler, including a Uniswap V2 pair, WETH9, the EIP-7002 contract and a Curve pool with the 2023 lock bug [Certain: abstract] | Lean kernel and the Jaune semantics, validated by the test suite | Research, October 2026 |
| EquiVM ([arXiv 2607.26306](https://arxiv.org/abs/2607.26306)) | Deployed bytecode | An executable EVM semantics in Lean plus a specification language, Stele, and refinement proofs that bytecode behaves like the spec, independent of the compiler. LLM agents proved 35 production contracts end to end, including core contracts of Safe, Morpho, Compound and Uniswap [Certain: abstract] | Lean kernel, its EVM semantics, the Stele spec | Research, July 2026 |

Two things stand out.

**The field moves fast.** In two years one Nethermind tool was archived while three new bytecode-level approaches appeared. Check a tool's status (last commit, open issues, whether the semantics is still updated for new forks) before you commit an engagement to it.

**AI agents now write most of the proofs.** The Blanc paper reports that agents wrote its proofs in fifteen days under one author's direction; EquiVM's whole evaluation measures how well frontier models construct refinement proofs, and reports that several needed only the initial prompt. This does not weaken the guarantee: the kernel checks every proof, whoever wrote it. It moves the human work to the two places the kernel cannot help: **is the specification the right one**, and **is the trusted base acceptable**. Those are what this course trains.

## 9.3 Reading a trust base

Every verified result rests on things that are assumed, not proved. Before you rely on a proof, list them:

- **The semantics.** If the Lean model of the EVM is wrong, every proof is about a slightly different machine. Conformance test results are the evidence it is not; ask which test suite, which forks, and how many tests fail.
- **The gaps in the semantics.** Nethermind's write-up lists what its *Yul* formalization does not model: gas, running the fallback function when a contract receives ether, `CREATE` and `CREATE2`, the code-introspection opcodes (`EXTCODESIZE`, `EXTCODEHASH`, `EXTCODECOPY`, `CODECOPY`, `CODESIZE`), and the halting of `SELFDESTRUCT` [Certain: Nethermind blog]. A Yul-level proof whose property depends on any of these (reentrancy through `receive`, for instance) needs extra care.
- **The compiler.** Yul-level tools (Clear, Verity) trust `solc` to turn Yul into correct bytecode. Solidus removes that step for Yul to bytecode; bytecode-level tools (Jaune, EquiVM) trust no compiler at all.
- **Axioms.** Run `#print axioms` on the final theorems, or a whole-project audit like this repository's [`scripts/AxiomAudit.lean`](../scripts/AxiomAudit.lean). A named, documented axiom such as "Keccak-256 is collision resistant" is a reasonable assumption; anything you cannot explain is a red flag. Remember from [06.2](./06-overflow-and-rounding.md#62-bitvec-and-bit-blasting) that `bv_decide` adds an axiom that trusts compiled code when it calls the SAT solver.
- **Premises.** Theorems carry hypotheses: "hashed storage slots do not collide", "the token answers like a standard ERC-20", "the history starts from a state that represents the model". Jaune's Uniswap V2 result, for example, holds "after any valid history whose hashed slots stay apart" and, for its reserves property, "under a premise on token answers". Fee-on-transfer and rebasing tokens ([05.8](./05-erc20-invariants.md)) break the token premise constantly. Read the premises as carefully as the conclusion.

## 9.4 Beyond the EVM

The skills transfer to other chains because the method is the same: model, specify, prove, read the trust base.

- **Rust.** [Aeneas](https://github.com/AeneasVerif/aeneas) with Charon translates safe Rust into pure Lean functions, which you then verify with exactly the techniques of Modules 03–07. An experience report by Klaus, Conejero and co-authors describes a Rust-to-Lean pipeline (Charon and Aeneas, or Hax) with AI provers, applied to cryptographic code in Plonky3 and RISC Zero for the Ethereum Foundation's zkEVM verification project [Certain: [arXiv 2605.30106](https://arxiv.org/abs/2605.30106), abstract]. The same pipeline is the natural route for Solana programs written in Rust, though that report does not cover them [Likely].
- **Cardano.** Input Output released two Lean 4 libraries in May 2026 that, with the Blaster tool, let developers compile validators written in Plinth, Aiken or Plutarch to Untyped Plutus Core, import them into Lean, and prove properties or get ledger-valid counterexamples [Certain: [IOG announcement](https://iog.io/news/automated-formal-verification-for-cardano-smart-contracts)].

## 9.5 Where Lean fits in an audit

A realistic workflow for a two-to-four-week engagement:

1. **Scope.** Pick two to four properties whose violation loses funds: solvency, share-price monotonicity, access control on upgrades, conservation of a ledger. The table in [08.8](./08-real-incidents.md#88-what-the-seven-have-in-common) is a starting list. Do not try to verify everything.
2. **Model the critical module by hand** ([04](./04-modeling-contracts.md)), in flat `if`/`Except` style, mirroring the Solidity line by line, with `BitVec 256` or explicit range checks wherever overflow matters ([06](./06-overflow-and-rounding.md)).
3. **Differential-test the model.** Run the same call sequences through the model (`#eval` or a `lake exe`) and through Foundry. Any disagreement is a modeling bug or a contract bug; both are worth knowing.
4. **Prove one lemma per function, then the invariant** ([05](./05-erc20-invariants.md)–[07](./07-traces-and-reentrancy.md)).
5. **Turn every stuck proof into a question.** Either a missing invariant (document it for the team) or a bug (write the `∃` witness, then a Foundry PoC).
6. **Report** the theorem statements in plain English, the abstraction list, the trust base and the axiom audit. [Appendix B](./B-report-template.md) is a template.
7. **Escalate if needed.** For high-value, stable code, recommend a bytecode-level verification with the tools above, and name the properties you already stated: they are the specification that work needs.

## Exercises

These are reading and engineering exercises. There are no `sorry`s; the deliverable is notes or a small program. There are no reference solutions.

**9.1 ★ Find the machine.** Clone EVMYulLean and build it. Find the EVM state and the step function (the README points to them). In five sentences, describe how contract storage is represented and how one opcode changes it. Compare with the `structure` plus `setKey` approach of Module 04: what does the real semantics have to handle that your models did not?

**9.2 ★ Audit a trust base.** Open Verity's `docs/TRUST_ASSUMPTIONS.md` and `docs/AXIOMS.md`. For each assumption, write one way it could fail in practice and what a proof would then miss. Mark the ones a bytecode-level tool would remove.

**9.3 ★★ Differential-test your token.** Turn your Module 05 token into an executable: add a `main` that generates pseudo-random call sequences with a simple linear congruential generator, runs them through your model, and prints the final balances. Run the same sequences against OpenZeppelin's ERC-20 in a Foundry test. Make the outputs agree. Then switch to `moveCached` and confirm the differential test catches the self-transfer bug. (Does it catch it on random sequences? How often does a random sequence contain a self-transfer? What does that tell you about random testing versus proof?)

**9.4 ★★ Read a result.** In the Blanc/Jaune paper, find the Curve pool result. Explain in your own words why "the lock excludes reentrancy" is proved only *for bytes from a fixed compiler*, and connect it to `blocked_of_respects` in [08.5](./08-real-incidents.md#85-curve-pools-and-vyper-july-2023-the-lock-was-in-the-source-not-in-the-bytecode). Then find the premises of the Uniswap V2 theorem and list one realistic way each could fail.

**9.5 ★★★ Write a verification scope.** For a lending protocol of your choice, write the one-page "Formal verification scope" section of an audit report, using [Appendix B](./B-report-template.md): the properties proved (as English sentences and Lean statements), the model's abstractions, the trust base, and what remains for manual review. This is the document clients and other auditors will actually read.

## Reading list

- [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/): the official logic-first introduction. Read alongside Modules 02–03.
- [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/): the official programming introduction. Pairs with Module 01.
- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/): when you need Mathlib's `Finset.sum` and friends for ledgers over finite sets.
- [Lean documentation](https://lean-lang.org/documentation/): the language and tactic references.
- The tool pages and papers in 9.2, and Nethermind's [EVM/Yul write-up](https://www.nethermind.io/blog/a-trustworthy-formal-model-of-evm-yul-in-lean) for how a conformance-tested semantics is built.

## Audit lens

- **A proof is only as deployed as its trusted base.** Before quoting a verification result to a client, say which compiler, semantics and premises it rests on.
- **Specification is the scarce skill.** Agents can now produce proofs at a scale no team could a few years ago. They cannot tell you whether the theorem is the property that matters. That judgment is the auditor's.
- **Bytecode-level results make compiler bugs visible.** If a protocol's value is in old, immutable contracts built by compilers with known bugs, a bytecode-level proof (or counterexample) is the only kind that settles the question.

---

Previous: [08 · Real incidents, formally](./08-real-incidents.md) · Next: [10 · Capstone: a verified lending pool](./10-capstone.md)
