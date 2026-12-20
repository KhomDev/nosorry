# Appendix B · Report template: the formal verification section

A template for the section of an audit report that covers Lean work. It is what clients and other auditors read, so it must be understandable without opening a Lean file, and honest about what was not proved.

Copy it, delete the guidance in italics, and keep every heading. An empty "Not covered" section is a red flag, not an achievement.

Back to [00 · Start here](./00-start-here.md)

---

## Formal verification

### Summary

*Two or three sentences: which contracts, how many properties, the outcome (all proved / N findings), and the single most important limitation.*

> We modeled `Vault.sol` (commit `abc1234`) in Lean 4 and proved four properties covering share accounting and access control. Proving them uncovered one finding (F-3). The proofs are about a hand-written model, checked against the contract by differential testing, not about the deployed bytecode.

### Scope

| Item | Value |
| --- | --- |
| Contracts and commit | *`Vault.sol` at `abc1234`* |
| Lean version | *`leanprover/lean4:v4.37.1`* |
| Proof repository | *link and commit* |
| Model files | *`Model/Vault.lean`* |
| Effort | *person-days* |

### Properties

*One row per theorem. The English sentence must be precise enough that a reader could disagree with it. Link each to its Lean statement.*

| # | Property, in English | Lean statement | Status |
| --- | --- | --- | --- |
| P-1 | *Every successful deposit mints at least one share.* | *`deposit_pos`* | *Proved* |
| P-2 | *The sum of all balances equals `totalSupply` in every reachable state.* | *`supply_inv`* | *Proved, under premise A-2* |
| P-3 | *Only the owner can change the fee, over any sequence of calls.* | *`nonowner_cannot_change`* | *Proved* |
| P-4 | *A withdrawal never pays more than the caller's balance.* | *`withdraw_bounded`* | *Failed: counterexample, see F-3* |

### Findings from the proofs

*For each failed proof: the counterexample as concrete numbers, the Lean `∃` statement that proves it, and the matching Foundry PoC. Cross-reference the main findings list.*

### Model and abstractions

*What the model leaves out. Use the list from [04.7](./04-modeling-contracts.md#47-what-every-model-abstracts-and-why-it-matters) and say, for each item, why it does not affect the properties above, or that it might.*

- *Integers: `Nat` with explicit checks, `BitVec 256` for `unchecked` blocks.*
- *External calls: modeled as … / not modeled.*
- *Token behaviour: standard ERC-20 assumed (no fee-on-transfer, no rebasing, no hooks).*
- *Gas, events, storage layout: not modeled.*

### How the model was checked against the code

*Differential testing ([09.1](./09-real-ecosystem.md#91-three-ways-to-close-the-model-gap)): how many call sequences, generated how, compared on which outputs. Any disagreement found and how it was resolved.*

### Trusted base and premises

| # | Assumption | Why it is reasonable | What breaks if it is false |
| --- | --- | --- | --- |
| A-1 | *The Lean 4 kernel is sound.* | *Small, widely used kernel.* | *Every proof.* |
| A-2 | *Each account appears once in the account list (`occ a accts = 1`).* | *Mirrors the mapping.* | *P-2.* |
| A-3 | *The Solidity compiler preserves the model's semantics.* | *…* | *All properties; see the Curve/Vyper incident.* |

### Axiom audit

*Paste the output of `#print axioms` for each final theorem, or the repository-wide audit. Explain every axiom other than `propext`, `Classical.choice` and `Quot.sound`.*

```text
'supply_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Not covered

*The most important section. List what a reader might assume was verified but was not.*

- *Functions outside the model: …*
- *Properties not stated: oracle manipulation within a block, MEV, liveness, gas.*
- *Upgrades and proxy storage collisions.*
- *The deployed bytecode: the proofs are about the model.*

### Recommendations

*For example: keep the Lean model in CI so it fails when the contract changes; escalate to bytecode-level verification ([09.2](./09-real-ecosystem.md#92-the-tools)) for the immutable core.*
