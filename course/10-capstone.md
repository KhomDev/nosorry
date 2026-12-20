# 10 · Capstone: a verified lending pool

**Prerequisites:** all of [01](./01-lean-as-a-language.md)–[09](./09-real-ecosystem.md).

**This file covers:** a project you do on your own: model, specify, verify and attack a small over-collateralized lending pool, then write the report.

**This file does not cover:** a solution. There is none in this repository, on purpose. The grading checklist is your answer key.

Starting point: [`Exercises/M10Capstone.lean`](../Exercises/M10Capstone.lean)

---

Budget at least ten hours. If you finish it, you can verify the core accounting of a real lending protocol, and you will have a portfolio piece that shows it.

## The contract

One asset is lent (think USDC) and one asset is collateral (think ETH). There is no interest in the base version.

```solidity
contract MiniLend {
    uint256 public cash;                          // lent asset held by the pool
    uint256 public price;                         // collateral price in lent-asset units, 1e18 scale
    uint256 public constant LTV_BPS   = 8000;     // borrow up to 80% of collateral value
    uint256 public constant LIQ_BPS   = 8500;     // liquidatable above 85%
    uint256 public constant BONUS_BPS = 500;      // liquidator gets 5% extra collateral
    address public oracle;

    mapping(address => uint256) public deposits;   // lender claims
    mapping(address => uint256) public collateral;
    mapping(address => uint256) public debt;

    function deposit(uint256 amt) external;            // lender adds cash
    function withdraw(uint256 amt) external;           // needs deposits[msg.sender] >= amt and cash >= amt
    function addCollateral(uint256 amt) external;
    function removeCollateral(uint256 amt) external;   // must stay under LTV after
    function borrow(uint256 amt) external;             // must stay under LTV after, needs cash
    function repay(uint256 amt) external;              // amt <= debt
    function liquidate(address user, uint256 repayAmt) external;  // only if above LIQ
    function setPrice(uint256 p) external;             // oracle only
}
```

The starter file fixes these definitions; change them if you can justify it in your report.

```lean
-- collateral value in lent-asset units, rounded down
def value (p : Pool) (u : Address) : Nat := p.collateral u * p.price / WAD

def healthy (p : Pool) (u : Address) : Prop := p.debt u * 10000 ≤ value p u * LTV_BPS
def liquidatable (p : Pool) (u : Address) : Prop := p.debt u * 10000 > value p u * LIQ_BPS
```

One definition you must pin down yourself: the **seized collateral** for a repayment `r` is `r * (10000 + BONUS_BPS) * 1e18 / (10000 * price)`. Rounded up or down? Decide, justify it, and prove your choice favours the protocol. (Hint: [06.3](./06-overflow-and-rounding.md#63-rounding-direction) and the Hundred Finance model in [08.4](./08-real-incidents.md#84-hundred-finance-april-2023-a-donation-plus-a-rounding-direction).)

## Milestones

1. **Model** ([04](./04-modeling-contracts.md)). Fill in one `Except String Pool` function per external function, and `step`, where reverts are no-ops. `#eval` at least ten edge cases, including `price = 0`, liquidating yourself, repaying more than the debt, and withdrawing more than you deposited.
2. **Per-function lemmas** ([04](./04-modeling-contracts.md), [05](./05-erc20-invariants.md)). For each function: who may call it, what it changes, what it leaves alone.
3. **Accounting invariant** ([05](./05-erc20-invariants.md)). `cash + Σ debt = Σ deposits` over a list of accounts. State the exact `occ` hypotheses you need, and explain why collateral does not appear in it.
4. **Safety properties** ([06](./06-overflow-and-rounding.md)). (a) A successful `borrow` or `removeCollateral` leaves the caller healthy (`borrow_healthy` is stated for you). (b) `liquidate` reverts on a position that is not liquidatable. (c) The seized amount never exceeds the user's collateral, and the liquidator never receives more value than the bonus formula promises.
5. **Trace properties** ([07](./07-traces-and-reentrancy.md)). With `inv_of_reachable`: the accounting invariant holds in every reachable state. Then: if the oracle never calls `setPrice`, a healthy position stays non-liquidatable whatever anyone else does.
6. **Find the bug.** Introduce each of these in turn and let your proofs catch it: (i) `liquidate` reads `collateral[user]` before, and writes it after, a token callback that can call `removeCollateral` ([07.5](./07-traces-and-reentrancy.md#75-reentrancy-the-call-that-is-not-atomic)); (ii) seized collateral rounds in the liquidator's favour; (iii) `repay` caches `debt[user]` and the liquidator is the borrower (the self-transfer pattern from [05](./05-erc20-invariants.md)). For each, write the `∃` counterexample.
7. **Report** ([Appendix B](./B-report-template.md)). One page: properties in plain English, the Lean statements, the abstraction list, the trust base, and the axiom audit.

## Grading checklist

- [ ] Every external function is modeled, in flat `if`/`Except` style, in the same order of checks as the Solidity.
- [ ] No model uses `Nat` subtraction without a preceding check or a proof that it cannot underflow.
- [ ] At least ten `#eval` edge cases, each with a comment saying what you expected.
- [ ] One access-control, one effect and one frame lemma per function.
- [ ] Accounting invariant proved for every function and lifted to all reachable states.
- [ ] Borrow and remove-collateral health theorems proved.
- [ ] Liquidation guard and seizure bounds proved, with the rounding direction justified in a comment.
- [ ] Oracle-only price changes: the trace theorem from milestone 5 is proved.
- [ ] Each injected bug from milestone 6 makes at least one proof fail, and has a kernel-checked counterexample.
- [ ] `#print axioms` on every final theorem lists only `propext`, `Classical.choice` and `Quot.sound` (or you explain every other axiom, such as one from `bv_decide`).
- [ ] The one-page report states what is not covered: interest, oracle manipulation within a block, token behaviour (fee-on-transfer, callbacks), gas, and the compiler.

## Stretch goals

- **Interest.** Add a borrow index that grows on each `accrue` call, with debt stored as scaled shares. Prove debt is always rounded up when converted and that `accrue` never decreases anyone's debt.
- **Bad debt.** Find a price path that leaves a position with debt above its collateral value, and prove the accounting invariant still holds while solvency does not. Write the invariant that *would* hold, and say what mechanism the protocol needs to restore it.
- **Bounded oracle.** Model the price as adversarial but limited to a 10% move per call, and prove how many calls it takes to move a position from healthy to liquidatable.
- **Empty market.** Add share-based deposits (lenders hold shares, not amounts) and reproduce the Hundred Finance attack ([08.4](./08-real-incidents.md#84-hundred-finance-april-2023-a-donation-plus-a-rounding-direction)) against your own pool. Then fix it and prove the fix.

## Share it

If you complete the capstone, publish your Lean file and report and open an issue in this repository linking to it. A reviewed capstone is a better credential than a certificate, because anyone can run `lake build` on it.

---

Previous: [09 · The real ecosystem](./09-real-ecosystem.md) · Back to [00 · Start here](./00-start-here.md)
