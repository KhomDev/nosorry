# Contributing to No Sorry

Thanks for helping make No Sorry better. Corrections, clearer explanations, shorter proofs and new exercises are all welcome.

## Ground rules

- **Cite your source.** For incidents, link a post-mortem, CVE or security-firm analysis; for tools, the repository, paper or release note. Tag the claim **[Certain]**, **[Likely]** or **[Guessing]** as described in [00 · Start here](./course/00-start-here.md#how-to-read-the-confidence-tags). Unsourced dollar figures or dates won't be merged; where sources disagree, give the range.
- **Code lives in Lean files, not in Markdown.** Every ` ```lean ` block in `course/` must appear, line for line, in the compiled file of the same module (`NoSorry/MNN.lean`, `Exercises/MNN*.lean` or `Solutions/MNN.lean`; deep dives use `M01b` and so on). Write the code there first, build it, then copy it into the text. Blocks that are not Lean (Solidity, goal states) use another tag. Appendices contain no ` ```lean ` blocks.
- **`#eval` comments are tests.** A line like `#eval f 3   -- 7` must print `7`. The checker compares them.
- **Error messages are tests too.** Put a quoted Lean error under `#guard_msgs`, so the build fails when a new Lean version changes it.
- **No `sorry` outside `Exercises/`.** Examples and solutions must be complete. If a proof needs an axiom beyond `propext`, `Classical.choice` and `Quot.sound` (for example through `bv_decide`), say so in the text.
- **Models are small on purpose.** An incident model keeps the mechanism and drops everything else. Say what it leaves out.
- **Be kind.** Assume good faith in reviews and issues.

## Making a change

1. Fork the repo and create a branch.
2. Edit the Lean files, then the text. Keep each module's structure: the Prerequisites / covers / does not cover header, theory, exercises, audit lens, previous/next links.
3. Run the same checks as CI from the repository root:

   ```bash
   lake build
   lake env lean scripts/AxiomAudit.lean
   python3 scripts/check_course.py
   ```

4. Open a pull request describing what changed and why.

## Reporting problems

Open an issue with the module and section, what is wrong, and (if you can) a source for the correct version. For Lean errors, include your `lean --version`.

## Security

This repo contains deliberately vulnerable **model** code. If you believe you have found a vulnerability in a real deployed contract, report it to that project's security contact or bug-bounty program, not here.

## License

By contributing, you agree that your contributions, code and text, are licensed under the MIT + No Capture License (MITNC-1.1), as given in [LICENSE](./LICENSE) and [LICENSE-CONTENT](./LICENSE-CONTENT).
