# Appendix A · Tactic cheat sheet

Every tactic this course uses, grouped by what the goal looks like. The module where each is introduced is in brackets. For the full reference, see the [Lean documentation](https://lean-lang.org/documentation/).

Back to [00 · Start here](./00-start-here.md)

## Read the goal first

Put the cursor after `by` and look at the infoview. The goal after `⊢` decides the tactic; the hypotheses above it are what you can use.

| The goal or hypothesis looks like | Try | Notes |
| --- | --- | --- |
| `P → Q` or `∀ x, …` | `intro h` / `intro x` | Moves the premise into the context [02] |
| Exactly a hypothesis `h` | `exact h` | Also `exact f h` for any term of the right type [02] |
| `Q` and you have `h : P → Q` | `apply h` | Leaves `P` as the new goal [02] |
| `P ∧ Q` or `P ↔ Q` | `constructor` | One goal per side [02] |
| `P ∨ Q` | `left` / `right` | Pick the side you can prove [02] |
| `∃ x, P x` | `exact ⟨w, proof⟩` or `refine ⟨w, ?_⟩` | The witness is the PoC [02, 03] |
| A hypothesis `h : P ∧ Q`, `P ∨ Q` or `∃ x, …` | `obtain ⟨a, b⟩ := h`, `rcases h with h1 \| h2`, `cases h with …` | Take it apart [02, 03] |
| `¬ P` | `intro h` (goal becomes `False`) | `¬ P` is `P → False` [02] |
| Contradictory hypotheses | `exact absurd h1 h2`, `omega`, `simp at h` | `simp at h` closes the goal if `h` simplifies to `False` [02, 03] |
| A function equality `f = g` | `funext x` | Then prove `f x = g x` [03] |
| Something true "by computation" | `rfl`, `decide` | `decide` evaluates a decidable `Prop` in the kernel [02, 03] |

## Arithmetic

| Situation | Tactic | Notes |
| --- | --- | --- |
| Linear facts over `Nat`/`Int`, truncated `-`, `/` and `%` by literals | `omega` | If it fails, a hypothesis is missing; add it with `have` [03] |
| Nonlinear facts (`a * b` with both variables) | a library lemma, then `omega` | `Nat.mul_le_mul`, `Nat.div_le_div_right`, `Nat.div_pos`, `Nat.div_add_mod`, `Nat.mod_lt`, `Nat.mul_comm`, `Nat.add_mul` [02, 06] |
| Division by a variable | `Nat.div_add_mod` + `Nat.mod_lt`, then `omega` | The rounding recipe of [06.3](./06-overflow-and-rounding.md#63-rounding-direction) |
| `BitVec` goals, small or bit-level | `bv_decide` | Bit-blasts to SAT; adds a native axiom when it calls the solver [06] |
| `BitVec` goals that are linear after `toNat` | `bv_omega` | Stays in the kernel [06] |

## Unfolding and simplifying

| Tactic | Use it for |
| --- | --- |
| `unfold f` / `unfold f at h` | Replace a definition by its body [03] |
| `simp` | Rewrite with the default simp set; closes many goals outright [03] |
| `simp [f, h, Ne.symm h]` | Also unfold `f` and use hypotheses as rewrite rules [03] |
| `simp only [f, h, ↓reduceIte]` | A controlled simp: only the listed lemmas. `↓reduceIte` reduces an `if` whose condition is a hypothesis [06] |
| `simpa using h` | Simplify both `h` and the goal, then close with `h` [04] |
| `rw [h]` / `rw [← h]` | Rewrite left-to-right / right-to-left with an equation [03] |
| `show T` | Restate the goal in a definitionally equal form, so later tactics see the shape you want [05] |
| `subst h` | Replace a variable everywhere using `h : x = e` [04] |

## Following the code

| Tactic | Use it for |
| --- | --- |
| `split` / `split at h` | One goal per branch of an `if` or `match` in the goal / in `h` [03] |
| `by_cases h : P` | Split on whether `P` holds [03] |
| `cases c with \| ctor1 … => … \| ctor2 … => …` | One goal per constructor, for example per external function [04, 07] |
| `induction l generalizing b with …` | Lists, `Nat` and inductive `Reachable`. `generalizing` when an argument changes on each step [03, 07] |
| `have h : P := proof` | Add an intermediate fact [03] |
| `<;>` | Run the next tactic on every goal the previous one produced [03] |
| `all_goals t` | Run `t` on every remaining goal [03] |

## The success/failure pattern

Almost every contract lemma in the course has this shape: a call returned `.ok`, prove something about the result.

```text
unfold f at h
split at h
next hc => simp at h; subst h; …   -- success branch: hc is the require condition
next    => simp at h               -- revert branch: .error _ = .ok _ is impossible
```

## Recursion, programs and system proofs

| Situation | Use | Notes |
| --- | --- | --- |
| Lean cannot see that a recursion ends | `termination_by measure`, `decreasing_by omega` | Name the branch condition with `if h : …` [01b] |
| `rfl` fails on a function that evaluates correctly | `simp [f]` or `unfold f` | Well-founded recursion does not unfold by `rfl` [01b] |
| `h : (x >>= f) = .ok b` | `bind_ok_iff.mp h` | Names the intermediate value of a `do` step [01b] |
| `h : Even 3`, or any impossible derivation | `cases h` | Inversion: no rule fits, so the goal closes [02b] |
| A cast `▸` in the goal | restate with plain types | Or make the equation hold by computation [02b] |
| A triple `{P} c {Q}` | rewrite to `wlp`, `simp` the equations, `omega` | [04b] |
| A loop | an invariant (start, step, end) and a variant | [04b] |
| A `do` program with a spec in `Std.WP` | `vcgen [f]`, with `invariants` for loops | Experimental in Lean 4.37 [04b] |
| A true invariant whose step fails | strengthen it until the bad state is excluded | [07b] |

## Checking your trust base

| Command | What it shows |
| --- | --- |
| `#print axioms thm` | Every axiom `thm` depends on [02, 05] |
| `lake env lean scripts/AxiomAudit.lean` | The same, for every theorem in the repository [00] |
| `lake env leanchecker NoSorry.M05` | Replays a compiled module through the kernel; no output means it passed [02b] |
| `#check @thm` | The full statement, with every implicit argument [01b] |
| `#check e` | The type of `e` |
| `#eval e` | Run `e` [01] |
