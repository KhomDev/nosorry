# 04b · Program logic: Hoare triples and weakest preconditions

**Prerequisites:** [04](./04-modeling-contracts.md).

**This file covers:** the theory behind the proofs you wrote in 04: partial and total correctness, Hoare's proof rules, weakest preconditions, a small language with real loops and its semantics, loop invariants and termination, the frame rule, ghost state, and the program logic in Lean's own library.

**This file does not cover:** properties of whole call sequences. Those are [07](./07-traces-and-reentrancy.md) and [07b](./07b-verification-theory.md).

Code: [`NoSorry/M04b.lean`](../NoSorry/M04b.lean) · Exercises: [`Exercises/M04b.lean`](../Exercises/M04b.lean) · Solutions: [explained](./solutions/04b-solutions.md), [compiled](../Solutions/M04b.lean)

---

Every lemma in Module 04 had one shape: *if the state was like this, and the call returned `.ok`, then the new state is like that.* That shape is a *Hoare triple*, and there has been a theory of it since 1969. You will meet its vocabulary, preconditions, postconditions and loop invariants, in most other verification tools, from Dafny to the Certora Prover. This module builds the theory in Lean, proves its rules correct, and uses it to compute a missing `require`.

## 4b.1 Hoare triples

`{P} c {Q}` reads: if `P` holds before the command `c`, then `Q` holds after it. There are two versions, and they differ on what happens if `c` does not finish normally.

```lean
abbrev Cmd (σ : Type) := σ → Except String σ

-- partial correctness: if the call succeeds, Q holds afterwards
def Triple {σ : Type} (P : σ → Prop) (c : Cmd σ) (Q : σ → Prop) : Prop :=
  ∀ s s', P s → c s = .ok s' → Q s'

-- total correctness: the call does succeed, and Q holds afterwards
def Total {σ : Type} (P : σ → Prop) (c : Cmd σ) (Q : σ → Prop) : Prop :=
  ∀ s, P s → ∃ s', c s = .ok s' ∧ Q s'

theorem Total.partial {σ : Type} {P Q : σ → Prop} {c : Cmd σ} (h : Total P c Q) :
    Triple P c Q := by
  intro s s' hP hc
  obtain ⟨t, ht, hQ⟩ := h s hP
  rw [hc] at ht
  cases ht
  exact hQ
```

Partial correctness says nothing about calls that revert. That is often what you want: a reverted call changes nothing. But look at what it allows:

```lean
-- a contract that always reverts meets every partial specification
def bricked {σ : Type} : Cmd σ := fun _ => .error "disabled"

theorem bricked_meets_everything {σ : Type} (P Q : σ → Prop) : Triple P bricked Q := by
  intro s s' _ h
  simp [bricked] at h
```

A contract that reverts on every call satisfies *every* partial specification: solvent, access-controlled, supply-conserving, and useless. So partial theorems need a partner: a total triple, or a lemma that says exactly when the call succeeds. Module 04's revert lemmas are that partner.

## 4b.2 Commands and their proof rules

Build commands from four parts, plus a branch. Each part gets one rule, and each rule is a theorem.

```lean
section Rules
variable {σ : Type} {P P' Q Q' R : σ → Prop} {c c₁ c₂ : Cmd σ}

def skip : Cmd σ := fun s => .ok s
def require (b : σ → Bool) (msg : String) : Cmd σ :=
  fun s => if b s then .ok s else .error msg
def update (f : σ → σ) : Cmd σ := fun s => .ok (f s)
def seq (c₁ c₂ : Cmd σ) : Cmd σ := fun s =>
  match c₁ s with
  | .error e => .error e
  | .ok s₁   => c₂ s₁
def ite' (b : σ → Bool) (c₁ c₂ : Cmd σ) : Cmd σ := fun s => if b s then c₁ s else c₂ s

infixr:60 " ;; " => seq

theorem Triple.skip : Triple P skip P := by
  intro s s' hP h
  simp [M04b.skip] at h
  exact h ▸ hP

theorem Triple.require (b : σ → Bool) (msg : String) :
    Triple P (require b msg) (fun s => P s ∧ b s = true) := by
  intro s s' hP h
  unfold M04b.require at h
  split at h
  next hb => cases h; exact ⟨hP, hb⟩
  next => cases h
```

```lean
-- the assignment rule reads backwards: Q must hold of the updated state
theorem Triple.update (f : σ → σ) : Triple (fun s => Q (f s)) (update f) Q := by
  intro s s' hQ h
  cases h
  exact hQ

theorem Triple.seq (h₁ : Triple P c₁ R) (h₂ : Triple R c₂ Q) : Triple P (c₁ ;; c₂) Q := by
  intro s s' hP h
  unfold M04b.seq at h
  split at h
  next => cases h
  next s₁ hs₁ => exact h₂ s₁ s' (h₁ s s₁ hP hs₁) h

theorem Triple.ite (b : σ → Bool)
    (h₁ : Triple (fun s => P s ∧ b s = true) c₁ Q)
    (h₂ : Triple (fun s => P s ∧ b s = false) c₂ Q) : Triple P (ite' b c₁ c₂) Q := by
  intro s s' hP h
  unfold ite' at h
  split at h
  next hb => exact h₁ s s' ⟨hP, hb⟩ h
  next hb => exact h₂ s s' ⟨hP, by simpa using hb⟩ h

-- strengthen what you assume, weaken what you promise
theorem Triple.consequence (hP : ∀ s, P' s → P s) (h : Triple P c Q) (hQ : ∀ s, Q s → Q' s) :
    Triple P' c Q' :=
  fun s s' hp hc => hQ s' (h s s' (hP s hp) hc)
```

In the usual notation:

| Rule | Reads |
| --- | --- |
| skip | `{P} skip {P}` |
| require | `{P} require b {P ∧ b}` |
| assignment | `{Q[f(s)/s]} s := f(s) {Q}` |
| sequence | from `{P} c₁ {R}` and `{R} c₂ {Q}`, conclude `{P} c₁; c₂ {Q}` |
| branch | from `{P ∧ b} c₁ {Q}` and `{P ∧ ¬b} c₂ {Q}`, conclude `{P} if b then c₁ else c₂ {Q}` |
| consequence | the precondition may be strengthened, the postcondition weakened |

Two of them deserve a comment.

**The assignment rule runs backwards.** To have `Q` after the write, `Q` must hold before it, with the new value already substituted. To have `x ≤ 10` after `x := x + 1`, you need `x + 1 ≤ 10` before.

**The consequence rule is where assumptions get in.** The direction is easy to mix up. You may always assume *more* than needed and promise *less* than you know. A report that says "holds provided the oracle is honest" has strengthened a precondition, and the reader must be told.

These theorems make up a *soundness* proof: whatever you derive with the rules is true of the actual function. In most tools, soundness of the rules is an assumption. Here the kernel checked it.

## 4b.3 Weakest preconditions

Deriving a triple by hand means guessing the intermediate assertion `R` at each `;`. Dijkstra's observation was that no guess is needed: start from the postcondition and *compute* backwards the weakest condition that guarantees it.

```lean
section WP
variable {σ : Type} {P Q : σ → Prop}

-- "if c succeeds from s, Q holds": the weakest liberal precondition
def wlp (c : Cmd σ) (Q : σ → Prop) : σ → Prop := fun s => ∀ s', c s = .ok s' → Q s'

-- "c succeeds from s, and Q holds": the weakest precondition
def wp (c : Cmd σ) (Q : σ → Prop) : σ → Prop := fun s => ∃ s', c s = .ok s' ∧ Q s'

theorem triple_iff_wlp (c : Cmd σ) : Triple P c Q ↔ ∀ s, P s → wlp c Q s :=
  ⟨fun h s hP s' hc => h s s' hP hc, fun h s s' hP hc => h s hP s' hc⟩

theorem total_iff_wp (c : Cmd σ) : Total P c Q ↔ ∀ s, P s → wp c Q s := Iff.rfl
```

"Weakest" means that it asks for the least: `triple_iff_wlp` says that a precondition works exactly when it implies `wlp c Q`. The two versions differ on failure, just like the two triples. `wlp` accepts a revert, `wp` does not. One equation for each command turns the definition into a calculator:

```lean
@[simp] theorem wlp_require (b : σ → Bool) (m : String) (s : σ) :
    wlp (require b m) Q s ↔ (b s = true → Q s) := by
  cases h : b s <;> simp [wlp, require, h]

@[simp] theorem wlp_update (f : σ → σ) (s : σ) : wlp (update f) Q s ↔ Q (f s) := by
  simp [wlp, update]

@[simp] theorem wlp_seq (c₁ c₂ : Cmd σ) (s : σ) :
    wlp (c₁ ;; c₂) Q s ↔ wlp c₁ (wlp c₂ Q) s := by
  cases h : c₁ s <;> simp [wlp, seq, h]

@[simp] theorem wp_require (b : σ → Bool) (m : String) (s : σ) :
    wp (require b m) Q s ↔ (b s = true ∧ Q s) := by
  cases h : b s <;> simp [wp, require, h]
```

(The `wp` equations for `update` and `;;` look the same as the `wlp` ones; they are in the Lean file.) Compare the two `require` equations. Under `wlp`, the check is something you may *assume* in the rest of the function. Under `wp`, it is something the caller must *establish*. One line of Solidity, two roles, and the difference is an implication against a conjunction.

This calculator is the core of an automatic verifier. The tool computes the weakest precondition of your function, asks an SMT solver whether your stated precondition implies it, and shows you a counterexample if it does not.

## 4b.4 Worked example: the missing require, computed

```lean
structure Vault where
  cash : Nat      -- tokens the vault holds
  owed : Nat      -- sum of user balances
  deriving Repr, DecidableEq

def Solvent (v : Vault) : Prop := v.owed ≤ v.cash

def withdraw (amt : Nat) : Cmd Vault :=
  require (fun v => amt ≤ v.owed) "too much" ;;
  update (fun v => { v with owed := v.owed - amt }) ;;
  update (fun v => { v with cash := v.cash - amt })

theorem withdraw_solvent (amt : Nat) : Triple Solvent (withdraw amt) Solvent := by
  rw [triple_iff_wlp]
  intro v hv
  simp only [withdraw, wlp_seq, wlp_require, wlp_update, Solvent, decide_eq_true_eq] at *
  omega
```

The proof is mechanical: turn the triple into `wlp`, let the equations run, and leave the arithmetic to `omega`. No intermediate assertion was written.

Now someone adds a keeper tip, paid out of the vault's cash:

```lean
-- the same function, now paying a keeper out of the vault's cash
def withdrawTip (amt tip : Nat) : Cmd Vault :=
  require (fun v => amt ≤ v.owed) "too much" ;;
  update (fun v => { v with owed := v.owed - amt }) ;;
  update (fun v => { v with cash := v.cash - amt - tip })

-- the calculus computes exactly what the caller must guarantee
theorem withdrawTip_wlp (amt tip : Nat) (v : Vault) :
    wlp (withdrawTip amt tip) Solvent v ↔
      (amt ≤ v.owed → v.owed - amt ≤ v.cash - amt - tip) := by
  simp [withdrawTip, Solvent]
```

Read the right-hand side of `withdrawTip_wlp`: after the call, the vault is solvent only if the cash left after *both* payments covers the remaining debt. The original invariant, `owed ≤ cash`, does not imply that. So the triple is false, and a state that satisfies one but not the other is the exploit:

```lean
-- and a state that violates it is the exploit
theorem withdrawTip_breaks : ¬ Triple Solvent (withdrawTip 10 1) Solvent := by
  intro h
  have := h ⟨100, 100⟩ ⟨89, 90⟩ (by simp [Solvent]) rfl
  simp [Solvent] at this
```

This is a method, not a trick. **Compute the `wlp` of the invariant through the function, and compare it with the checks in the code. Whatever is in the first and not in the second is a missing `require`, or a fact you still have to prove as an invariant.** Exercise 4b.4 puts it back.

## 4b.5 A small language with real loops

So far a command was a Lean function, which always terminates. That is a *shallow embedding*: contracts are represented by functions of the host language. To talk about loops that may run forever, make programs into data and define separately what running them means. That is a *deep embedding*, and it is how EVMYulLean represents Yul.

```lean
abbrev Store := String → Nat

def Store.set (s : Store) (x : String) (v : Nat) : Store := fun y => if y = x then v else s y

inductive Stmt where
  | skip
  | assign  (x : String) (e : Store → Nat)
  | require (b : Store → Bool)
  | seq     (c₁ c₂ : Stmt)
  | ite     (b : Store → Bool) (c₁ c₂ : Stmt)
  | while   (b : Store → Bool) (body : Stmt)

-- Big c s s' : started in s, the statement c finishes without reverting, in s'
inductive Big : Stmt → Store → Store → Prop where
  | skip {s} : Big .skip s s
  | assign {x e s} : Big (.assign x e) s (s.set x (e s))
  | require {b s} (h : b s = true) : Big (.require b) s s
  | seq {c₁ c₂ s s₁ s₂} (h₁ : Big c₁ s s₁) (h₂ : Big c₂ s₁ s₂) : Big (.seq c₁ c₂) s s₂
  | iteTrue {b c₁ c₂ s s'} (hb : b s = true) (h : Big c₁ s s') : Big (.ite b c₁ c₂) s s'
  | iteFalse {b c₁ c₂ s s'} (hb : b s = false) (h : Big c₂ s s') : Big (.ite b c₁ c₂) s s'
  | whileDone {b c s} (hb : b s = false) : Big (.while b c) s s
  | whileStep {b c s s₁ s₂} (hb : b s = true) (h₁ : Big c s s₁)
      (h₂ : Big (.while b c) s₁ s₂) : Big (.while b c) s s₂
```

`Big` is a *big-step semantics*: `Big c s s'` holds when `c`, started in `s`, finishes in `s'`. It is an inductive predicate ([02b.6](./02b-type-theory.md#2b6-inductive-predicates-and-inversion)), so a proof of it is a record of an execution. A `require` that fails has no rule, and neither has a loop that never ends. For both, no final state exists.

| | Shallow (04, 4b.2) | Deep (4b.5) |
| --- | --- | --- |
| A program is | a Lean function | a value of type `Stmt` |
| Running it | is evaluating the function | is a separate definition you must trust or test |
| Good for | verifying one contract | statements about *all* programs: compilers, analyses, proof rules |
| Loops without a bound | must be bounded or given fuel | expressed directly |

```lean
def Hoare (P : Store → Prop) (c : Stmt) (Q : Store → Prop) : Prop :=
  ∀ s s', P s → Big c s s' → Q s'
```

## 4b.6 The loop rule

A loop invariant `I` holds before the first iteration and is preserved by each one. Then it holds at the end, together with the negated condition. Nothing needs to be known about the number of iterations.

```lean
theorem Hoare.while {I : Store → Prop} {b : Store → Bool} {c : Stmt}
    (body : Hoare (fun s => I s ∧ b s = true) c I) :
    Hoare I (.while b c) (fun s => I s ∧ b s = false) := by
  intro s s' hI h
  generalize hw : Stmt.while b c = w at h
  induction h with
  | whileDone hb => cases hw; exact ⟨hI, hb⟩
  | whileStep hb h₁ _ _ ih₂ => cases hw; exact ih₂ (body _ _ ⟨hI, hb⟩ h₁) rfl
  | _ => cases hw
```

The proof is an induction on the execution: a finished loop took finitely many steps, and `I` survived each of them.

The other rules are as before:

```lean
theorem Hoare.assign {Q : Store → Prop} {x : String} {e : Store → Nat} :
    Hoare (fun s => Q (s.set x (e s))) (.assign x e) Q := by
  intro s s' hQ h
  cases h
  exact hQ

theorem Hoare.seq {P R Q : Store → Prop} {c₁ c₂ : Stmt}
    (h₁ : Hoare P c₁ R) (h₂ : Hoare R c₂ Q) : Hoare P (.seq c₁ c₂) Q := by
  intro s s' hP h
  cases h with
  | seq a b => exact h₂ _ _ (h₁ _ _ hP a) b

theorem Hoare.consequence {P P' Q Q' : Store → Prop} {c : Stmt}
    (hP : ∀ s, P' s → P s) (h : Hoare P c Q) (hQ : ∀ s, Q s → Q' s) : Hoare P' c Q' :=
  fun s s' hp hc => hQ s' (h s s' (hP s hp) hc)
```

A payout loop, specified and proved:

```lean
-- while (i < n) { paid += amt; i += 1; }
def payLoop : Stmt :=
  .while (fun s => s "i" < s "n")
    (.seq (.assign "paid" (fun s => s "paid" + s "amt"))
          (.assign "i" (fun s => s "i" + 1)))

def PayInv (s : Store) : Prop := s "paid" = s "i" * s "amt" ∧ s "i" ≤ s "n"

theorem payLoop_spec :
    Hoare (fun s => s "i" = 0 ∧ s "paid" = 0) payLoop (fun s => s "paid" = s "n" * s "amt") := by
  have body : Hoare (fun s => PayInv s ∧ decide (s "i" < s "n") = true)
      (.seq (.assign "paid" (fun s => s "paid" + s "amt"))
            (.assign "i" (fun s => s "i" + 1))) PayInv := by
    refine Hoare.consequence ?_ (Hoare.seq Hoare.assign Hoare.assign) (fun _ h => h)
    intro s ⟨⟨hpaid, _⟩, hlt⟩
    simp only [decide_eq_true_eq] at hlt
    simp only [PayInv, Store.set]
    simp [hpaid, Nat.succ_mul]
    omega
  refine Hoare.consequence ?_ (Hoare.while body) ?_
  · intro s ⟨hi, hp⟩                       -- 1. the invariant holds at the start
    simp [PayInv, hi, hp]
  · intro s ⟨⟨hpaid, hle⟩, hdone⟩           -- 3. invariant and exit condition give the result
    have hin : s "i" = s "n" := by simp at hdone; omega
    rw [hpaid, hin]
```

Every loop proof has these three obligations:

1. **Start:** the precondition implies the invariant.
2. **Step:** the invariant and the loop condition, through the body, give the invariant again.
3. **End:** the invariant and the *negated* condition imply the postcondition.

The second half of `PayInv`, `i ≤ n`, is needed only for step 3. At the exit we know `¬ i < n`, and without `i ≤ n` we could not conclude `i = n`. The bound on the counter is easy to forget, and without it a correct loop does not verify.

**Finding an invariant.** Start from the postcondition and replace the final value by the loop variable: `paid = n * amt` becomes `paid = i * amt`. Then add the range of each counter. If step 2 fails, the goal that is left tells you which fact about the state is missing.

## 4b.7 Termination: partial correctness is not enough

`Hoare` is a partial notion, so an infinite loop satisfies everything:

```lean
theorem spin_proves_anything (P Q : Store → Prop) :
    Hoare P (.while (fun _ => true) .skip) Q := by
  refine Hoare.consequence (P := fun _ => True) (fun _ _ => trivial)
    (Hoare.while (I := fun _ => True) (fun _ _ _ _ => trivial)) ?_
  intro s ⟨_, h⟩
  cases h
```

To prove that a loop finishes, find a *variant*: a natural number that drops on every iteration. It cannot drop forever.

```lean
-- total rule: a natural number that drops on every iteration
theorem while_total {I : Store → Prop} {b : Store → Bool} {c : Stmt} (V : Store → Nat)
    (body : ∀ s, I s → b s = true → ∃ s', Big c s s' ∧ I s' ∧ V s' < V s) :
    ∀ s, I s → ∃ s', Big (.while b c) s s' ∧ I s' ∧ b s' = false := by
  intro s hI
  generalize hn : V s = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    cases hb : b s with
    | false => exact ⟨s, .whileDone hb, hI, hb⟩
    | true =>
      obtain ⟨s₁, h₁, hI₁, hlt⟩ := body s hI hb
      obtain ⟨s₂, h₂, hI₂, hb₂⟩ := ih (V s₁) (hn ▸ hlt) s₁ hI₁ rfl
      exact ⟨s₂, .whileStep hb h₁ h₂, hI₂, hb₂⟩

theorem payLoop_terminates (s : Store) : ∃ s', Big payLoop s s' := by
  obtain ⟨s', h, _⟩ := while_total (I := fun _ => True) (V := fun s => s "n" - s "i")
    (b := fun s => decide (s "i" < s "n"))
    (c := .seq (.assign "paid" (fun s => s "paid" + s "amt"))
               (.assign "i" (fun s => s "i" + 1)))
    (by
      intro s _ hb
      refine ⟨_, .seq .assign .assign, trivial, ?_⟩
      simp at hb
      simp [Store.set]
      omega) s trivial
  exact ⟨s', h⟩
```

On chain, every execution ends, because gas runs out. That makes the total statement more important, not less. "Terminates" becomes "terminates within the block gas limit", and the variant gives you the number of iterations. A variant that an attacker can enlarge (`users.length`) is an unbounded-loop finding.

## 4b.8 The frame rule

A function's specification says what it changes. A caller also needs to know what it leaves alone. Stating that separately for every variable does not scale, so state it once: a fact about slots that `c` does not write is still true after `c`.

```lean
abbrev Mem := Nat → Nat

def OnlyWrites (W : Nat → Prop) (c : Cmd Mem) : Prop :=
  ∀ m m', c m = .ok m' → ∀ k, ¬ W k → m' k = m k

def DependsOn (D : Nat → Prop) (R : Mem → Prop) : Prop :=
  ∀ m m', (∀ k, D k → m k = m' k) → R m → R m'

theorem frame_rule {P Q R : Mem → Prop} {c : Cmd Mem} {W D : Nat → Prop}
    (h : Triple P c Q) (hW : OnlyWrites W c) (hD : DependsOn D R)
    (disjoint : ∀ k, D k → ¬ W k) :
    Triple (fun m => P m ∧ R m) c (fun m => Q m ∧ R m) := by
  intro m m' ⟨hP, hR⟩ hc
  exact ⟨h m m' hP hc, hD m m' (fun k hk => (hW m m' hc k (disjoint k hk)).symm) hR⟩
```

`R` is the *frame*. You verify the function against its own small footprint, `P` and `Q`, and the rule adds any `R` that depends on other slots. *Separation logic* builds the disjointness into its connective `∗`, so that `{P} c {Q}` gives `{P ∗ R} c {Q ∗ R}` without a side condition.

Notice what the rule needs: `disjoint`. On the EVM, that is a claim about storage layout. Mapping slots are disjoint because hashes are assumed not to collide. Proxy and implementation slots are disjoint only if someone made sure of it. Every storage-collision bug is a frame rule applied where its side condition was false.

## 4b.9 Ghost state

Some specifications talk about history: "the balance equals everything deposited minus everything withdrawn". The contract stores no such totals. *Ghost state* adds them to the proof only.

```lean
structure Bank where
  bal : Nat
  deriving Repr

structure GhostBank where
  real      : Bank
  deposited : Nat      -- exists only in the proof
  withdrawn : Nat      -- exists only in the proof

def Bank.deposit (b : Bank) (n : Nat) : Bank := { b with bal := b.bal + n }

def GhostBank.deposit (g : GhostBank) (n : Nat) : GhostBank :=
  { g with real := g.real.deposit n, deposited := g.deposited + n }

def GhostBank.Accounted (g : GhostBank) : Prop :=
  g.real.bal + g.withdrawn = g.deposited

theorem GhostBank.deposit_accounted {g : GhostBank} (n : Nat) (h : g.Accounted) :
    (g.deposit n).Accounted := by
  simp only [Accounted, deposit, Bank.deposit] at *
  omega

-- erasure: the ghost fields never influence the real ones
theorem GhostBank.erase (g : GhostBank) (n : Nat) : (g.deposit n).real = g.real.deposit n := rfl
```

The `erase` theorem is what makes this honest: ghost fields may *observe* the real state and must never influence it. If a ghost variable appears in a condition of the real code, you have verified a different contract. Certora's ghosts and the `ghost` keyword in Dafny are the same idea.

## 4b.10 The same theory in Lean's standard library

Lean ships a program logic of this kind in `Std.WP`, with a tactic, `vcgen`, that computes weakest preconditions for `do` programs in any monad stack. The notation is `⦃ P ⦄ prog ⦃ Q ⦄`, with an optional second postcondition after `;` for errors:

```lean
section Std
open Std.WP
set_option experimental.vcgen true

def withdrawM (amt : Nat) : StateT Nat (Except String) Unit := do
  let bal ← get
  if amt ≤ bal then set (bal - amt) else throw "insufficient balance"

theorem withdrawM_spec (amt b₀ : Nat) :
    ⦃ fun bal => bal = b₀ ⦄
    withdrawM amt
    ⦃ fun _ bal => bal + amt = b₀; fun _ => b₀ < amt ⦄ := by
  vcgen [withdrawM] <;> omega
```

Compare it with 4b.1: the value returned and the final state are arguments of the postcondition, and the error case gets its own claim. So one triple states both the effect and the revert condition. For a loop, you supply the invariant, and `vcgen` leaves the three obligations of 4b.6:

```lean
def sumTo (l : List Nat) : Id Nat := do
  let mut acc := 0
  for x in l do acc := acc + x
  return acc

theorem sumTo_spec (l : List Nat) : ⦃ True ⦄ sumTo l ⦃ fun r => r = l.sum ⦄ := by
  vcgen [sumTo] invariants
  · fun seen _ acc => acc = seen.sum
  all_goals simp_all
  rfl
end Std
```

`seen` is the part of the list already processed. The invariant says that the accumulator is its sum.

`vcgen` is marked experimental in Lean 4.37 (hence the `set_option`), and it replaces an older tactic, `mvcgen`, which you will still see in tutorials [Certain: the documentation in the pinned toolchain]. For a model you intend to maintain, the plain `unfold`/`split` style of Module 04 is less likely to break when Lean is updated. For long `do` programs, `vcgen` saves a lot of work.

## Exercises

The stubs are in [`Exercises/M04b.lean`](../Exercises/M04b.lean).

**4b.1 ★ Two empty specifications.** Prove both. Then say, for each, what it would look like in an audit report.

```lean
theorem triple_false : Triple (fun _ => False) c Q := sorry
theorem triple_true : Triple P c (fun _ => True) := sorry
```

**4b.2 ★ Postconditions combine.** This is why you can prove effect and frame separately.

```lean
theorem triple_and (h₁ : Triple P c Q) (h₂ : Triple P c Q') :
    Triple P c (fun s => Q s ∧ Q' s) := sorry
```

**4b.3 ★★ Total is partial plus "does not revert".**

```lean
theorem wp_iff (s : σ) : wp c Q s ↔ wlp c Q s ∧ ∃ s', c s = .ok s' := sorry
```

**4b.4 ★★ Put the missing require back.** Define `withdrawTipFixed` as one `require` in front of `withdrawTip`, and prove that it preserves solvency. Choose the check by reading `withdrawTip_wlp`.

```lean
def withdrawTipFixed (amt tip : Nat) : Cmd Vault := sorry
theorem withdrawTipFixed_solvent (amt tip : Nat) :
    Triple Solvent (withdrawTipFixed amt tip) Solvent := sorry
```

**4b.5 ★★★ Find the invariant.** Follow the recipe at the end of 4b.6.

```lean
def gaussLoop : Stmt :=
  .while (fun s => s "i" < s "n")
    (.seq (.assign "i" (fun s => s "i" + 1))
          (.assign "total" (fun s => s "total" + s "i")))
theorem gaussLoop_spec :
    Hoare (fun s => s "i" = 0 ∧ s "total" = 0) gaussLoop
      (fun s => 2 * s "total" = s "n" * (s "n" + 1)) := sorry
```

**4b.6 ★★ Unrolling a loop once.** Bounded model checkers rely on this equivalence each time they unroll.

```lean
theorem while_unroll (b : Store → Bool) (c : Stmt) (s s' : Store) :
    Big (.while b c) s s' ↔ Big (.ite b (.seq c (.while b c)) .skip) s s' := sorry
```

**4b.7 ★★★ The language is deterministic.** Induct on the first derivation, and generalize the second final state.

```lean
theorem Big.det {c : Stmt} {s s₁ s₂ : Store} (h₁ : Big c s s₁) (h₂ : Big c s s₂) : s₁ = s₂ := sorry
```

**4b.8 ★★ Use the frame rule.** Prove it by applying `frame_rule`, not by unfolding.

```lean
def credit (a n : Nat) : Cmd Mem := update (fun m k => if k = a then m k + n else m k)
theorem credit_frame (a b n v : Nat) (hab : b ≠ a) :
    Triple (fun m => m a = 0 ∧ m b = v) (credit a n) (fun m => m a = n ∧ m b = v) := sorry
```

## Audit lens

- **Ask "partial or total?" of every verification claim.** "The invariant is preserved by all functions" is usually partial. Funds that can never be withdrawn satisfy it.
- **Compare `wlp` with the code's checks.** Extra conditions in the `wlp` are missing checks. Extra checks in the code are either redundant or guard a property nobody wrote down; ask which.
- **A loop needs three things: an invariant, a variant, and a bound on the variant.** If the team can give the first two but not the third, look for a gas denial of service.
- **State the frame.** "And changes nothing else" is the most valuable sentence in a function's specification, and the first one to become false after an upgrade.

---

Previous: [04 · Modeling contracts](./04-modeling-contracts.md) · Next: [05 · ERC-20 invariants](./05-erc20-invariants.md)
