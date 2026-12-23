# 07b · The theory of verification

**Prerequisites:** [07](./07-traces-and-reentrancy.md). [04b](./04b-program-logic.md) helps.

**This file covers:** transition systems and why every true invariant has an inductive strengthening, safety and liveness, frozen funds, refinement, hyperproperties, what no tool can decide, bounded model checking and abstract interpretation, invariants in an adversarial environment, and how to test a specification.

**This file does not cover:** new contract models. It explains, in general, what you did in 05–07, and gives you the vocabulary to judge other tools' claims.

Code: [`NoSorry/M07b.lean`](../NoSorry/M07b.lean) · Exercises: [`Exercises/M07b.lean`](../Exercises/M07b.lean) · Solutions: [explained](./solutions/07b-solutions.md), [compiled](../Solutions/M07b.lean)

---

A client asks: "Is it formally verified?" The useful answer has four parts: which *kind* of property, about which *system*, against which *environment*, and by a method with which *blind spots*. This module gives each part a precise meaning. All the theorems are short, and all of them are checked.

## 7b.1 Transition systems

Forget Solidity for a moment. A contract is a set of states, some of them initial, and a relation that says which state can follow which.

```lean
structure System (σ : Type) where
  init : σ → Prop
  next : σ → σ → Prop

inductive System.Reach {σ : Type} (M : System σ) : σ → Prop where
  | init {s} (h : M.init s) : M.Reach s
  | step {s s'} (h : M.Reach s) (n : M.next s s') : M.Reach s'

def System.Invariant {σ : Type} (M : System σ) (P : σ → Prop) : Prop := ∀ s, M.Reach s → P s

structure System.Inductive {σ : Type} (M : System σ) (I : σ → Prop) : Prop where
  init : ∀ s, M.init s → I s
  next : ∀ s s', I s → M.next s s' → I s'
```

There are two different notions here, and many stuck proofs come from confusing them:

- An **invariant** holds in every *reachable* state.
- An **inductive** invariant holds initially and is preserved by every step, *from any state that satisfies it*, reachable or not.

The second implies the first, and that is the proof method of Module 07:

```lean
theorem System.Inductive.invariant {σ : Type} {M : System σ} {I : σ → Prop}
    (h : M.Inductive I) : M.Invariant I := by
  intro s hs
  induction hs with
  | init h0 => exact h.init _ h0
  | step _ n ih => exact h.next _ _ ih n
```

## 7b.2 Every true invariant has an inductive strengthening

The converse is false. Here is a sale that sells in lots of 10:

```lean
-- a sale that sells in lots of 10
def lots : System Nat where
  init := fun sold => sold = 0
  next := fun sold sold' => sold' = sold + 10

-- true, but not inductive: 95 is a counterexample to induction
theorem not_inductive : ¬ lots.Inductive (fun sold => sold ≠ 105) :=
  fun h => h.next 95 105 (by decide) rfl rfl
```

The sale can never reach 105. Yet the proof attempt fails, because the step from 95 to 105 is allowed and nothing in "sold ≠ 105" rules out 95. The state 95 is a *counterexample to induction*. It is not a bug, since it is unreachable. It is a request for information: *why* can the system not be in this state?

The answer is a stronger statement that is inductive:

```lean
theorem lots_inductive : lots.Inductive (fun sold => sold % 10 = 0) where
  init := by intro s h; simp only [lots] at h; omega
  next := by intro s s' h n; simp only [lots] at n; omega

theorem never_105 : lots.Invariant (fun sold => sold ≠ 105) :=
  (invariant_iff_strengthening _ _).mpr ⟨_, lots_inductive, by intro s h; omega⟩
```

Does such a strengthening always exist? Yes:

```lean
theorem invariant_iff_strengthening {σ : Type} (M : System σ) (P : σ → Prop) :
    M.Invariant P ↔ ∃ I, M.Inductive I ∧ ∀ s, I s → P s := by
  constructor
  · intro h
    exact ⟨M.Reach, ⟨fun _ => .init, fun _ _ hs n => .step hs n⟩, h⟩
  · intro ⟨I, hI, hIP⟩ s hs
    exact hIP s (hI.invariant s hs)
```

The proof picks the strongest candidate, "is reachable", which is always inductive. So the method is *complete*: if a property is true, an inductive proof exists. What the theorem does not give is a *useful* strengthening. Finding a simple one is the creative part, and it is undecidable in general (7b.7).

In practice, sort every failed proof with one question: **is the counterexample state reachable?** If it is, you have an exploit. If it is not, you have found a fact about the protocol that somebody relies on and nobody wrote down.

## 7b.3 Safety and liveness

An invariant talks about single states. More generally, a property can talk about whole infinite executions, or *traces*. All such properties are built from two kinds:

- **Safety:** nothing bad happens. A violation can be seen after finitely many steps, and nothing later repairs it.
- **Liveness:** something good eventually happens. No finite history violates it, because there is always still hope.

```lean
abbrev Trace (σ : Type) := Nat → σ

def Agree {σ : Type} (n : Nat) (t u : Trace σ) : Prop := ∀ i, i < n → t i = u i

-- a violation is visible after finitely many steps, and nothing later repairs it
def Safety {σ : Type} (P : Trace σ → Prop) : Prop :=
  ∀ t, ¬ P t → ∃ n, ∀ u, Agree n t u → ¬ P u

-- every finite history can still be continued into a good trace
def Liveness {σ : Type} (P : Trace σ → Prop) : Prop :=
  ∀ t n, ∃ u, Agree n t u ∧ P u

def Always {σ : Type} (p : σ → Prop) : Trace σ → Prop := fun t => ∀ i, p (t i)
def Eventually {σ : Type} (p : σ → Prop) : Trace σ → Prop := fun t => ∃ i, p (t i)

theorem always_safety {σ : Type} (p : σ → Prop) : Safety (Always p) := by
  intro t ht
  obtain ⟨i, hi⟩ := Classical.not_forall.mp ht
  exact ⟨i + 1, fun u hu hall => hi (hu i (Nat.lt_succ_self i) ▸ hall i)⟩

theorem eventually_liveness {σ : Type} (p : σ → Prop) (w : σ) (hw : p w) :
    Liveness (Eventually p) := by
  intro t n
  refine ⟨fun i => if i < n then t i else w, ?_, n, by simpa using hw⟩
  intro i hi
  simp [hi]
```

```lean
theorem eventually_not_safety {σ : Type} (p : σ → Prop) (good bad : σ)
    (hg : p good) (hb : ¬ p bad) : ¬ Safety (Eventually p) := by
  intro h
  obtain ⟨n, hn⟩ := h (fun _ => bad) (fun ⟨_, hi⟩ => hb hi)
  obtain ⟨u, hu, hp⟩ := eventually_liveness p good hg (fun _ => bad) n
  exact hn u hu hp
```

| Property | Kind |
| --- | --- |
| The vault is always solvent | safety |
| Only the owner ever changes the fee | safety |
| A withdrawal is paid within 7 days | safety: on day 8 the violation is visible |
| A withdrawal is eventually paid | liveness |
| The auction eventually settles | liveness |

The third row is a practical lesson: **a deadline turns liveness into safety.** Prefer the deadline version. It can be tested, monitored, and proved with an invariant.

The distinction is exhaustive. Alpern and Schneider proved in 1985 that every property is the conjunction of a safety property and a liveness property [Certain: ["Defining Liveness"](https://ecommons.cornell.edu/entities/publication/2ed32f4f-cc5c-413b-ba16-5498641f1939)]. In Lean it takes three short proofs. The safety part is the *closure* of `P`: the traces that never commit an error you could observe.

```lean
-- Alpern and Schneider: every property is a safety property and a liveness property
def Closure {σ : Type} (P : Trace σ → Prop) : Trace σ → Prop :=
  fun t => ∀ n, ∃ u, Agree n t u ∧ P u

theorem closure_safety {σ : Type} (P : Trace σ → Prop) : Safety (Closure P) := by
  intro t ht
  obtain ⟨n, hn⟩ := Classical.not_forall.mp ht
  refine ⟨n, fun u hu hc => hn ?_⟩
  obtain ⟨v, hv, hP⟩ := hc n
  exact ⟨v, fun i hi => (hu i hi).trans (hv i hi), hP⟩

theorem rest_liveness {σ : Type} (P : Trace σ → Prop) :
    Liveness (fun t => P t ∨ ¬ Closure P t) := by
  intro t n
  by_cases h : ∃ u, Agree n t u ∧ P u
  · obtain ⟨u, hu, hP⟩ := h
    exact ⟨u, hu, .inl hP⟩
  · exact ⟨t, fun _ _ => rfl, .inr (fun hc => h (hc n))⟩

theorem decomposition {σ : Type} (P : Trace σ → Prop) (t : Trace σ) :
    P t ↔ Closure P t ∧ (P t ∨ ¬ Closure P t) := by
  constructor
  · exact fun h => ⟨fun _ => ⟨t, fun _ _ => rfl, h⟩, .inl h⟩
  · rintro ⟨hc, h | h⟩
    · exact h
    · exact absurd hc h
```

**Why it matters which kind you have.** A fuzzer or a finite test can refute a safety property and can never refute a liveness property, since every finite run could still be continued. Invariant proofs establish safety. Liveness needs a decreasing measure, as in [04b.7](./04b-program-logic.md#4b7-termination-partial-correctness-is-not-enough), *and* an assumption that someone keeps sending transactions.

## 7b.4 Frozen funds: safe, and useless

Frozen funds are the liveness failure that costs money. In November 2017 an outsider took ownership of the shared Parity wallet library and destroyed it, and with it the only code that could move the wallets' ether. Reports put the frozen amount at more than 500,000 ETH [Likely: press figures differ; the mechanism is in [Parity's post-mortem](https://medium.com/paritytech/a-postmortem-on-the-parity-multi-sig-library-self-destruct-63daca3a4cf7)]. No balance was wrong. An invariant that only compares balances would have held throughout.

The property that failed is not quite "eventually withdrawn", because a user may choose not to withdraw. It is: **from every reachable state, a way out exists.**

```lean
inductive System.Steps {σ : Type} (M : System σ) : σ → σ → Prop where
  | refl {s} : M.Steps s s
  | tail {s t u} (h : M.Steps s t) (n : M.next t u) : M.Steps s u

-- from every reachable state, a good state can still be reached
def System.CanAlways {σ : Type} (M : System σ) (p : σ → Prop) : Prop :=
  ∀ s, M.Reach s → ∃ s', M.Steps s s' ∧ p s'
```

Here is a vault that an owner can pause and nobody can unpause (the model leaves out who calls):

```lean
structure Safe where
  bal    : Nat
  cash   : Nat
  paused : Bool

inductive SafeStep : Safe → Safe → Prop where
  | deposit {s} (n : Nat) (h : s.paused = false) :
      SafeStep s { s with bal := s.bal + n, cash := s.cash + n }
  | withdraw {s} (n : Nat) (h : s.paused = false) (hn : n ≤ s.bal) :
      SafeStep s { s with bal := s.bal - n, cash := s.cash - n }
  | pause {s} : SafeStep s { s with paused := true }

def pausable : System Safe where
  init := fun s => s.bal = 0 ∧ s.cash = 0 ∧ s.paused = false
  next := SafeStep

theorem pausable_solvent : pausable.Invariant (fun s => s.bal = s.cash) := by
  apply System.Inductive.invariant
  constructor
  · intro s ⟨hb, hc, _⟩; omega
  · intro s s' h n
    cases n <;> simp_all
```

It is solvent in every reachable state, and the proof is a few lines. It also has this property:

```lean
theorem paused_stuck {s s' : Safe} (h : pausable.Steps s s') (hp : s.paused = true) :
    s'.paused = true ∧ s'.bal = s.bal := by
  induction h with
  | refl => exact ⟨hp, rfl⟩
  | tail _ n ih =>
    cases n with
    | deposit n h => simp [ih.1] at h
    | withdraw n h => simp [ih.1] at h
    | pause => exact ⟨rfl, ih.2⟩

theorem funds_can_freeze : ¬ pausable.CanAlways (fun s => s.bal = 0) := by
  intro h
  have r0 : pausable.Reach ⟨0, 0, false⟩ := .init ⟨rfl, rfl, rfl⟩
  have r1 : pausable.Reach ⟨5, 5, false⟩ := .step r0 (.deposit 5 rfl)
  have r2 : pausable.Reach ⟨5, 5, true⟩ := .step r1 .pause
  obtain ⟨s', hs, hz⟩ := h _ r2
  have := (paused_stuck hs rfl).2
  simp_all
```

The proof of `funds_can_freeze` is a PoC: deposit 5, then pause. From then on, `paused_stuck` shows that the balance never changes again.

An audit should state an exit property for every asset a protocol holds, and ask *who* can block the exit: the owner, a paused oracle, a blacklisting token, a full withdrawal queue. Adding `unpause` would make `CanAlways` true here, but only with the owner's cooperation. If the claim must hold *without* the owner, leave the owner's steps out of `Steps`. Exercise 7b.5 builds a real exit.

## 7b.5 Refinement

A specification can itself be a system: small, obviously right, and too simple to deploy. An implementation *refines* it if every step it takes corresponds to a step of the specification, or to no step at all.

```lean
structure Simulation {σ α : Type} (C : System σ) (A : System α) (R : σ → α → Prop) : Prop where
  init : ∀ c, C.init c → ∃ a, A.init a ∧ R c a
  next : ∀ c c' a, R c a → C.next c c' → ∃ a', (A.next a a' ∨ a' = a) ∧ R c' a'
```

`R c a` says that the concrete state `c` represents the abstract state `a`. The two obligations are drawn like this:

```text
abstract      a  ───────▶  a'      (one step, or a' = a)
              │ R          │ R
concrete      c  ───────▶  c'      (one step of the implementation)
```

If every square can be completed, whole executions correspond, and what you proved about the specification carries over:

```lean
theorem Simulation.reach {σ α : Type} {C : System σ} {A : System α} {R : σ → α → Prop}
    (h : Simulation C A R) {c : σ} (hc : C.Reach c) : ∃ a, A.Reach a ∧ R c a := by
  induction hc with
  | init h0 =>
    obtain ⟨a, ha, hR⟩ := h.init _ h0
    exact ⟨a, .init ha, hR⟩
  | step _ n ih =>
    obtain ⟨a, ha, hR⟩ := ih
    obtain ⟨a', hs, hR'⟩ := h.next _ _ _ hR n
    cases hs with
    | inl hn => exact ⟨a', .step ha hn, hR'⟩
    | inr he => exact ⟨a', he ▸ ha, hR'⟩

theorem Simulation.transfer {σ α : Type} {C : System σ} {A : System α} {R : σ → α → Prop}
    (h : Simulation C A R) {I : α → Prop} {J : σ → Prop} (hI : A.Invariant I)
    (hJ : ∀ c a, R c a → I a → J c) : C.Invariant J := by
  intro c hc
  obtain ⟨a, ha, hR⟩ := h.reach hc
  exact hJ c a hR (hI a ha)
```

An example. The specification is one capped number. The implementation keeps two running totals, and has a housekeeping function that the specification does not know:

```lean
-- specification: one number, capped at 1000
inductive SpecStep : Nat → Nat → Prop where
  | deposit {b} (n : Nat) (h : b + n ≤ 1000) : SpecStep b (b + n)
  | withdraw {b} (n : Nat) (h : n ≤ b) : SpecStep b (b - n)

def spec : System Nat := { init := fun b => b = 0, next := SpecStep }

-- implementation: two running totals, plus a housekeeping call
structure Totals where
  inn : Nat
  out : Nat

inductive ImplStep : Totals → Totals → Prop where
  | deposit {t} (n : Nat) (h : t.inn - t.out + n ≤ 1000) : ImplStep t { t with inn := t.inn + n }
  | withdraw {t} (n : Nat) (h : n ≤ t.inn - t.out) : ImplStep t { t with out := t.out + n }
  | compact {t} : ImplStep t { inn := t.inn - t.out, out := 0 }

def impl : System Totals := { init := fun t => t.inn = 0 ∧ t.out = 0, next := ImplStep }

def Rel (t : Totals) (b : Nat) : Prop := t.inn = b + t.out

theorem impl_refines_spec : Simulation impl spec Rel where
  init := fun t ⟨hi, ho⟩ => ⟨0, rfl, by simp [Rel, hi, ho]⟩
  next := by
    intro t t' b hR hn
    simp only [Rel] at hR
    cases hn with
    | deposit n h => exact ⟨b + n, .inl (.deposit n (by omega)), by simp only [Rel]; omega⟩
    | withdraw n h => exact ⟨b - n, .inl (.withdraw n (by omega)), by simp only [Rel]; omega⟩
    | compact => exact ⟨b, .inr rfl, by simp only [Rel]; omega⟩
```

```lean
theorem spec_capped : spec.Invariant (fun b => b ≤ 1000) := by
  apply System.Inductive.invariant
  constructor
  · intro b h; simp only [spec] at h; omega
  · intro b b' h n
    cases n <;> omega

-- proved for one number, inherited by the implementation
theorem impl_capped : impl.Invariant (fun t => t.inn - t.out ≤ 1000) :=
  impl_refines_spec.transfer spec_capped (by intro t b hR hb; simp only [Rel] at hR; omega)
```

`compact` changes storage and corresponds to *no* abstract step (`.inr rfl`). It is a *stuttering* step, and the theorem says that users cannot notice it. That is the right claim for storage packing, lazy accrual, or a gas optimization.

Refinement is the theory behind most of [Module 09](./09-real-ecosystem.md). A compiler-correctness theorem says that bytecode refines Yul. A bytecode-level proof says that the deployed code refines a specification. Because simulations compose (exercise 7b.6), the layers can be proved separately and stacked. It also shows how the chain breaks: in the Curve/Vyper incident, one layer was not a refinement of the layer above.

Note the direction. This simulation says that the implementation does nothing the specification forbids. It does not say that the implementation can do everything the specification allows. A bricked contract refines every specification, and 7b.4 is the missing half.

## 7b.6 Hyperproperties: comparing runs

Some security properties cannot be judged from one execution, however long. "Splitting a trade does not save fees" compares two different ways to trade. "The borrow limit does not depend on the spot price" compares two worlds. These are *hyperproperties*, statements about sets of traces [Likely: the term is due to Clarkson and Schneider].

```lean
def feeDown (a : Nat) : Nat := a * 30 / 10000
def feeUp   (a : Nat) : Nat := (a * 30 + 9999) / 10000

-- splitting a trade never costs more when fees round down, and can cost less
theorem feeDown_split (a b : Nat) : feeDown a + feeDown b ≤ feeDown (a + b) := by
  unfold feeDown; omega
theorem feeDown_evasion : ∃ a b, feeDown a + feeDown b = 0 ∧ feeDown (a + b) = 1 :=
  ⟨333, 333, by decide⟩
-- rounding up removes the incentive
theorem feeUp_split (a b : Nat) : feeUp (a + b) ≤ feeUp a + feeUp b := by
  unfold feeUp; omega
```

No single trade of 333 tokens is wrong. The finding exists only in the comparison with one trade of 666. The practical consequence: an invariant test that checks each state on its own cannot find this, and neither can a proof about single calls. You have to *write* the comparison.

The second family is *non-interference*: something the attacker controls must not influence something that matters.

```lean
structure Market where
  spot : Nat      -- anyone can move this within one transaction
  twap : Nat      -- an average over past blocks

-- two states an attacker can choose between: same history, different spot price
def SameHistory (m m' : Market) : Prop := m.twap = m'.twap

def NonInterfering (limit : Market → Nat) : Prop :=
  ∀ m m', SameHistory m m' → limit m = limit m'

def spotLimit (collateral : Nat) (m : Market) : Nat := collateral * m.spot / 2
def twapLimit (collateral : Nat) (m : Market) : Nat := collateral * m.twap / 2

theorem twap_noninterfering (c : Nat) : NonInterfering (twapLimit c) := by
  intro m m' h
  simp only [SameHistory] at h
  simp [twapLimit, h]

theorem spot_interferes : ¬ NonInterfering (spotLimit 100) := by
  intro h
  have := h ⟨1, 1⟩ ⟨50, 1⟩ rfl
  simp [spotLimit] at this
```

`spot_interferes` is price-oracle manipulation as a one-line property: two states with the same history and different limits. The recipe is general. Decide what an attacker can change within a transaction, call two states equivalent if they differ only in that, and ask whether the critical value is the same in both.

| Property | Runs compared |
| --- | --- |
| Solvency, access control | 1 |
| Splitting or batching gives no advantage | 2 |
| Monotonicity: a larger deposit never yields fewer shares | 2 |
| The oracle cannot be moved by the caller | 2 |
| Order independence: swapping two users' calls changes nothing | 2 |

With a tool that only handles single runs, you can still verify these: write a harness that runs the function twice on separate states and compares the results. This is called *self-composition*.

## 7b.7 What no tool can do

Can a program decide, for every contract, whether it is safe? No, and the argument fits into a few lines. Suppose `analyse c x` always answers correctly whether program `c` halts on input `x`. If the language is rich enough to run the analyser and then do the opposite, there is a program `d` that halts on `c` exactly when `analyse c c` says "no". Ask about `d` on itself:

```lean
-- `analyse c x` claims to decide `halts c x`. If the language can run the analyser on a
-- program's own code and then do the opposite, the claim is false.
theorem no_perfect_analyser {Code : Type} (halts : Code → Code → Prop)
    (analyse : Code → Code → Bool)
    (contrary : ∃ d, ∀ c, halts d c ↔ analyse c c = false) :
    ¬ ∀ c x, analyse c x = true ↔ halts c x := by
  intro h
  obtain ⟨d, hd⟩ := contrary
  have h1 := h d d
  have h2 := hd d
  cases ha : analyse d d <;> simp_all
```

Rice's theorem extends this from halting to every non-trivial question about what a program computes. A gas limit makes each single EVM call decidable in principle, but the number of cases is far out of reach, and call sequences have no bound.

So every tool gives something up. There are three things you might want, and no tool has all of them for every program:

- **Soundness:** if it says "safe", it is safe.
- **Completeness:** if it is safe, the tool says so. In other words, no false alarms.
- **Automation:** it always answers, without help.

| Method | "No bug found" means | A reported bug is | Gives up |
| --- | --- | --- | --- |
| Fuzzing | nothing was found in this run | real, for the harness | soundness |
| Symbolic execution, bounded model checking | none within the bound | real, for the model | soundness beyond the bound |
| Static analysis by pattern | nothing certain | possibly false | usually both |
| Abstract interpretation | none of this kind exist | possibly false | completeness |
| SMT-based verifiers | the specification holds, given the invariants and the tool's modeling | possibly an unreachable state | automation: invariants, timeouts |
| Interactive proof (Lean) | the theorem holds for the model | found by hand, then proved | automation |

("Sound" is used here in the verifier's sense. Bug-finding papers sometimes use the word the other way round, for "reports only real bugs". Check which is meant.) The next two sections build a toy version of the second and the fourth row.

## 7b.8 Bounded model checking

Explore every sequence of at most `k` calls, and check each state. Here two calls are available: add 3, or double.

```lean
def moves (s : Nat) : List Nat := [s + 3, s * 2]

def explore : Nat → List Nat → List Nat
  | 0,     frontier => frontier
  | k + 1, frontier => frontier ++ explore k (frontier.flatMap moves)

def safeUpTo (k : Nat) : Bool := (explore k [1]).all (· ≤ 30)

#eval safeUpTo 3      -- true
#eval safeUpTo 4      -- false
#eval (explore 4 [1]).find? (· > 30)   -- some 32
```

At depth 3 everything is safe. At depth 4 the state 32 breaks the cap of 30. Nothing about the result at depth 3 hints at that. So "verified up to 3 calls" is a precise and honest claim, and a report must keep the bound in the sentence.

The strength is on the other side: a counterexample comes with a complete call sequence, and no invariant had to be invented. Run a bounded check *before* attempting a proof.

## 7b.9 Abstract interpretation: sound, and sometimes wrong

Instead of values, compute with *ranges* that are guaranteed to contain the values. One run then covers all inputs.

```lean
structure Itv where
  lo : Nat
  hi : Nat
  deriving Repr

def Itv.Has (i : Itv) (x : Nat) : Prop := i.lo ≤ x ∧ x ≤ i.hi
def Itv.add (i j : Itv) : Itv := ⟨i.lo + j.lo, i.hi + j.hi⟩
def Itv.sub (i j : Itv) : Itv := ⟨i.lo - j.hi, i.hi - j.lo⟩

theorem Itv.add_sound {i j : Itv} {x y : Nat} (hx : i.Has x) (hy : j.Has y) :
    (i.add j).Has (x + y) := by
  simp only [Has, add] at *; omega

theorem Itv.sub_sound {i j : Itv} {x y : Nat} (hx : i.Has x) (hy : j.Has y) :
    (i.sub j).Has (x - y) := by
  simp only [Has, sub] at *; omega
```

The two theorems are the soundness of the analysis: whatever the actual values are, the result lies in the computed range. If the range for `a + b` stays below 2^256, overflow is *proved* impossible.

The price is precision:

```lean
-- the analysis cannot see that both operands are the same variable
#eval Itv.sub ⟨0, 10⟩ ⟨0, 10⟩     -- { lo := 0, hi := 10 }
example (x : Nat) : x - x = 0 := Nat.sub_self x
```

`x - x` is always 0, but the analysis forgets that both operands are the same variable, and reports the range 0 to 10. That is a false alarm. It is not a mistake in the tool; it is what the tool gave up in order to be sound and automatic. When you triage static-analysis output, the question to ask is which *relation* between variables the abstraction lost.

## 7b.10 Environments: an invariant must survive other people

A contract does not run alone. Between two of its own calls, other parties act: they send it tokens, move prices, change allowances. Model them as a second step relation. The invariant must then survive both. For the environment's steps, that requirement is called *stability*.

```lean
structure Holdings where
  recorded : Nat      -- what the contract's own books say
  actual   : Nat      -- token.balanceOf(address(this))

inductive Ours : Holdings → Holdings → Prop where
  | deposit {h} (n : Nat) : Ours h { recorded := h.recorded + n, actual := h.actual + n }

inductive Env : Holdings → Holdings → Prop where
  | donate {h} (n : Nat) : Env h { h with actual := h.actual + n }

def withEnv {σ : Type} (init : σ → Prop) (ours env : σ → σ → Prop) : System σ where
  init := init
  next := fun s s' => ours s s' ∨ env s s'

theorem invariant_with_env {σ : Type} {init : σ → Prop} {ours env : σ → σ → Prop} {I : σ → Prop}
    (h0 : ∀ s, init s → I s) (hours : ∀ s s', I s → ours s s' → I s')
    (stable : ∀ s s', I s → env s s' → I s') : (withEnv init ours env).Invariant I := by
  apply System.Inductive.invariant
  exact ⟨h0, fun s s' hI n => n.elim (hours s s' hI) (stable s s' hI)⟩
```

Anyone can send tokens to any address. So of the following two invariants, only one is real:

```lean
def opened (h : Holdings) : Prop := h.recorded = 0 ∧ h.actual = 0

theorem covered : (withEnv opened Ours Env).Invariant (fun h => h.recorded ≤ h.actual) := by
  apply invariant_with_env
  · intro s ⟨h1, h2⟩; omega
  · intro s s' h n; cases n; simp only; omega
  · intro s s' h n; cases n; simp only; omega

theorem equality_breaks :
    ¬ (withEnv opened Ours Env).Invariant (fun h => h.recorded = h.actual) := by
  intro h
  have := h ⟨0, 1⟩ (.step (.init (s := ⟨0, 0⟩) ⟨rfl, rfl⟩) (.inr (.donate 1)))
  simp at this
```

`recorded = actual` is preserved by every function of the contract. It is a true theorem about the contract alone, and one donation breaks it. This is why strict balance equalities in a contract are dangerous, and why static analyzers warn about them [Certain: [Trail of Bits](https://blog.trailofbits.com/2019/07/03/avoiding-smart-contract-gridlock-with-slither)]. It is also the first step of the inflation attack in [06.5](./06-overflow-and-rounding.md#65-the-inflation-attack-formally).

The general method is called *rely/guarantee*. State what you *rely* on (others can only increase `actual`), state what you *guarantee* (we never increase `recorded` alone), and prove your invariant under both. For two protocols that call each other, each one's guarantee must imply the other's reliance.

## 7b.11 Testing a specification

A proof shows that the code meets the specification. What shows that the specification is any good? You can test it, much as you would test a test suite: break the code on purpose and see whether the specification notices.

```lean
abbrev Pair := Nat × Nat      -- (sender's balance, recipient's balance)

def Conserves (f : Pair → Nat → Pair) : Prop :=
  ∀ p n, n ≤ p.1 → (f p n).1 + (f p n).2 = p.1 + p.2

def Moves (f : Pair → Nat → Pair) : Prop :=
  ∀ p n, n ≤ p.1 → (f p n).1 + n = p.1 ∧ (f p n).2 = p.2 + n

def send      (p : Pair) (n : Nat) : Pair := (p.1 - n, p.2 + n)
def sendNoop  (p : Pair) (_ : Nat) : Pair := p
def sendTwice (p : Pair) (n : Nat) : Pair := (p.1 - n, p.2 + 2 * n)

theorem send_moves : Moves send := fun _ _ h => ⟨Nat.sub_add_cancel h, rfl⟩

-- conservation kills one mutant and lets the other live
theorem twice_killed : ¬ Conserves sendTwice := by
  intro h; have := h (1, 0) 1 (by decide); simp [sendTwice] at this
theorem noop_survives : Conserves sendNoop := fun _ _ _ => rfl
-- the stronger specification kills it
theorem noop_killed : ¬ Moves sendNoop := by
  intro h; have := h (1, 0) 1 (by decide); simp [sendNoop] at this
```

"Total supply is conserved" catches the mutant that pays twice, and passes the mutant that does *nothing at all*. A transfer function that ignores its arguments conserves supply perfectly. `Moves` catches both.

The other failure is a theorem that is true for no reason:

```lean
-- a vacuous theorem: no `n` meets both hypotheses
theorem looks_strong (n bal : Nat) (h₁ : n > bal) (h₂ : n ≤ bal) : bal = 10 ^ 30 := by omega
```

The kernel accepts it, and `#print axioms` shows nothing unusual. No input satisfies both hypotheses, so it promises nothing.

Before you put a theorem into a report, check four things:

1. **Not vacuous.** Exhibit a concrete state that satisfies all hypotheses. Best is a small `example` that proves it.
2. **Not trivial.** The model with an empty function body, or one that always reverts, should *fail* the specification. If it passes, something is missing: the effect, or the success condition.
3. **Kills mutants.** Swap `≤` for `<`, drop a `require`, drop a write. A proof should break each time. A mutant that survives points to a missing property.
4. **Reads back.** Translate the Lean statement into English without looking at the original requirement, and compare.

## Exercises

The stubs are in [`Exercises/M07b.lean`](../Exercises/M07b.lean).

**7b.1 ★ Inductive invariants combine.** This is why you can build a large invariant from small ones. (Is the converse true? If `I ∧ J` is inductive, must `I` be?)

```lean
theorem Inductive.and {σ : Type} {M : System σ} {I J : σ → Prop}
    (hI : M.Inductive I) (hJ : M.Inductive J) : M.Inductive (fun s => I s ∧ J s) := sorry
```

**7b.2 ★★ Find the strengthening.** The property is true and not inductive. Find the counterexample to induction, then the relation that rules it out.

```lean
structure Coin where
  supply : Nat
  minted : Nat
  burned : Nat
inductive CoinStep : Coin → Coin → Prop where
  | mint {c} (n : Nat) : CoinStep c { c with supply := c.supply + n, minted := c.minted + n }
  | burn {c} (n : Nat) (h : n ≤ c.supply) :
      CoinStep c { c with supply := c.supply - n, burned := c.burned + n }
def coin : System Coin where
  init := fun c => c.supply = 0 ∧ c.minted = 0 ∧ c.burned = 0
  next := CoinStep
theorem burned_le_minted : coin.Invariant (fun c => c.burned ≤ c.minted) := sorry
```

**7b.3 ★★ Safety properties combine.**

```lean
theorem Safety.and {σ : Type} {P Q : Trace σ → Prop} (hP : Safety P) (hQ : Safety Q) :
    Safety (fun t => P t ∧ Q t) := sorry
```

**7b.4 ★★ Only the trivial property is both.**

```lean
theorem safety_and_liveness {σ : Type} {P : Trace σ → Prop} (hs : Safety P) (hl : Liveness P) :
    ∀ t, P t := sorry
```

**7b.5 ★★★ An exit nobody can close.** `withExit` adds an emergency exit that works even when paused. Prove that funds can always leave, and that solvency survives the new function.

```lean
inductive ExitStep : Safe → Safe → Prop where
  | base {s s'} (h : SafeStep s s') : ExitStep s s'
  | exitAll {s} : ExitStep s { s with bal := 0, cash := s.cash - s.bal }
def withExit : System Safe := { pausable with next := ExitStep }
theorem always_exit : withExit.CanAlways (fun s => s.bal = 0) := sorry
theorem withExit_solvent : withExit.Invariant (fun s => s.bal = s.cash) := sorry
```

**7b.6 ★★ Refinement composes.** This is the theorem behind stacking a source-level proof on a compiler proof.

```lean
theorem Simulation.trans {σ α β : Type} {C : System σ} {B : System α} {A : System β}
    {R : σ → α → Prop} {S : α → β → Prop} (h₁ : Simulation C B R) (h₂ : Simulation B A S) :
    Simulation C A (fun c a => ∃ b, R c b ∧ S b a) := sorry
```

**7b.7 ★★ A sound rule for multiplication.** Then find intervals for which `mulItv` is less precise than the truth.

```lean
def mulItv (i j : Itv) : Itv := ⟨i.lo * j.lo, i.hi * j.hi⟩
theorem mulItv_sound {i j : Itv} {x y : Nat} (hx : i.Has x) (hy : j.Has y) :
    (mulItv i j).Has (x * y) := sorry
```

**7b.8 ★★★ Splitting a deposit never wins shares.** A hyperproperty with a variable divisor. Useful lemmas: `Nat.le_div_iff_mul_le`, `Nat.add_mul`, `Nat.div_mul_le_self`.

```lean
def sharesFor (assets totalShares totalAssets : Nat) : Nat := assets * totalShares / totalAssets
theorem split_deposit (a b S A : Nat) (hA : 0 < A) :
    sharesFor a S A + sharesFor b S A ≤ sharesFor (a + b) S A := sorry
```

## Reading

- Leslie Lamport, *Specifying Systems*: transition systems, safety, liveness and refinement in TLA+.
- Bowen Alpern and Fred B. Schneider, ["Defining Liveness"](https://ecommons.cornell.edu/entities/publication/2ed32f4f-cc5c-413b-ba16-5498641f1939) (1985).
- Michael R. Clarkson and Fred B. Schneider, "Hyperproperties" (2010).
- *Software Foundations*, volumes 1 and 2: program logic from first principles, in Rocq (formerly Coq). The ideas transfer directly to Lean.

## Audit lens

- **Classify before you verify.** For each property, write down: safety or liveness, one run or two, and what the environment may do. Many disappointing verification projects proved the easy kind and shipped with the other kind open.
- **Ask for the exit.** For every asset: from every reachable state, who can get it out, and whose cooperation is needed?
- **Keep the bound in the sentence.** "No violation within 4 transactions, 3 users and 128-bit amounts" is an honest result. "Verified" is not a summary of it.
- **Mutate the model.** If deleting a `require` does not break a proof, either that check is redundant or your specification has a hole. Both are worth reporting.

---

Previous: [07 · Traces and reentrancy](./07-traces-and-reentrancy.md) · Next: [08 · Real incidents, formally](./08-real-incidents.md)
