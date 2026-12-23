# Solutions · 04b Program logic

Exercises: [04b · Program logic](../04b-program-logic.md#exercises) · Compiled solutions: [`Solutions/M04b.lean`](../../Solutions/M04b.lean)

Try each exercise for at least 20 minutes first. If your proof is different and Lean accepts it, it is right.

---

## 4b.1 ★ Two empty specifications

`triple_false` is a guarantee under an assumption that can never be met. In a report it looks like "safe, provided the caller holds more than the total supply". `triple_true` is a guarantee with no content: "after the call, the state is a valid state". Both are real theorems, and both turn up in real reports in longer words.

```lean
theorem triple_false : Triple (fun _ => False) c Q := fun _ _ h _ => h.elim
theorem triple_true : Triple P c (fun _ => True) := fun _ _ _ _ => trivial
```

## 4b.2 ★ Postconditions combine

The two triples talk about the same execution, so their conclusions can be joined. This is what allows one small lemma per property.

```lean
theorem triple_and (h₁ : Triple P c Q) (h₂ : Triple P c Q') :
    Triple P c (fun s => Q s ∧ Q' s) :=
  fun s s' hP hc => ⟨h₁ s s' hP hc, h₂ s s' hP hc⟩
```

## 4b.3 ★★ Total is partial plus "does not revert"

The step that needs care is the first one: `wlp` quantifies over *every* result, while `wp` gives one. Since `c` is a function, `c s` has only one value; `rw [hc] at ht` followed by `cases` uses exactly that. For a non-deterministic program the equivalence would fail.

```lean
theorem wp_iff (s : σ) : wp c Q s ↔ wlp c Q s ∧ ∃ s', c s = .ok s' := by
  constructor
  · intro ⟨s', hc, hQ⟩
    refine ⟨?_, s', hc⟩
    intro t ht
    rw [hc] at ht
    cases ht
    exact hQ
  · intro ⟨h, s', hc⟩
    exact ⟨s', hc, h s' hc⟩
```

## 4b.4 ★★ Put the missing require back

`withdrawTip_wlp` asks for `owed - amt ≤ cash - amt - tip`. Requiring `owed + tip ≤ cash` is enough: the vault must hold a surplus that covers the tip. Notice that `Solvent` is not used in the proof. The new check is stronger than the invariant.

A different fix takes the tip out of the user's withdrawal, so that `owed` and `cash` fall by the same amount. That one needs no extra check. It is usually the better design, because a vault that happens to hold no surplus would otherwise block every withdrawal.

```lean
def withdrawTipFixed (amt tip : Nat) : Cmd Vault :=
  require (fun v => v.owed + tip ≤ v.cash) "tip not covered" ;; withdrawTip amt tip
theorem withdrawTipFixed_solvent (amt tip : Nat) :
    Triple Solvent (withdrawTipFixed amt tip) Solvent := by
  rw [triple_iff_wlp]
  intro v _
  simp only [withdrawTipFixed, wlp_seq, wlp_require, withdrawTip_wlp, decide_eq_true_eq]
  omega
```

## 4b.5 ★★★ Find the invariant: total = 1 + 2 + … + n

The postcondition is `2 * total = n * (n + 1)`. Replacing `n` by `i` gives the invariant, plus `i ≤ n`. The step needs `2 * (total + (i + 1)) = (i + 1) * (i + 2)`. `omega` does not multiply variables, so `Nat.mul_add` and `Nat.add_mul` first expand the products until only `i * i` is left, which `omega` treats as one unknown.

```lean
def gaussLoop : Stmt :=
  .while (fun s => s "i" < s "n")
    (.seq (.assign "i" (fun s => s "i" + 1))
          (.assign "total" (fun s => s "total" + s "i")))
theorem gaussLoop_spec :
    Hoare (fun s => s "i" = 0 ∧ s "total" = 0) gaussLoop
      (fun s => 2 * s "total" = s "n" * (s "n" + 1)) := by
  refine Hoare.consequence (P := fun s => 2 * s "total" = s "i" * (s "i" + 1) ∧ s "i" ≤ s "n")
    ?_ (Hoare.while ?_) ?_
  · intro s ⟨hi, ht⟩
    simp [hi, ht]
  · refine Hoare.consequence ?_ (Hoare.seq Hoare.assign Hoare.assign) (fun _ h => h)
    intro s ⟨⟨ht, _⟩, hlt⟩
    simp only [decide_eq_true_eq] at hlt
    simp [Store.set, Nat.mul_add, Nat.add_mul] at ht ⊢
    omega
  · intro s ⟨⟨ht, hle⟩, hdone⟩
    have hin : s "i" = s "n" := by simp at hdone; omega
    rw [ht, hin]
```

## 4b.6 ★★ Unrolling a loop once

Each direction is an inversion: ask which rule produced the derivation, and rebuild it with the other form. A tool that unrolls `k` times and then *assumes* that the loop has ended covers only executions with at most `k` iterations. This equivalence justifies the unrolling, and says nothing about that final assumption.

```lean
theorem while_unroll (b : Store → Bool) (c : Stmt) (s s' : Store) :
    Big (.while b c) s s' ↔ Big (.ite b (.seq c (.while b c)) .skip) s s' := by
  constructor
  · intro h
    cases h with
    | whileDone hb => exact .iteFalse hb .skip
    | whileStep hb h₁ h₂ => exact .iteTrue hb (.seq h₁ h₂)
  · intro h
    cases h with
    | iteTrue hb h =>
      cases h with
      | seq h₁ h₂ => exact .whileStep hb h₁ h₂
    | iteFalse hb h => cases h; exact .whileDone hb
```

## 4b.7 ★★★ The language is deterministic

Induction on the first execution, inversion on the second. In each case the two derivations must have used the same rule; where they could differ, the conditions contradict each other. `generalizing s₂` matters: the induction hypothesis for the first part of a sequence must apply to whatever intermediate state the second execution passed through.

Determinism is not a formality here. Consensus requires that every node computes the same result, and a language construct with two possible outcomes would split the chain.

```lean
theorem Big.det {c : Stmt} {s s₁ s₂ : Store} (h₁ : Big c s s₁) (h₂ : Big c s s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | skip => cases h₂; rfl
  | assign => cases h₂; rfl
  | require _ => cases h₂; rfl
  | seq _ _ iha ihb =>
    cases h₂ with
    | seq a b => cases iha a; exact ihb b
  | iteTrue hb _ ih =>
    cases h₂ with
    | iteTrue _ h => exact ih h
    | iteFalse hb' _ => simp [hb] at hb'
  | iteFalse hb _ ih =>
    cases h₂ with
    | iteTrue hb' _ => simp [hb] at hb'
    | iteFalse _ h => exact ih h
  | whileDone hb =>
    cases h₂ with
    | whileDone _ => rfl
    | whileStep hb' _ _ => simp [hb] at hb'
  | whileStep hb _ _ iha ihb =>
    cases h₂ with
    | whileDone hb' => simp [hb] at hb'
    | whileStep _ a b => cases iha a; exact ihb b
```

## 4b.8 ★★ Use the frame rule

The footprint is the single slot `a`, and the frame depends on the single slot `b`. The four goals are: the triple for the footprint alone, "only `a` is written", "the frame reads only `b`", and disjointness, which is `hab`. Everything specific to `credit` is in the first two.

```lean
def credit (a n : Nat) : Cmd Mem := update (fun m k => if k = a then m k + n else m k)
theorem credit_frame (a b n v : Nat) (hab : b ≠ a) :
    Triple (fun m => m a = 0 ∧ m b = v) (credit a n) (fun m => m a = n ∧ m b = v) := by
  apply frame_rule (W := fun k => k = a) (D := fun k => k = b)
  · intro m m' h hc
    cases hc
    simp [h]
  · intro m m' hc k hk
    cases hc
    simp [hk]
  · intro m m' h hm
    exact (h b rfl) ▸ hm
  · intro k hk hka
    exact hab (hk.symm.trans hka)
```
