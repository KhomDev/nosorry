/-
Module 4b solutions. Explained in course/solutions/04b-solutions.md.
-/
import NoSorry.M04b

namespace Solutions.M04b
open NoSorry.M04b

section
variable {σ : Type} {P Q Q' : σ → Prop} {c : Cmd σ}

-- 4b.1 ★ Two empty specifications
theorem triple_false : Triple (fun _ => False) c Q := fun _ _ h _ => h.elim
theorem triple_true : Triple P c (fun _ => True) := fun _ _ _ _ => trivial

-- 4b.2 ★ Postconditions combine
theorem triple_and (h₁ : Triple P c Q) (h₂ : Triple P c Q') :
    Triple P c (fun s => Q s ∧ Q' s) :=
  fun s s' hP hc => ⟨h₁ s s' hP hc, h₂ s s' hP hc⟩

-- 4b.3 ★★ Total is partial plus "does not revert"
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
end

-- 4b.4 ★★ Put the missing require back
def withdrawTipFixed (amt tip : Nat) : Cmd Vault :=
  require (fun v => v.owed + tip ≤ v.cash) "tip not covered" ;; withdrawTip amt tip
theorem withdrawTipFixed_solvent (amt tip : Nat) :
    Triple Solvent (withdrawTipFixed amt tip) Solvent := by
  rw [triple_iff_wlp]
  intro v _
  simp only [withdrawTipFixed, wlp_seq, wlp_require, withdrawTip_wlp, decide_eq_true_eq]
  omega

-- 4b.5 ★★★ Find the invariant: total = 1 + 2 + … + n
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

-- 4b.6 ★★ Unrolling a loop once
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

-- 4b.7 ★★★ The language is deterministic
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

-- 4b.8 ★★ Use the frame rule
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

end Solutions.M04b
