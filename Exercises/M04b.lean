/-
Module 4b exercises. Replace every `sorry`. Solutions: Solutions/M04b.lean.
-/
import NoSorry.M04b

namespace Exercises.M04b
open NoSorry.M04b

section
variable {σ : Type} {P Q Q' : σ → Prop} {c : Cmd σ}

-- 4b.1 ★ Two empty specifications
theorem triple_false : Triple (fun _ => False) c Q := sorry
theorem triple_true : Triple P c (fun _ => True) := sorry

-- 4b.2 ★ Postconditions combine
theorem triple_and (h₁ : Triple P c Q) (h₂ : Triple P c Q') :
    Triple P c (fun s => Q s ∧ Q' s) := sorry

-- 4b.3 ★★ Total is partial plus "does not revert"
theorem wp_iff (s : σ) : wp c Q s ↔ wlp c Q s ∧ ∃ s', c s = .ok s' := sorry
end

-- 4b.4 ★★ Put the missing require back
def withdrawTipFixed (amt tip : Nat) : Cmd Vault := sorry
theorem withdrawTipFixed_solvent (amt tip : Nat) :
    Triple Solvent (withdrawTipFixed amt tip) Solvent := sorry

-- 4b.5 ★★★ Find the invariant: total = 1 + 2 + … + n
def gaussLoop : Stmt :=
  .while (fun s => s "i" < s "n")
    (.seq (.assign "i" (fun s => s "i" + 1))
          (.assign "total" (fun s => s "total" + s "i")))
theorem gaussLoop_spec :
    Hoare (fun s => s "i" = 0 ∧ s "total" = 0) gaussLoop
      (fun s => 2 * s "total" = s "n" * (s "n" + 1)) := sorry

-- 4b.6 ★★ Unrolling a loop once
theorem while_unroll (b : Store → Bool) (c : Stmt) (s s' : Store) :
    Big (.while b c) s s' ↔ Big (.ite b (.seq c (.while b c)) .skip) s s' := sorry

-- 4b.7 ★★★ The language is deterministic
theorem Big.det {c : Stmt} {s s₁ s₂ : Store} (h₁ : Big c s s₁) (h₂ : Big c s s₂) : s₁ = s₂ := sorry

-- 4b.8 ★★ Use the frame rule
def credit (a n : Nat) : Cmd Mem := update (fun m k => if k = a then m k + n else m k)
theorem credit_frame (a b n v : Nat) (hab : b ≠ a) :
    Triple (fun m => m a = 0 ∧ m b = v) (credit a n) (fun m => m a = n ∧ m b = v) := sorry

end Exercises.M04b
