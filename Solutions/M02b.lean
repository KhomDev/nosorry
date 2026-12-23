/-
Module 2b solutions. Explained in course/solutions/02b-solutions.md.
-/
import NoSorry.M02b

namespace Solutions.M02b
open NoSorry.M02b

-- 2b.2 ★ Appending vectors
def Vec.append {α : Type} {n m : Nat} : Vec α n → Vec α m → Vec α (m + n) :=
  fun v w =>
    match v with
    | .nil       => w
    | .cons a as => .cons a (Vec.append as w)
#eval (Vec.append recipients amounts).toList     -- [7, 9, 100, 50]

-- 2b.3 ★★ Induction by hand
theorem succ_add' (a b : Nat) : (a + 1) + b = (a + b) + 1 :=
  Nat.rec (motive := fun k => (a + 1) + k = (a + k) + 1) rfl
    (fun _ ih => congrArg Nat.succ ih) b

-- 2b.4 ★ Transitivity of your own equality
theorem MyEq.trans {α : Type} {a b c : α} (h₁ : MyEq a b) (h₂ : MyEq b c) : MyEq a c :=
  h₂.subst (P := fun x => MyEq a x) h₁

-- 2b.5 ★ Your own existential
theorem myExists_iff {α : Type} (P : α → Prop) : MyExists P ↔ ∃ x, P x :=
  ⟨fun ⟨w, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, h⟩⟩

-- 2b.6 ★★ Completeness of an inductive predicate
theorem Owes.of_lt {a b : Nat} (h : a < b) : Owes a b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hab : a = b
    · exact .direct (by omega)
    · exact .via (ih (by omega)) (.direct rfl)

-- 2b.7 ★★★ A function on a quotient
theorem balanceOf_cons (e : Entry) (l : List Entry) (a : Nat) :
    balanceOf (e :: l) a = (if e.who = a then e.amt else 0) + balanceOf l a := by
  by_cases h : e.who = a <;> simp [balanceOf, h]
def Ledger.post (e : Entry) : Ledger → Ledger :=
  Quot.lift (fun l => Quot.mk sameLedger (e :: l)) (by
    intro l₁ l₂ h
    apply Quot.sound
    intro a
    rw [balanceOf_cons, balanceOf_cons, h a])
theorem Ledger.post_balance (e : Entry) (l : List Entry) (a : Nat) :
    (Ledger.post e (Quot.mk _ l)).balance a =
      (if e.who = a then e.amt else 0) + balanceOf l a :=
  balanceOf_cons e l a

-- 2b.8 ★ A verified checker
def allHealthy (l : List (Nat × Nat)) : Bool := l.all (fun p => p.2 * 10 ≤ p.1 * 8)
theorem allHealthy_iff (l : List (Nat × Nat)) :
    allHealthy l = true ↔ ∀ p ∈ l, p.2 * 10 ≤ p.1 * 8 := by
  simp [allHealthy]
example : ∀ p ∈ [(100, 80), (50, 10)], p.2 * 10 ≤ p.1 * 8 := (allHealthy_iff _).mp rfl

end Solutions.M02b
