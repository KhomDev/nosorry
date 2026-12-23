/-
Module 1b solutions. Explained in course/solutions/01b-solutions.md.
-/
import NoSorry.M01b

namespace Solutions.M01b
open NoSorry.M01b

-- 1b.1 ★ Associativity of →
example (P Q R : Prop) : (P ∧ Q → R) ↔ (P → Q → R) :=
  ⟨fun h hp hq => h ⟨hp, hq⟩, fun h hpq => h hpq.1 hpq.2⟩

-- 1b.2 ★ Pattern matching
def spends : Call → Nat → Bool :=
  fun c cap =>
    match c with
    | .transfer _ amt => amt > cap
    | .approve _ amt  => amt > cap
    | .pause          => false
#eval spends (.transfer 1 10) 9     -- true
#eval spends (.approve 1 9) 9       -- false
#eval spends .pause 0               -- false

-- 1b.3 ★★ Well-founded recursion
def halvings (n : Nat) : Nat :=
  if h : n ≤ 1 then 0 else 1 + halvings (n / 2)
termination_by n
decreasing_by omega
#eval halvings 1024                 -- 10
example : halvings 8 = 3 := by simp [halvings]

-- 1b.4 ★★ A lawful instance for pairs
instance {α β : Type} [LawfulAsset α] [LawfulAsset β] : LawfulAsset (α × β) where
  zero_add  := fun a => by simp [Asset.add, Asset.zero, LawfulAsset.zero_add]
  add_comm  := fun a b => by
    simp only [Asset.add]
    rw [LawfulAsset.add_comm a.1, LawfulAsset.add_comm a.2]
  add_assoc := fun a b c => by simp [Asset.add, LawfulAsset.add_assoc]

-- 1b.5 ★★ Reasoning through do notation
theorem settle_ok {bal fee amt r : Nat} (h : settle bal fee amt = .ok r) :
    r + fee + amt = bal := by
  rw [settle_eq] at h
  obtain ⟨x, hx, h⟩ := bind_ok_iff.mp h
  obtain ⟨y, hy, h⟩ := bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  unfold checkedSub at hx hy
  split at hx <;> split at hy <;> simp_all
  omega

-- 1b.6 ★★ The leaky monad keeps the write
theorem payLeaky_state (amt s : Nat) : ((payLeaky amt).run.run s).2 = s + amt := by
  unfold payLeaky
  by_cases h : amt > 10 <;> simp [h] <;> rfl

-- 1b.7 ★★ Checked subtraction on U8
def subU8 (a b : U8) : Option U8 :=
  if b.val ≤ a.val then some ⟨a.val - b.val, by have := a.property; omega⟩ else none
theorem subU8_spec {a b c : U8} (h : subU8 a b = some c) : c.val + b.val = a.val := by
  unfold subU8 at h
  split at h
  next hle =>
    cases h
    exact Nat.sub_add_cancel hle
  next => cases h

-- 1b.8 ★ Your own notation
example (m : Nat → Nat) (k v w : Nat) : (m[k ↦ v][k ↦ w]) = m[k ↦ w] := by
  funext x
  storage

end Solutions.M01b
