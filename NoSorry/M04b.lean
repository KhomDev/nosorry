/-
Module 4b: Program logic. Text: course/04b-program-logic.md.
-/
import Std.WP

namespace NoSorry.M04b

/-! ## 4b.1 Hoare triples -/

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

-- a contract that always reverts meets every partial specification
def bricked {σ : Type} : Cmd σ := fun _ => .error "disabled"

theorem bricked_meets_everything {σ : Type} (P Q : σ → Prop) : Triple P bricked Q := by
  intro s s' _ h
  simp [bricked] at h

/-! ## 4b.2 Commands and their proof rules -/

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

end Rules

/-! ## 4b.3 Weakest preconditions -/

section WP
variable {σ : Type} {P Q : σ → Prop}

-- "if c succeeds from s, Q holds": the weakest liberal precondition
def wlp (c : Cmd σ) (Q : σ → Prop) : σ → Prop := fun s => ∀ s', c s = .ok s' → Q s'

-- "c succeeds from s, and Q holds": the weakest precondition
def wp (c : Cmd σ) (Q : σ → Prop) : σ → Prop := fun s => ∃ s', c s = .ok s' ∧ Q s'

theorem triple_iff_wlp (c : Cmd σ) : Triple P c Q ↔ ∀ s, P s → wlp c Q s :=
  ⟨fun h s hP s' hc => h s s' hP hc, fun h s s' hP hc => h s hP s' hc⟩

theorem total_iff_wp (c : Cmd σ) : Total P c Q ↔ ∀ s, P s → wp c Q s := Iff.rfl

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

@[simp] theorem wp_update (f : σ → σ) (s : σ) : wp (update f) Q s ↔ Q (f s) := by
  simp [wp, update]

@[simp] theorem wp_seq (c₁ c₂ : Cmd σ) (s : σ) :
    wp (c₁ ;; c₂) Q s ↔ wp c₁ (wp c₂ Q) s := by
  cases h : c₁ s <;> simp [wp, seq, h]

end WP

/-! ## 4b.4 Worked example: the missing require, computed -/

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

-- and a state that violates it is the exploit
theorem withdrawTip_breaks : ¬ Triple Solvent (withdrawTip 10 1) Solvent := by
  intro h
  have := h ⟨100, 100⟩ ⟨89, 90⟩ (by simp [Solvent]) rfl
  simp [Solvent] at this

/-! ## 4b.5 A small language with real loops -/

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

def Hoare (P : Store → Prop) (c : Stmt) (Q : Store → Prop) : Prop :=
  ∀ s s', P s → Big c s s' → Q s'

/-! ## 4b.6 The loop rule -/

theorem Hoare.while {I : Store → Prop} {b : Store → Bool} {c : Stmt}
    (body : Hoare (fun s => I s ∧ b s = true) c I) :
    Hoare I (.while b c) (fun s => I s ∧ b s = false) := by
  intro s s' hI h
  generalize hw : Stmt.while b c = w at h
  induction h with
  | whileDone hb => cases hw; exact ⟨hI, hb⟩
  | whileStep hb h₁ _ _ ih₂ => cases hw; exact ih₂ (body _ _ ⟨hI, hb⟩ h₁) rfl
  | _ => cases hw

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

/-! ## 4b.7 Termination: partial correctness is not enough -/

theorem spin_proves_anything (P Q : Store → Prop) :
    Hoare P (.while (fun _ => true) .skip) Q := by
  refine Hoare.consequence (P := fun _ => True) (fun _ _ => trivial)
    (Hoare.while (I := fun _ => True) (fun _ _ _ _ => trivial)) ?_
  intro s ⟨_, h⟩
  cases h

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

/-! ## 4b.8 The frame rule -/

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

/-! ## 4b.9 Ghost state -/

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

/-! ## 4b.10 The same theory in Lean's standard library -/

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

end NoSorry.M04b
