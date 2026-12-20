/-
Module 5 · Specifications and invariants: an ERC-20
Every code block of course/05-erc20-invariants.md lives in this file and is compiled by CI.
-/
namespace NoSorry.M05

-- 5.2 The model

abbrev Address := Nat

structure Ctx where
  sender : Address

def setKey (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x = k then v else m x

structure Token where
  bal    : Address → Nat
  allow  : Address → Address → Nat
  supply : Nat

-- move `amt` from `src` to `dst`, reading `dst` AFTER the first write
def move (b : Address → Nat) (src dst : Address) (amt : Nat) : Address → Nat :=
  let b1 := setKey b src (b src - amt)
  setKey b1 dst (b1 dst + amt)

def transfer (s : Token) (ctx : Ctx) (dst : Address) (amt : Nat) : Except String Token :=
  if dst = 0 then .error "ERC20: transfer to the zero address"
  else if amt ≤ s.bal ctx.sender then .ok { s with bal := move s.bal ctx.sender dst amt }
  else .error "ERC20: transfer amount exceeds balance"

-- 5.3 Summing an infinite mapping

def sumOver : List Address → (Address → Nat) → Nat
  | [],      _ => 0
  | x :: xs, f => f x + sumOver xs f

-- how many times `a` appears in a list
def occ (a : Address) : List Address → Nat
  | []      => 0
  | x :: xs => (if x = a then 1 else 0) + occ a xs

-- "k at address a, 0 elsewhere"
def ind (a : Address) (k : Nat) : Address → Nat :=
  fun x => if x = a then k else 0

-- 5.4 The proof, in three lemmas

theorem move_pointwise (b : Address → Nat) (src dst : Address) (amt : Nat)
    (hle : amt ≤ b src) (x : Address) :
    move b src dst amt x + ind src amt x = b x + ind dst amt x := by
  unfold move ind
  by_cases h1 : x = dst <;> by_cases h2 : x = src
  · subst h1; subst h2; simp [setKey]; omega        -- self-transfer: x = src = dst
  · subst h1; simp [setKey, h2]                     -- x is the recipient
  · subst h2; simp [setKey, h1]; omega              -- x is the sender
  · simp [setKey, h1, h2]                           -- x is a bystander

theorem sumOver_shift (l : List Address) (f g d₁ d₂ : Address → Nat)
    (h : ∀ x, g x + d₁ x = f x + d₂ x) :
    sumOver l g + sumOver l d₁ = sumOver l f + sumOver l d₂ := by
  induction l with
  | nil => simp [sumOver]
  | cons x xs ih =>
    simp only [sumOver]
    have hx := h x
    omega

theorem sumOver_ind (l : List Address) (a : Address) (k : Nat) :
    sumOver l (ind a k) = occ a l * k := by
  induction l with
  | nil => simp [sumOver, occ]
  | cons x xs ih =>
    simp only [sumOver, occ, ih]
    by_cases h : x = a <;> simp [ind, h, Nat.add_mul]

theorem transfer_preserves_sum {s s' : Token} {ctx : Ctx} {dst : Address} {amt : Nat}
    (accts : List Address) (hocc : occ ctx.sender accts = occ dst accts)
    (h : transfer s ctx dst amt = .ok s') :
    sumOver accts s'.bal = sumOver accts s.bal := by
  unfold transfer at h
  split at h
  next => simp at h
  next =>
    split at h
    next hle =>
      simp at h
      subst h
      show sumOver accts (move s.bal ctx.sender dst amt) = sumOver accts s.bal
      have key := sumOver_shift accts s.bal (move s.bal ctx.sender dst amt)
        (ind ctx.sender amt) (ind dst amt) (move_pointwise s.bal ctx.sender dst amt hle)
      rw [sumOver_ind, sumOver_ind, hocc] at key
      omega
    next => simp at h

theorem transfer_supply {s s' : Token} {ctx : Ctx} {dst : Address} {amt : Nat}
    (h : transfer s ctx dst amt = .ok s') : s'.supply = s.supply := by
  unfold transfer at h
  split at h
  next => simp at h
  next =>
    split at h
    next => simp at h; subst h; rfl
    next => simp at h

def Inv (accts : List Address) (s : Token) : Prop :=
  sumOver accts s.bal = s.supply

theorem transfer_preserves_inv {s s' : Token} {ctx : Ctx} {dst : Address} {amt : Nat}
    (accts : List Address) (hocc : occ ctx.sender accts = occ dst accts)
    (hinv : Inv accts s) (h : transfer s ctx dst amt = .ok s') : Inv accts s' := by
  unfold Inv at *
  rw [transfer_preserves_sum accts hocc h, transfer_supply h, hinv]

#print axioms transfer_preserves_inv

-- 5.6 The self-transfer bug

def moveCached (b : Address → Nat) (src dst : Address) (amt : Nat) : Address → Nat :=
  let srcBal := b src
  let dstBal := b dst
  setKey (setKey b src (srcBal - amt)) dst (dstBal + amt)

-- self-transfer of 30 from a balance of 100 leaves 130
example : moveCached (fun _ => 100) 1 1 30 1 = 130 := by decide

-- the stuck goal, made explicit: in the self-transfer case the pointwise equation is false
example : ¬ ∀ (b : Address → Nat) (a amt : Nat), amt ≤ b a →
    moveCached b a a amt a + ind a amt a = b a + ind a amt a := by
  intro h
  have := h (fun _ => 100) 1 30 (by decide)
  simp [moveCached, setKey, ind] at this

-- 5.7 The approve race

structure Allowance where
  allowance : Nat
  spent     : Nat
  deriving Repr

inductive ACall where
  | approve (v : Nat)        -- owner sets the allowance
  | spend (amt : Nat)        -- spender pulls tokens
  deriving Repr, DecidableEq

def astep (s : Allowance) : ACall → Allowance
  | .approve v => { s with allowance := v }
  | .spend amt =>
    if amt ≤ s.allowance then { allowance := s.allowance - amt, spent := s.spent + amt }
    else s

def arun (s : Allowance) (cs : List ACall) : Allowance := cs.foldl astep s

-- the owner meant to lower the allowance from 100 to 50
def before : Allowance := { allowance := 100, spent := 0 }

#eval (arun before [.approve 50, .spend 50]).spent                 -- 50: what the owner expected
#eval (arun before [.spend 100, .approve 50, .spend 50]).spent     -- 150: the spender front-ran

example : ∃ cs : List ACall, ACall.approve 50 ∈ cs ∧ (arun before cs).spent > 100 :=
  ⟨[.spend 100, .approve 50, .spend 50], by decide, by decide⟩

-- 5.8 Fee-on-transfer tokens

-- a vault that credits what the user asked to send, not what arrived
structure FVault where
  held     : Nat   -- token.balanceOf(vault)
  credited : Nat   -- sum of user credits

def tokenFee (amt : Nat) : Nat := amt / 100   -- the token burns 1% on transfer

def depositNaive (v : FVault) (amt : Nat) : FVault :=
  { held := v.held + (amt - tokenFee amt), credited := v.credited + amt }

-- measure the balance before and after, credit the difference
def depositMeasured (v : FVault) (amt : Nat) : FVault :=
  let received := (v.held + (amt - tokenFee amt)) - v.held
  { held := v.held + (amt - tokenFee amt), credited := v.credited + received }

example : ∃ v amt, v.credited ≤ v.held ∧
    ¬ (depositNaive v amt).credited ≤ (depositNaive v amt).held :=
  ⟨{ held := 0, credited := 0 }, 100, by decide, by decide⟩

theorem depositMeasured_solvent (v : FVault) (amt : Nat) (h : v.credited ≤ v.held) :
    (depositMeasured v amt).credited ≤ (depositMeasured v amt).held := by
  simp only [depositMeasured]
  omega

end NoSorry.M05
