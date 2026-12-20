/-
Module 7 · Adversarial properties: traces, access control, reentrancy
Every code block of course/07-traces-and-reentrancy.md lives in this file and is compiled by CI.
-/
namespace NoSorry.M07

-- 7.1 Calls as data

abbrev Address := Nat

structure Fees where
  owner  : Address
  feeBps : Nat

inductive FCall where
  | setFee (sender : Address) (f : Nat)
  | poke   (sender : Address)

def callerOf : FCall → Address
  | .setFee a _ => a
  | .poke a     => a

-- one transaction; a failed require leaves the state unchanged
def fstep (s : Fees) : FCall → Fees
  | .setFee sndr f => if sndr = s.owner ∧ f ≤ 1000 then { s with feeBps := f } else s
  | .poke _        => s

def run (s : Fees) (cs : List FCall) : Fees := cs.foldl fstep s

-- 7.2 Reachable states

inductive Reachable {S C : Type} (stepFn : S → C → S) (init : S) : S → Prop where
  | start : Reachable stepFn init init
  | after {s : S} (c : C) : Reachable stepFn init s → Reachable stepFn init (stepFn s c)

-- the invariant principle: holds initially + preserved by every call = holds forever
theorem inv_of_reachable {S C : Type} (stepFn : S → C → S) (init : S) (Inv : S → Prop)
    (h0 : Inv init) (hstep : ∀ s c, Inv s → Inv (stepFn s c)) :
    ∀ s, Reachable stepFn init s → Inv s := by
  intro s hr
  induction hr with
  | start => exact h0
  | after c _ ih => exact hstep _ c ih

def FeeOk (s : Fees) : Prop := s.feeBps ≤ 1000

theorem fstep_feeOk (s : Fees) (c : FCall) (h : FeeOk s) : FeeOk (fstep s c) := by
  cases c with
  | setFee a f =>
    simp only [FeeOk] at h ⊢
    simp only [fstep]
    split
    next hc => exact hc.2
    next => exact h
  | poke a => exact h

theorem fee_always_ok (init : Fees) (h0 : FeeOk init) :
    ∀ s, Reachable fstep init s → FeeOk s :=
  inv_of_reachable fstep init FeeOk h0 fstep_feeOk

-- the trace view and the Reachable view agree
theorem foldl_reachable (init : Fees) (cs : List FCall) :
    ∀ s, Reachable fstep init s → Reachable fstep init (cs.foldl fstep s) := by
  induction cs with
  | nil => intro s h; exact h
  | cons c cs ih => intro s h; exact ih (fstep s c) (.after c h)

theorem run_reachable (init : Fees) (cs : List FCall) : Reachable fstep init (run init cs) :=
  foldl_reachable init cs init .start

-- 7.3 Inductive invariants must be strong enough

-- from Modules 4 and 5
def setKey (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x = k then v else m x
@[simp] theorem setKey_same (m : Address → Nat) (k : Address) (v : Nat) :
    setKey m k v k = v := by simp [setKey]
@[simp] theorem setKey_other (m : Address → Nat) (k x : Address) (v : Nat)
    (h : x ≠ k) : setKey m k v x = m x := by simp [setKey, h]

structure Ctx where
  sender : Address
  value  : Nat := 0
  time   : Nat := 0

structure Bank where
  bal     : Address → Nat
  ethHeld : Nat

def deposit (s : Bank) (ctx : Ctx) : Bank :=
  { s with bal     := setKey s.bal ctx.sender (s.bal ctx.sender + ctx.value),
           ethHeld := s.ethHeld + ctx.value }

def withdrawAll (s : Bank) (ctx : Ctx) : Except String (Bank × Nat) :=
  if s.bal ctx.sender = 0 then .error "nothing to withdraw"
  else .ok ({ s with bal     := setKey s.bal ctx.sender 0,
                     ethHeld := s.ethHeld - s.bal ctx.sender },
            s.bal ctx.sender)

def sumOver : List Address → (Address → Nat) → Nat
  | [],      _ => 0
  | x :: xs, f => f x + sumOver xs f

def occ (a : Address) : List Address → Nat
  | []      => 0
  | x :: xs => (if x = a then 1 else 0) + occ a xs

def ind (a : Address) (k : Nat) : Address → Nat :=
  fun x => if x = a then k else 0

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

theorem sumOver_zero (l : List Address) : sumOver l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumOver, ih]

def Weak (s : Bank) : Prop := ∀ a, s.bal a ≤ s.ethHeld

def Solvent (accts : List Address) (s : Bank) : Prop := sumOver accts s.bal ≤ s.ethHeld

-- 7.4 Access control over sequences

theorem fstep_nonowner (s : Fees) (c : FCall) (h : callerOf c ≠ s.owner) :
    fstep s c = s := by
  cases c with
  | setFee a f =>
    simp only [callerOf] at h
    simp [fstep, h]
  | poke a => rfl

theorem nonowner_cannot_change (s : Fees) (cs : List FCall)
    (h : ∀ c ∈ cs, callerOf c ≠ s.owner) : run s cs = s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have hc : fstep s c = s := fstep_nonowner s c (h c (by simp))
    show List.foldl fstep (fstep s c) cs = s
    rw [hc]
    exact ih s (fun c' hc' => h c' (by simp [hc']))

-- 7.5 Reentrancy

-- interaction before effect
def withdrawVuln (s : Bank) (a : Address) : Nat → Bank × Nat
  | 0 =>
    let amt := s.bal a
    ({ s with ethHeld := s.ethHeld - amt, bal := setKey s.bal a 0 }, amt)
  | n + 1 =>
    let amt := s.bal a
    let s1 := { s with ethHeld := s.ethHeld - amt }   -- ETH sent, balance still set
    let r := withdrawVuln s1 a n                     -- attacker re-enters
    ({ r.1 with bal := setKey r.1.bal a 0 }, amt + r.2)

-- checks-effects-interactions
def withdrawCEI (s : Bank) (a : Address) : Nat → Bank × Nat
  | 0 =>
    let amt := s.bal a
    ({ s with bal := setKey s.bal a 0, ethHeld := s.ethHeld - amt }, amt)
  | n + 1 =>
    let amt := s.bal a
    let s1 := { s with bal := setKey s.bal a 0, ethHeld := s.ethHeld - amt }
    let r := withdrawCEI s1 a n
    (r.1, amt + r.2)

-- vulnerable: re-entering n times pays the balance n + 1 times
theorem withdrawVuln_paid (s : Bank) (a : Address) (n : Nat) :
    (withdrawVuln s a n).2 = (n + 1) * s.bal a := by
  induction n generalizing s with
  | zero => simp [withdrawVuln]
  | succ n ih => simp [withdrawVuln, ih, Nat.add_mul]; omega

-- CEI: however deep the attacker re-enters, they get their balance once
theorem withdrawCEI_paid (s : Bank) (a : Address) (n : Nat) :
    (withdrawCEI s a n).2 = s.bal a := by
  induction n generalizing s with
  | zero => simp [withdrawCEI]
  | succ n ih => simp [withdrawCEI, ih]

def victimBank : Bank := { bal := fun a => if a = 7 then 10 else 0, ethHeld := 100 }
#eval (withdrawVuln victimBank 7 9).2     -- 100: attacker's 10 deposit drains 100
#eval (withdrawCEI  victimBank 7 9).2     -- 10

-- 7.6 Read-only reentrancy

structure Pool where
  reserve : Nat     -- ETH in the pool
  supply  : Nat     -- LP tokens outstanding

-- the price other protocols read as an oracle (1e18-scaled)
def lpPrice (p : Pool) : Nat := p.reserve * 10^18 / p.supply

-- remove `lp` tokens; returns (state seen by the callback, final state)
def removeVuln (p : Pool) (lp : Nat) : Pool × Pool :=
  let out := p.reserve * lp / p.supply
  let atCall := { p with reserve := p.reserve - out }      -- ETH sent first
  (atCall, { atCall with supply := p.supply - lp })        -- LP burned after

def removeCEI (p : Pool) (lp : Nat) : Pool × Pool :=
  let out := p.reserve * lp / p.supply
  let done := { reserve := p.reserve - out, supply := p.supply - lp }
  (done, done)                                             -- burn, then send

def pool0 : Pool := { reserve := 1000, supply := 1000 }

#eval lpPrice pool0                          -- 1000000000000000000
#eval lpPrice (removeVuln pool0 500).1       -- 500000000000000000: half price mid-call
#eval lpPrice (removeVuln pool0 500).2       -- 1000000000000000000

-- with CEI the callback sees exactly the final state
theorem removeCEI_consistent (p : Pool) (lp : Nat) :
    (removeCEI p lp).1 = (removeCEI p lp).2 := rfl

-- 7.7 Ordering: slippage guards

def amountOut (x y dx : Nat) : Nat := y * dx / (x + dx)   -- constant product, no fee

structure Amm where
  x : Nat
  y : Nat
  deriving Repr

def swap (p : Amm) (dx minOut : Nat) : Except String (Amm × Nat) :=
  let out := amountOut p.x p.y dx
  if minOut ≤ out then .ok ({ x := p.x + dx, y := p.y - out }, out)
  else .error "slippage"

def amm0 : Amm := { x := 1000, y := 1000 }

-- the victim's quote, and what happens after an attacker swaps first
#eval amountOut amm0.x amm0.y 100                         -- 90
#eval (swap amm0 500 0).toOption.map (fun r => amountOut r.1.x r.1.y 100)   -- some 41

-- whatever ran before, a successful guarded swap pays at least minOut
theorem swap_guard {p p' : Amm} {dx minOut out : Nat}
    (h : swap p dx minOut = .ok (p', out)) : minOut ≤ out := by
  simp only [swap] at h
  split at h
  next hle =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hle
  next => simp at h

/-! ### From Module 4, used by the exercises -/

structure OwnedCounter where
  owner   : Address
  counter : Nat
  deriving Repr

def increment (s : OwnedCounter) (ctx : Ctx) : Except String OwnedCounter :=
  if ctx.sender = s.owner then .ok { s with counter := s.counter + 1 }
  else .error "not owner"

def transferOwnership (s : OwnedCounter) (ctx : Ctx) (newOwner : Address) :
    Except String OwnedCounter :=
  if ctx.sender = s.owner then
    if newOwner = 0 then .error "zero address"
    else .ok { s with owner := newOwner }
  else .error "not owner"

theorem transferOwnership_post {s s' : OwnedCounter} {ctx : Ctx} {n : Address}
    (h : transferOwnership s ctx n = .ok s') :
    s'.owner = n ∧ s'.counter = s.counter := by
  unfold transferOwnership at h
  split at h
  next =>
    split at h
    next => simp at h
    next =>
      simp at h
      subst h
      simp
  next => simp at h

/-! ### Given for the exercises -/

-- the vulnerable withdraw with a lock (exercise 7.4)
structure GBank where
  bal     : Address → Nat
  ethHeld : Nat
  locked  : Bool

end NoSorry.M07
