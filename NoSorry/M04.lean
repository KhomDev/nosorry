/-
Module 4 · Modeling contracts
Every code block of course/04-modeling-contracts.md lives in this file and is compiled by CI.
-/
namespace NoSorry.M04

-- 4.2 Worked contract 1: Ownable counter

abbrev Address := Nat

structure Ctx where
  sender : Address
  value  : Nat := 0
  time   : Nat := 0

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

def s0 : OwnedCounter := { owner := 1, counter := 0 }
#eval increment s0 { sender := 1 }              -- Except.ok { owner := 1, counter := 1 }
#eval increment s0 { sender := 2 }              -- Except.error "not owner"
#eval transferOwnership s0 { sender := 1 } 0    -- Except.error "zero address"

-- access control: success implies the caller was the owner
theorem transferOwnership_auth {s s' : OwnedCounter} {ctx : Ctx} {n : Address}
    (h : transferOwnership s ctx n = .ok s') : ctx.sender = s.owner := by
  unfold transferOwnership at h
  split at h
  next hown => exact hown
  next => simp at h

-- effect + frame: the owner changes, the counter does not
theorem transferOwnership_post {s s' : OwnedCounter} {ctx : Ctx} {n : Address}
    (h : transferOwnership s ctx n = .ok s') :
    s'.owner = n ∧ s'.counter = s.counter := by
  unfold transferOwnership at h
  split at h
  next =>
    split at h
    next => simp at h
    next =>
      simp at h      -- h : { s with owner := n } = s'
      subst h
      simp
  next => simp at h

-- 4.3 Worked contract 2: a bank with ETH

-- from Module 3, with its two simp lemmas
def setKey (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x = k then v else m x
@[simp] theorem setKey_same (m : Address → Nat) (k : Address) (v : Nat) :
    setKey m k v k = v := by simp [setKey]
@[simp] theorem setKey_other (m : Address → Nat) (k x : Address) (v : Nat)
    (h : x ≠ k) : setKey m k v x = m x := by simp [setKey, h]

structure Bank where
  bal     : Address → Nat
  ethHeld : Nat

def deposit (s : Bank) (ctx : Ctx) : Bank :=
  { s with bal     := setKey s.bal ctx.sender (s.bal ctx.sender + ctx.value),
           ethHeld := s.ethHeld + ctx.value }

-- returns the new state and the ETH sent out
def withdrawAll (s : Bank) (ctx : Ctx) : Except String (Bank × Nat) :=
  if s.bal ctx.sender = 0 then .error "nothing to withdraw"
  else .ok ({ s with bal     := setKey s.bal ctx.sender 0,
                     ethHeld := s.ethHeld - s.bal ctx.sender },
            s.bal ctx.sender)

theorem deposit_sender (s : Bank) (ctx : Ctx) :
    (deposit s ctx).bal ctx.sender = s.bal ctx.sender + ctx.value := by
  simp [deposit]

theorem deposit_other (s : Bank) (ctx : Ctx) (a : Address) (h : a ≠ ctx.sender) :
    (deposit s ctx).bal a = s.bal a := by
  simp [deposit, h]

-- 4.4 Worked contract 3: a crowdfund with a deadline

structure Crowdfund where
  owner    : Address
  goal     : Nat
  deadline : Nat
  raised   : Nat
  claimed  : Bool
  pledged  : Address → Nat

def pledge (s : Crowdfund) (ctx : Ctx) : Except String Crowdfund :=
  if ctx.time < s.deadline then
    .ok { s with pledged := setKey s.pledged ctx.sender (s.pledged ctx.sender + ctx.value),
                 raised  := s.raised + ctx.value }
  else .error "campaign over"

-- returns the new state and the ETH paid out
def claim (s : Crowdfund) (ctx : Ctx) : Except String (Crowdfund × Nat) :=
  if ctx.sender = s.owner then
    if s.deadline ≤ ctx.time then
      if s.goal ≤ s.raised then
        if s.claimed = false then .ok ({ s with claimed := true }, s.raised)
        else .error "already claimed"
      else .error "goal not reached"
    else .error "campaign running"
  else .error "not owner"

def refund (s : Crowdfund) (ctx : Ctx) : Except String (Crowdfund × Nat) :=
  if s.deadline ≤ ctx.time then
    if s.raised < s.goal then
      .ok ({ s with pledged := setKey s.pledged ctx.sender 0 }, s.pledged ctx.sender)
    else .error "goal reached"
  else .error "campaign running"

-- the owner's payout and the backers' refunds can never both be open
theorem claim_excludes_refund {s s' : Crowdfund} {c1 c2 : Ctx} {paid : Nat}
    (h : claim s c1 = .ok (s', paid)) : refund s c2 = .error "goal reached" ∨
      refund s c2 = .error "campaign running" := by
  unfold claim at h
  split at h
  next =>
    split at h
    next =>
      split at h
      next hgoal =>
        unfold refund
        have hnot : ¬ s.raised < s.goal := by omega
        by_cases ht : s.deadline ≤ c2.time
        · left; simp [ht, hnot]
        · right; simp [ht]
      next => simp at h
    next => simp at h
  next => simp at h

-- 4.5 Modifiers as higher-order functions

def onlyOwner {σ : Type} (owner : σ → Address) (f : σ → Ctx → Except String σ) :
    σ → Ctx → Except String σ :=
  fun s ctx => if ctx.sender = owner s then f s ctx else .error "not owner"

theorem onlyOwner_auth {σ : Type} {owner : σ → Address} {f : σ → Ctx → Except String σ}
    {s s' : σ} {ctx : Ctx} (h : onlyOwner owner f s ctx = .ok s') : ctx.sender = owner s := by
  unfold onlyOwner at h
  split at h
  next hc => exact hc
  next => simp at h

def increment' : OwnedCounter → Ctx → Except String OwnedCounter :=
  onlyOwner OwnedCounter.owner (fun s _ => .ok { s with counter := s.counter + 1 })

theorem increment'_auth {s s' : OwnedCounter} {ctx : Ctx}
    (h : increment' s ctx = .ok s') : ctx.sender = s.owner :=
  onlyOwner_auth h

-- 4.6 Events

inductive Event where
  | ownershipTransferred (previous next : Address)
  deriving Repr, DecidableEq

def transferOwnershipE (s : OwnedCounter) (ctx : Ctx) (newOwner : Address) :
    Except String (OwnedCounter × List Event) :=
  if ctx.sender = s.owner then
    if newOwner = 0 then .error "zero address"
    else .ok ({ s with owner := newOwner }, [.ownershipTransferred s.owner newOwner])
  else .error "not owner"

theorem transferOwnershipE_emits {s s' : OwnedCounter} {ctx : Ctx} {n : Address}
    {log : List Event} (h : transferOwnershipE s ctx n = .ok (s', log)) :
    log = [.ownershipTransferred s.owner n] := by
  unfold transferOwnershipE at h
  split at h
  next =>
    split at h
    next => simp at h
    next =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  next => simp at h

end NoSorry.M04
