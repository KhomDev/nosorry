/-
Module 4 exercises. Replace every `sorry`. Solutions: Solutions/M04.lean.
-/
import NoSorry.M04

namespace Exercises.M04
open NoSorry.M04

-- 4.1 ★ Revert lemma
theorem increment_nonowner (s : OwnedCounter) (ctx : Ctx) (h : ctx.sender ≠ s.owner) :
    increment s ctx = .error "not owner" := sorry

-- 4.2 ★ Pausable
structure Pausable where
  owner   : Address
  paused  : Bool
  counter : Nat

def pause (s : Pausable) (ctx : Ctx) : Except String Pausable := sorry
def unpause (s : Pausable) (ctx : Ctx) : Except String Pausable := sorry
def incrementP (s : Pausable) (ctx : Ctx) : Except String Pausable := sorry

theorem incrementP_not_paused {s s' : Pausable} {ctx : Ctx}
    (h : incrementP s ctx = .ok s') : s.paused = false := sorry

-- 4.3 ★★ Bank withdrawal spec
theorem withdrawAll_spec {s s' : Bank} {ctx : Ctx} {amt : Nat}
    (h : withdrawAll s ctx = .ok (s', amt)) :
    amt = s.bal ctx.sender ∧
    s'.bal ctx.sender = 0 ∧
    (∀ a, a ≠ ctx.sender → s'.bal a = s.bal a) := sorry

-- 4.4 ★★ Two-step ownership
structure Owned2 where
  owner        : Address
  pendingOwner : Address

def transferOwnership2 (s : Owned2) (ctx : Ctx) (n : Address) : Except String Owned2 := sorry
def acceptOwnership (s : Owned2) (ctx : Ctx) : Except String Owned2 := sorry

theorem accept_spec {s s' : Owned2} {ctx : Ctx}
    (h : acceptOwnership s ctx = .ok s') :
    ctx.sender = s.pendingOwner ∧ s'.owner = s.pendingOwner ∧ s'.pendingOwner = 0 := sorry

-- 4.5 ★★★ Timelock
structure Timelock where
  admin  : Address
  delay  : Nat
  queued : Nat → Option Nat

def queue (s : Timelock) (ctx : Ctx) (id eta : Nat) : Except String Timelock := sorry
def execute (s : Timelock) (ctx : Ctx) (id : Nat) : Except String Timelock := sorry

theorem timelock_delay {s s1 s2 : Timelock} {c1 c2 : Ctx} {id eta : Nat}
    (h1 : queue s c1 id eta = .ok s1)
    (h2 : execute s1 c2 id = .ok s2) :
    c2.time ≥ c1.time + s.delay := sorry

-- 4.6 ★ Late pledges revert
theorem pledge_late (s : Crowdfund) (ctx : Ctx) (h : s.deadline ≤ ctx.time) :
    pledge s ctx = .error "campaign over" := sorry

-- 4.7 ★★ The refund spec
theorem refund_spec {s s' : Crowdfund} {ctx : Ctx} {paid : Nat}
    (h : refund s ctx = .ok (s', paid)) :
    paid = s.pledged ctx.sender ∧ s'.pledged ctx.sender = 0 ∧
    s'.raised = s.raised ∧ s.raised < s.goal := sorry

-- 4.8 ★ A modifier, reused
def setGoal (g : Nat) : Crowdfund → Ctx → Except String Crowdfund := sorry

theorem setGoal_auth {g : Nat} {s s' : Crowdfund} {ctx : Ctx}
    (h : setGoal g s ctx = .ok s') : ctx.sender = s.owner := sorry

end Exercises.M04
