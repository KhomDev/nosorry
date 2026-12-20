/-
Module 4 solutions. Explained in course/solutions/04-solutions.md.
-/
import NoSorry.M04

namespace Solutions.M04
open NoSorry.M04

-- 4.1
theorem increment_nonowner (s : OwnedCounter) (ctx : Ctx) (h : ctx.sender ≠ s.owner) :
    increment s ctx = .error "not owner" := by
  simp [increment, h]

-- 4.2
structure Pausable where
  owner   : Address
  paused  : Bool
  counter : Nat

def pause (s : Pausable) (ctx : Ctx) : Except String Pausable :=
  if ctx.sender = s.owner then .ok { s with paused := true } else .error "not owner"

def unpause (s : Pausable) (ctx : Ctx) : Except String Pausable :=
  if ctx.sender = s.owner then .ok { s with paused := false } else .error "not owner"

def incrementP (s : Pausable) (_ctx : Ctx) : Except String Pausable :=
  if s.paused then .error "paused" else .ok { s with counter := s.counter + 1 }

theorem incrementP_not_paused {s s' : Pausable} {ctx : Ctx}
    (h : incrementP s ctx = .ok s') : s.paused = false := by
  unfold incrementP at h
  split at h
  next => simp at h
  next hp => simpa using hp

-- 4.3
theorem withdrawAll_spec {s s' : Bank} {ctx : Ctx} {amt : Nat}
    (h : withdrawAll s ctx = .ok (s', amt)) :
    amt = s.bal ctx.sender ∧
    s'.bal ctx.sender = 0 ∧
    (∀ a, a ≠ ctx.sender → s'.bal a = s.bal a) := by
  unfold withdrawAll at h
  split at h
  next => simp at h
  next =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hs, ha⟩ := h
    subst hs; subst ha
    exact ⟨rfl, by simp, fun a ha => by simp [ha]⟩

-- 4.4
structure Owned2 where
  owner        : Address
  pendingOwner : Address

def transferOwnership2 (s : Owned2) (ctx : Ctx) (n : Address) : Except String Owned2 :=
  if ctx.sender = s.owner then .ok { s with pendingOwner := n } else .error "not owner"

def acceptOwnership (s : Owned2) (ctx : Ctx) : Except String Owned2 :=
  if ctx.sender = s.pendingOwner then .ok { owner := s.pendingOwner, pendingOwner := 0 }
  else .error "not pending owner"

theorem accept_spec {s s' : Owned2} {ctx : Ctx}
    (h : acceptOwnership s ctx = .ok s') :
    ctx.sender = s.pendingOwner ∧ s'.owner = s.pendingOwner ∧ s'.pendingOwner = 0 := by
  unfold acceptOwnership at h
  split at h
  next hc => simp at h; subst h; exact ⟨hc, rfl, rfl⟩
  next => simp at h

-- 4.5
structure Timelock where
  admin  : Address
  delay  : Nat
  queued : Nat → Option Nat

def queue (s : Timelock) (ctx : Ctx) (id eta : Nat) : Except String Timelock :=
  if ctx.sender = s.admin then
    if ctx.time + s.delay ≤ eta then
      .ok { s with queued := fun x => if x = id then some eta else s.queued x }
    else .error "eta too early"
  else .error "not admin"

def execute (s : Timelock) (ctx : Ctx) (id : Nat) : Except String Timelock :=
  match s.queued id with
  | none => .error "not queued"
  | some eta =>
    if eta ≤ ctx.time then .ok { s with queued := fun x => if x = id then none else s.queued x }
    else .error "too early"

theorem queue_spec {s s1 : Timelock} {c : Ctx} {id eta : Nat}
    (h : queue s c id eta = .ok s1) :
    s1.queued id = some eta ∧ s1.delay = s.delay ∧ c.time + s.delay ≤ eta := by
  unfold queue at h
  split at h
  next =>
    split at h
    next hle => simp at h; subst h; simp [hle]
    next => simp at h
  next => simp at h

theorem timelock_delay {s s1 s2 : Timelock} {c1 c2 : Ctx} {id eta : Nat}
    (h1 : queue s c1 id eta = .ok s1)
    (h2 : execute s1 c2 id = .ok s2) :
    c2.time ≥ c1.time + s.delay := by
  obtain ⟨hq, -, hle⟩ := queue_spec h1
  unfold execute at h2
  rw [hq] at h2
  simp only at h2          -- reduce the match on `some eta`
  split at h2
  next hle2 => omega
  next => simp at h2

-- 4.6
theorem pledge_late (s : Crowdfund) (ctx : Ctx) (h : s.deadline ≤ ctx.time) :
    pledge s ctx = .error "campaign over" := by
  have hn : ¬ ctx.time < s.deadline := by omega
  simp [pledge, hn]

-- 4.7
theorem refund_spec {s s' : Crowdfund} {ctx : Ctx} {paid : Nat}
    (h : refund s ctx = .ok (s', paid)) :
    paid = s.pledged ctx.sender ∧ s'.pledged ctx.sender = 0 ∧
    s'.raised = s.raised ∧ s.raised < s.goal := by
  unfold refund at h
  split at h
  next =>
    split at h
    next hlt =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simp, rfl, hlt⟩
    next => simp at h
  next => simp at h

-- 4.8
def setGoal (g : Nat) : Crowdfund → Ctx → Except String Crowdfund :=
  onlyOwner Crowdfund.owner (fun s _ => .ok { s with goal := g })

theorem setGoal_auth {g : Nat} {s s' : Crowdfund} {ctx : Ctx}
    (h : setGoal g s ctx = .ok s') : ctx.sender = s.owner :=
  onlyOwner_auth h

end Solutions.M04
