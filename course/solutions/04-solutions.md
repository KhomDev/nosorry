# Solutions · 04 Modeling contracts

Exercises: [04 · Modeling contracts](../04-modeling-contracts.md#exercises) · Compiled solutions: [`Solutions/M04.lean`](../../Solutions/M04.lean)

Try each exercise for at least 20 minutes first. A solution you read teaches far less than one you fight for. There is usually more than one correct proof: if yours is different and Lean accepts it, it is right.

---

## 4.1 Revert lemma

A revert lemma states exactly which error a call returns. It is the shape of every access-control finding: "a non-owner calling X gets this revert".

```lean
theorem increment_nonowner (s : OwnedCounter) (ctx : Ctx) (h : ctx.sender ≠ s.owner) :
    increment s ctx = .error "not owner" := by
  simp [increment, h]
```

## 4.2 Pausable

`simpa using hp` turns `hp : ¬ s.paused = true` into `s.paused = false`. Note that `incrementP` ignores the context: anyone can increment while unpaused, which matches the spec.

```lean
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
```

## 4.3 Bank withdrawal spec

Effect, return value and frame in one theorem. After `subst`, `setKey` reduces by `simp` at the sender, and at every other address given `a ≠ ctx.sender`.

```lean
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
```

## 4.4 Two-step ownership

Two-step ownership prevents transferring to a mistyped address: nothing changes until the new owner proves they control the key by calling `acceptOwnership`.

```lean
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
```

## 4.5 Timelock

`queue_spec` extracts what a successful queue recorded. `timelock_delay` then combines it with `execute`: rewrite the lookup with `hq`, reduce the `match`, and the time check plus the queue check give the delay. This is a two-transaction property proved from two single-call lemmas, the pattern Module 07 generalizes.

```lean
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
```

## 4.6 Late pledges revert

Turn `deadline ≤ time` into the negation of the `if` condition, then `simp` picks the error branch.

```lean
theorem pledge_late (s : Crowdfund) (ctx : Ctx) (h : s.deadline ≤ ctx.time) :
    pledge s ctx = .error "campaign over" := by
  have hn : ¬ ctx.time < s.deadline := by omega
  simp [pledge, hn]
```

## 4.7 The refund spec

Two nested `if`s give three branches; only one succeeds. `obtain ⟨rfl, rfl⟩` substitutes both components of the result pair at once.

```lean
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
```

## 4.8 A modifier, reused

Because `setGoal` is built with `onlyOwner`, its access-control lemma is the combinator's lemma, in one line. For the report: an owner who can change `goal` after pledges arrive can lower it to unlock the funds or raise it to force refunds, so the pledgers' expectations depend on trusting the owner. That is a centralization finding, and the fix is to freeze `goal` once the first pledge arrives.

```lean
def setGoal (g : Nat) : Crowdfund → Ctx → Except String Crowdfund :=
  onlyOwner Crowdfund.owner (fun s _ => .ok { s with goal := g })

theorem setGoal_auth {g : Nat} {s s' : Crowdfund} {ctx : Ctx}
    (h : setGoal g s ctx = .ok s') : ctx.sender = s.owner :=
  onlyOwner_auth h
```

---

Previous: [03 solutions](./03-solutions.md) · Next: [05 solutions](./05-solutions.md)
