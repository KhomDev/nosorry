/-
Module 3 · The tactic toolkit
Every code block of course/03-tactics.md lives in this file and is compiled by CI.
-/
namespace NoSorry.M03

-- 3.2 The workhorses

example (a b : Nat) (h : a ≤ b) : b - a + a = b := by omega
example (x : Nat) : x * 30 / 10000 ≤ x := by omega
example (bal amt : Nat) (h : ¬ amt ≤ bal) : bal - amt = 0 := by omega

-- 3.3 Reasoning about storage writes

abbrev Address := Nat

def setKey (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x = k then v else m x

@[simp] theorem setKey_same (m : Address → Nat) (k : Address) (v : Nat) :
    setKey m k v k = v := by
  simp [setKey]

@[simp] theorem setKey_other (m : Address → Nat) (k x : Address) (v : Nat)
    (h : x ≠ k) : setKey m k v x = m x := by
  simp [setKey, h]

-- 3.4 Branches

def withdraw (bal amt : Nat) : Except String Nat :=
  if amt ≤ bal then .ok (bal - amt) else .error "insufficient balance"

-- postcondition: on success, nothing was created or destroyed
theorem withdraw_ok {bal amt r : Nat} (h : withdraw bal amt = .ok r) :
    r + amt = bal := by
  unfold withdraw at h
  split at h
  next hle =>          -- branch amt ≤ bal; h : .ok (bal - amt) = .ok r
    simp at h          -- h : bal - amt = r
    omega
  next =>              -- branch ¬ amt ≤ bal; h : .error _ = .ok r
    simp at h          -- contradiction, goal closed

-- 3.5 Induction

def sumList : List Nat → Nat
  | []      => 0
  | x :: xs => x + sumList xs

theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.cons_append, sumList, ih]
    omega

-- 3.6 Functions equal pointwise

theorem setKey_setKey_same (m : Address → Nat) (k : Address) (v w : Nat) :
    setKey (setKey m k v) k w = setKey m k w := by
  funext x
  by_cases h : x = k <;> simp [setKey, h]

-- 3.7 Chains of inequalities

example (a b c : Nat) (h1 : a ≤ b) (h2 : b < c) : a < c := by
  calc a ≤ b := h1
    _ < c := h2

-- 3.9 Structuring a proof

example (a b : Nat) (h : a ≤ b) : a ≤ b + 1 ∧ a - b = 0 := by
  refine ⟨?_, ?_⟩ <;> omega

example (bal amt fee : Nat) : bal - amt - fee ≤ bal := by
  have h1 : bal - amt ≤ bal := Nat.sub_le bal amt
  have h2 : bal - amt - fee ≤ bal - amt := Nat.sub_le (bal - amt) fee
  exact Nat.le_trans h2 h1

example (x : Nat) (h : x = 3 ∨ x = 5) : x % 2 = 1 := by
  rcases h with rfl | rfl <;> decide

-- 3.10 Loops are recursion; loop invariants are induction hypotheses

-- for (uint i = 0; i < n; i++) { total += rate; }
def accrueLoop (total rate : Nat) : Nat → Nat
  | 0     => total
  | n + 1 => accrueLoop (total + rate) rate n

theorem accrueLoop_eq (total rate n : Nat) :
    accrueLoop total rate n = total + n * rate := by
  induction n generalizing total with
  | zero => simp [accrueLoop]
  | succ n ih =>
    simp only [accrueLoop, ih, Nat.succ_mul]
    omega

-- 3.11 Test before you prove

-- a false conjecture, refuted on a small type by brute force
example : ¬ ∀ a b : Fin 16, a + b ≥ a := by decide

-- a true one, checked on every 4-bit pair before proving it in general
example : ∀ a b : Fin 16, (a + b) - b = a := by decide

/-! ### From Module 1, used by the exercises -/

inductive Action where
  | deposit  (amount : Nat)
  | withdraw (amount : Nat)
  deriving Repr

def applyAction (bal : Nat) : Action → Nat
  | .deposit a  => bal + a
  | .withdraw a => bal - a

def replay (bal : Nat) : List Action → Nat
  | []        => bal
  | a :: rest => replay (applyAction bal a) rest

/-! ### Given for the exercises -/

def withdrawTwice' (bal a b : Nat) : Except String Nat :=
  match withdraw bal a with
  | .error e => .error e
  | .ok bal1 => withdraw bal1 b

-- for (uint i = 0; i < n; i++) { bal -= amt; }   (inside `unchecked`, saturating model)
def drainLoop (bal amt : Nat) : Nat → Nat
  | 0     => bal
  | n + 1 => drainLoop (bal - amt) amt n

end NoSorry.M03
