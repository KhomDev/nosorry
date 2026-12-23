/-
Module 1b: Lean syntax in depth. Text: course/01b-lean-syntax-in-depth.md.
-/
namespace NoSorry.M01b

/-! ## 1b.1 Anatomy of a declaration -/

def scale (amount : Nat) (bps : Nat := 30) : Nat := amount * bps / 10000

def scale' : Nat → Nat → Nat := fun amount bps => amount * bps / 10000

example : @scale = scale' := rfl

#check @scale               -- scale : Nat → optParam Nat 30 → Nat
#eval scale 10_000          -- 30
#eval scale 10_000 500      -- 500
#eval scale (bps := 500) (amount := 10_000)   -- 500

/-! ## 1b.2 The four kinds of binder -/

def pick {α : Type} (useFirst : Bool) (a b : α) : α := if useFirst then a else b

#eval pick true 1 2                   -- 1
#eval pick (α := Int) true 1 2        -- 1
#eval @pick Int false 1 2             -- 2

def showTwice {α : Type} [ToString α] (a : α) : String := s!"{a}{a}"

#eval showTwice 42                    -- "4242"

-- `Adress` is misspelled, so Lean invents an implicit type of that name
theorem typo_is_generic (x : Adress) : x = x := rfl

#check @typo_is_generic     -- @typo_is_generic : ∀ {Adress : Sort u_1} (x : Adress), x = x

/-! ## 1b.3 Reading expressions: application and precedence -/

def double (n : Nat) : Nat := 2 * n

#eval double 3 + 1          -- 7
#eval double (3 + 1)        -- 8
#eval double <| 3 + 1       -- 8
#eval 3 + 1 |> double       -- 8
#eval [1, 2, 3].map (· + 1)   -- [2, 3, 4]
#eval [1, 2, 3].map double |>.foldl (· + ·) 0   -- 12

example (P Q R : Prop) : (P ∧ Q → R) = ((P ∧ Q) → R) := rfl
example (P Q R : Prop) : (P → Q → R) = (P → (Q → R)) := rfl
example (P Q : Prop) : (¬P ∧ Q) = ((¬P) ∧ Q) := rfl
example (P : Nat → Prop) (Q : Prop) : (∀ x, P x → Q) = (∀ x, (P x → Q)) := rfl

-- the parentheses change the meaning: "if every x is large" against "for every x that is large"
example : (∀ x : Nat, x > 5) → False := fun h => absurd (h 0) (by decide)
example : ¬ ∀ x : Nat, (x > 5 → False) := fun h => h 6 (by decide)

/-! ## 1b.4 Dot notation -/

structure Pool where
  assets : Nat
  shares : Nat
  deriving Repr, DecidableEq

def Pool.price (p : Pool) (scale : Nat) : Nat := p.assets * scale / p.shares
def Pool.donate (p : Pool) (amt : Nat) : Pool := { p with assets := p.assets + amt }

def pool0 : Pool := { assets := 100, shares := 100 }

#eval pool0.price 1000                    -- 1000
#eval (pool0.donate 50).price 1000        -- 1500
#eval pool0 |>.donate 50 |>.donate 50 |>.price 1000   -- 2000

def emptyPool : Pool := ⟨0, 0⟩
def other : Pool := .mk 5 5

/-! ## 1b.5 Local definitions: let, have, where -/

def quote (reserveIn reserveOut amountIn : Nat) : Nat :=
  let withFee := amountIn * 997
  let num := withFee * reserveOut
  let den := reserveIn * 1000 + withFee
  num / den

#eval quote 1000 1000 100     -- 90

def average (l : List Nat) : Option Nat :=
  if l.isEmpty then none else some (total l / l.length)
where
  total : List Nat → Nat
    | []      => 0
    | x :: xs => x + total xs

#eval average [10, 20, 60]    -- some 30
#eval average []              -- none
#check @average.total         -- average.total : List Nat → Nat

/-! ## 1b.6 Pattern matching in depth -/

inductive Call where
  | transfer (to amt : Nat)
  | approve (spender amt : Nat)
  | pause
  deriving Repr, DecidableEq

-- several arguments, nested patterns, a wildcard, and an alternative
def risk : Bool → Call → Nat
  | true,  .pause          => 0
  | false, .pause          => 3
  | _,     .transfer 0 _   => 2
  | _,     .transfer _ 0
  | _,     .approve _ 0    => 0
  | _,     _               => 1

#eval risk false .pause               -- 3
#eval risk true (.transfer 0 0)       -- 2
#eval risk true (.approve 7 0)        -- 0

-- `match h : e with` keeps the equation, so later code can use it
def firstBig (l : List Nat) : Option { x : Nat // x ∈ l ∧ x > 100 } :=
  match h : l.find? (· > 100) with
  | none   => none
  | some x => some ⟨x, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

#eval (firstBig [5, 200, 300]).map (·.val)   -- some 200

def amountOf (c : Call) : Nat :=
  if let .transfer _ amt := c then amt else 0

#eval amountOf (.transfer 1 9)        -- 9
#eval amountOf .pause                 -- 0

/-! ## 1b.7 Recursion and termination -/

def digits (n : Nat) : Nat :=
  if h : n < 10 then 1 else 1 + digits (n / 10)
termination_by n
decreasing_by omega

#eval digits 1_000_000      -- 7

-- `digits` compiles to well-founded recursion, so unfolding is by lemma, not by `rfl`
example : digits 42 = 2 := by simp [digits]

/--
error: fail to show termination for
  NoSorry.M01b.climb
with errors
failed to infer structural recursion:
Cannot use parameter n:
  failed to eliminate recursive application
    climb (n + 1)


failed to prove termination, possible solutions:
  - Use `have`-expressions to prove the remaining goals
  - Use `termination_by` to specify a different well-founded relation
  - Use `decreasing_by` to specify your own tactic for discharging this kind of goal
n : Nat
⊢ n + 1 < n
-/
#guard_msgs in
def climb (n : Nat) : Nat := climb (n + 1)

-- fuel: a step budget makes any loop structural, and models gas
def collatz (fuel n : Nat) : Option Nat :=
  match fuel with
  | 0        => none
  | fuel + 1 =>
    if n ≤ 1 then some 0
    else (collatz fuel (if n % 2 = 0 then n / 2 else 3 * n + 1)).map (· + 1)

#eval collatz 200 27        -- some 111
#eval collatz 50 27         -- none

/-! ## 1b.8 Type classes -/

class Asset (α : Type) where
  zero : α
  add  : α → α → α

instance : Asset Nat where
  zero := 0
  add  := (· + ·)

instance {α β : Type} [Asset α] [Asset β] : Asset (α × β) where
  zero := (Asset.zero, Asset.zero)
  add  := fun x y => (Asset.add x.1 y.1, Asset.add x.2 y.2)

def total {α : Type} [Asset α] (l : List α) : α := l.foldl Asset.add Asset.zero

#eval total [1, 2, 3]                       -- 6
#eval total [(1, 10), (2, 20), (3, 30)]     -- (6, 60)

-- a class can carry laws; an instance must then prove them
class LawfulAsset (α : Type) extends Asset α where
  zero_add  : ∀ a : α, add zero a = a
  add_comm  : ∀ a b : α, add a b = add b a
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)

instance : LawfulAsset Nat where
  zero_add  := Nat.zero_add
  add_comm  := Nat.add_comm
  add_assoc := Nat.add_assoc

-- proved once, for every lawful asset
theorem swap_last {α : Type} [LawfulAsset α] (a b c : α) :
    Asset.add (Asset.add a b) c = Asset.add (Asset.add a c) b := by
  rw [LawfulAsset.add_assoc, LawfulAsset.add_comm b c, ← LawfulAsset.add_assoc]

/-! ## 1b.9 Numerals, coercions, and where the subtraction happens -/

#eval ((3 : Nat) - (5 : Nat) : Int)        -- -2
#eval (((3 : Nat) - (5 : Nat) : Nat) : Int)   -- 0

def pnlWrong (value cost : Nat) : Int := Int.ofNat (value - cost)
def pnl      (value cost : Nat) : Int := (value : Int) - (cost : Int)

#eval pnlWrong 80 100       -- 0
#eval pnl 80 100            -- -20

theorem pnlWrong_never_negative (value cost : Nat) : 0 ≤ pnlWrong value cost :=
  Int.natCast_nonneg _

/-! ## 1b.10 do notation, desugared -/

def checkedSub (a b : Nat) : Except String Nat :=
  if b ≤ a then .ok (a - b) else .error "underflow"

def settle (bal fee amt : Nat) : Except String Nat := do
  let afterFee ← checkedSub bal fee
  let rest ← checkedSub afterFee amt
  return rest

def settle' (bal fee amt : Nat) : Except String Nat :=
  checkedSub bal fee >>= fun afterFee =>
  checkedSub afterFee amt >>= fun rest =>
  pure rest

theorem settle_eq (bal fee amt : Nat) : settle bal fee amt = settle' bal fee amt := by
  simp [settle, settle']

theorem bind_ok_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

def sumEven (l : List Nat) : Nat := Id.run do
  let mut acc := 0
  for x in l do
    if x % 2 = 1 then continue
    acc := acc + x
  return acc

#eval sumEven [1, 2, 3, 4]      -- 6

/-! ## 1b.11 Monad stacks: does a revert roll back? -/

-- state outside, errors inside: a failure returns no state at all
abbrev Tx (σ α : Type) := StateT σ (Except String) α

-- errors outside, state inside: a failure returns the state reached so far
abbrev Leaky (σ α : Type) := ExceptT String (StateM σ) α

def payTx (amt : Nat) : Tx Nat Unit := do
  modify (· + amt)
  if amt > 10 then throw "limit"

def payLeaky (amt : Nat) : Leaky Nat Unit := do
  modify (· + amt)
  if amt > 10 then throw "limit"

#eval ((payTx 50).run 100).toOption.map (·.2)     -- none
#eval ((payTx 5).run 100).toOption.map (·.2)      -- some 105
#eval ((payLeaky 50).run.run 100).2               -- 150

-- try/catch around a call: the callee's writes vanish, the caller continues
def tryPay (amt : Nat) : Tx Nat Bool := do
  try
    payTx amt
    return true
  catch _ => return false

#eval ((tryPay 50).run 100).toOption     -- some (false, 100)
#eval ((tryPay 5).run 100).toOption      -- some (true, 105)

/-! ## 1b.12 Values that carry proofs -/

def U8 := { n : Nat // n < 2 ^ 8 }

def U8.ofNat? (n : Nat) : Option U8 :=
  if h : n < 2 ^ 8 then some ⟨n, h⟩ else none

def U8.add? (a b : U8) : Option U8 := U8.ofNat? (a.val + b.val)

#eval (U8.ofNat? 300).isSome                                   -- false
#eval ((U8.ofNat? 200).bind (·.add? ⟨50, by decide⟩)).map (·.val)    -- some 250

theorem U8.no_overflow (a : U8) : a.val ≤ 255 := by
  have h := a.property
  omega

structure Rate where
  bps : Nat
  ok  : bps ≤ 10_000

theorem Rate.fee_le (r : Rate) (amount : Nat) : amount * r.bps / 10_000 ≤ amount := by
  have h := Nat.mul_le_mul_left amount r.ok
  omega

#eval #[10, 20, 30][1]          -- 20
#eval #[10, 20, 30][7]?         -- none

def lastOf (a : Array Nat) (h : 0 < a.size) : Nat := a[a.size - 1]

#eval lastOf #[4, 5, 6] (by decide)    -- 6

/-! ## 1b.13 Your own notation and tactics -/

def setKey (m : Nat → Nat) (k v : Nat) : Nat → Nat := fun x => if x = k then v else m x

scoped notation m "[" k " ↦ " v "]" => setKey m k v

example (m : Nat → Nat) : (m[3 ↦ 7]) 3 = 7 := by simp [setKey]

macro "storage" : tactic =>
  `(tactic| (simp only [setKey]; repeat' split) <;> simp_all)

example (m : Nat → Nat) (a b v w : Nat) (h : a ≠ b) :
    (m[a ↦ v][b ↦ w]) a = v := by storage

/-! ## 1b.14 Sections, variables, options -/

section Conservation
variable {σ : Type} (measure : σ → Nat)

def Conserves (f : σ → σ) : Prop := ∀ s, measure (f s) = measure s

theorem Conserves.comp {f g : σ → σ} (hf : Conserves measure f) (hg : Conserves measure g) :
    Conserves measure (g ∘ f) := fun s => (hg (f s)).trans (hf s)
end Conservation

#check @Conserves     -- @Conserves : {σ : Type} → (σ → Nat) → (σ → σ) → Prop

set_option autoImplicit false in
/--
error: Unknown identifier `Adress`

Note: It is not possible to treat `Adress` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
-/
#guard_msgs in
example (x : Adress) : x = x := rfl

/-! ## 1b.15 Error messages -/

/--
error: failed to synthesize
  Decidable (∀ (n : Nat), n + 0 = n)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
example : ∀ n : Nat, n + 0 = n := by decide

/--
error: Missing cases:
Call.pause
-/
#guard_msgs in
def onlyTwo : Call → Nat
  | .transfer _ a => a
  | .approve _ a  => a

end NoSorry.M01b
