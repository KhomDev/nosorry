/-
Module 2b: Type theory, the foundation. Text: course/02b-type-theory.md.
-/
namespace NoSorry.M02b

/-! ## 2b.1 Terms, types, contexts -/

#check fun (n : Nat) => n + 1       -- fun n => n + 1 : Nat → Nat
#check Nat                          -- Nat : Type
#check Nat.add_comm                 -- Nat.add_comm (n m : Nat) : n + m = m + n

/-! ## 2b.2 Universes -/

#check Prop                         -- Prop : Type
#check Type                         -- Type : Type 1
#check Type 1                       -- Type 1 : Type 2
#check (Nat → Nat)                  -- Nat → Nat : Type
#check ((α : Type) → α → α)         -- (α : Type) → α → α : Type 1
#check (∀ α : Type, α = α)          -- ∀ (α : Type), α = α : Prop

def ident.{u} {α : Type u} (a : α) : α := a

#eval ident 5                       -- 5
example : ident Nat = Nat := rfl

/-! ## 2b.3 Dependent function types -/

def Word (bits : Nat) : Type := Fin (2 ^ bits)

def maxWord : (bits : Nat) → Word bits :=
  fun bits => ⟨2 ^ bits - 1, Nat.sub_lt (Nat.two_pow_pos bits) Nat.one_pos⟩

#eval (maxWord 8).val               -- 255
#eval (maxWord 128).val == 2 ^ 128 - 1   -- true

example : (∀ _ : Nat, Nat) = (Nat → Nat) := rfl

inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  | cons : {n : Nat} → α → Vec α n → Vec α (n + 1)

def Vec.head {α : Type} {n : Nat} : Vec α (n + 1) → α
  | .cons a _ => a

def Vec.zipWith {α β γ : Type} (f : α → β → γ) : {n : Nat} → Vec α n → Vec β n → Vec γ n
  | _, .nil,       .nil       => .nil
  | _, .cons a as, .cons b bs => .cons (f a b) (Vec.zipWith f as bs)

def Vec.toList {α : Type} : {n : Nat} → Vec α n → List α
  | _, .nil       => []
  | _, .cons a as => a :: as.toList

def recipients : Vec Nat 2 := .cons 7 (.cons 9 .nil)
def amounts    : Vec Nat 2 := .cons 100 (.cons 50 .nil)

#eval (Vec.zipWith Prod.mk recipients amounts).toList    -- [(7, 100), (9, 50)]

/-! ## 2b.4 Inductive types and their recursors -/

inductive N where
  | zero
  | succ (n : N)

#check @N.rec
/- @N.rec : {motive : N → Sort u_1} →
  motive N.zero → ((n : N) → motive n → motive n.succ) → (t : N) → motive t -/

-- recursion written directly with the recursor of Nat
noncomputable def addRec (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun _ ih => Nat.succ ih) b

example (a : Nat) : addRec a 0 = a := rfl
example (a b : Nat) : addRec a (b + 1) = addRec a b + 1 := rfl

-- induction with the very same recursor, now with a Prop-valued motive
theorem zero_add' (n : Nat) : 0 + n = n :=
  Nat.rec (motive := fun k => 0 + k = k) rfl (fun _ ih => congrArg Nat.succ ih) n

/--
error: (kernel) arg #1 of 'NoSorry.M02b.Paradox.mk' has a non positive occurrence of the datatypes being declared
-/
#guard_msgs in
inductive Paradox where
  | mk (f : Paradox → False) : Paradox

-- why it must be rejected: such a type would prove False
theorem paradox_of_iso (P : Prop) (mk : (P → False) → P) (un : P → (P → False)) : False :=
  have no : P → False := fun p => un p p
  no (mk no)

/-! ## 2b.5 The connectives are inductive types -/

inductive MyAnd (P Q : Prop) : Prop where
  | intro (left : P) (right : Q)

inductive MyOr (P Q : Prop) : Prop where
  | inl (h : P)
  | inr (h : Q)

inductive MyFalse : Prop

inductive MyExists {α : Type} (P : α → Prop) : Prop where
  | intro (w : α) (h : P w)

inductive MyEq {α : Type} (a : α) : α → Prop where
  | refl : MyEq a a

theorem MyFalse.elim' {P : Prop} (h : MyFalse) : P := nomatch h

-- Leibniz: equals may replace equals in any property
theorem MyEq.subst {α : Type} {a b : α} {P : α → Prop} (h : MyEq a b) (ha : P a) : P b :=
  match h with
  | .refl => ha

theorem MyEq.symm {α : Type} {a b : α} (h : MyEq a b) : MyEq b a :=
  h.subst (P := fun x => MyEq x a) .refl

theorem myEq_iff {α : Type} (a b : α) : MyEq a b ↔ a = b :=
  ⟨fun h => h.subst (P := fun x => a = x) rfl, fun h => h ▸ .refl⟩

/-! ## 2b.6 Inductive predicates and inversion -/

inductive Owes : Nat → Nat → Prop where
  | direct {a b : Nat} (h : b = a + 1) : Owes a b
  | via {a b c : Nat} (h₁ : Owes a b) (h₂ : Owes b c) : Owes a c

theorem Owes.lt {a b : Nat} (h : Owes a b) : a < b := by
  induction h with
  | direct h => omega
  | via _ _ ih₁ ih₂ => omega

-- to refute a derivation, find a property that every derivation has
theorem no_self_debt (a : Nat) : ¬ Owes a a := fun h => Nat.lt_irrefl a h.lt

inductive Even : Nat → Prop where
  | zero : Even 0
  | step {n : Nat} (h : Even n) : Even (n + 2)

example : Even 4 := .step (.step .zero)
example : ¬ Even 3 := by
  intro h
  cases h with
  | step h1 => cases h1      -- no constructor can build `Even 1`

/-! ## 2b.7 Definitional and propositional equality -/

example : (fun x : Nat => x + 1) 2 = 3 := rfl                 -- β: apply the function
example : (let y := 2; y + 1) = 3 := rfl                      -- ζ: substitute the let
example (a b : Nat) : (a, b).1 = a := rfl                     -- projection
example (f : Nat → Nat) : (fun x => f x) = f := rfl           -- η for functions
example (p : Nat × Nat) : (p.1, p.2) = p := rfl               -- η for structures
example (P : Prop) (h₁ h₂ : P) : h₁ = h₂ := rfl               -- proof irrelevance

def triple (n : Nat) : Nat := 3 * n
example : triple 2 = 6 := rfl                                 -- δ: unfold, then compute

example (n : Nat) : n + 0 = n := rfl
example (n : Nat) : 0 + n = n := Nat.zero_add n               -- `rfl` fails here

-- a type that mentions a number changes only by definitional equality …
example (α : Type) (n : Nat) (v : Vec α n) : Vec α (n + 0) := v
-- … a propositional equality must be used explicitly
def castVec {α : Type} {n : Nat} (v : Vec α n) : Vec α (0 + n) := (Nat.zero_add n).symm ▸ v

/-! ## 2b.8 Prop is erased: why an ∃ is not a function -/

/--
error: type of theorem `NoSorry.M02b.notATheorem` is not a proposition
  (∃ n, n > 5) → Nat
-/
#guard_msgs in
theorem notATheorem (h : ∃ n : Nat, n > 5) : Nat := 6

-- data and proof: the witness can be computed with
def bigSig : { n : Nat // n > 5 } := ⟨6, by decide⟩
#eval bigSig.val                    -- 6

-- only a proof: the witness can be used to prove things …
theorem useWitness (h : ∃ n : Nat, n > 5) : ∃ m : Nat, m > 4 :=
  match h with
  | ⟨n, hn⟩ => ⟨n, Nat.lt_of_succ_lt hn⟩

-- … or pulled out by the axiom of choice, which gives a value nobody can run
noncomputable def pull (h : ∃ n : Nat, n > 5) : Nat := Classical.choose h
theorem pull_spec (h : ∃ n : Nat, n > 5) : pull h > 5 := Classical.choose_spec h

/-! ## 2b.9 The three axioms -/

#check @propext                     -- @propext : ∀ {a b : Prop}, (a ↔ b) → a = b
#check @Classical.choice            -- @Classical.choice : {α : Sort u_1} → Nonempty α → α
#check @Quot.sound

theorem constructive (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩
theorem by_ext (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := funext h
theorem by_cases_on (P : Prop) (h : ¬¬P) : P := Classical.byContradiction h

/-- info: 'NoSorry.M02b.constructive' does not depend on any axioms -/
#guard_msgs in
#print axioms constructive

/-- info: 'NoSorry.M02b.by_ext' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms by_ext

/-- info: 'NoSorry.M02b.by_cases_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms by_cases_on

-- one false assumption proves everything
theorem poisoned (h : ∀ n : Nat, n - 1 + 1 = n) : False := absurd (h 0) (by decide)
theorem poisoned_anything (h : ∀ n : Nat, n - 1 + 1 = n) (bal : Nat) : bal > 10 ^ 30 :=
  (poisoned h).elim

/-! ## 2b.10 Quotients -/

-- two ledgers are the same if they agree on every balance they are asked about
structure Entry where
  who : Nat
  amt : Nat

def balanceOf (l : List Entry) (a : Nat) : Nat :=
  ((l.filter (·.who = a)).map (·.amt)).sum

def sameLedger (l₁ l₂ : List Entry) : Prop := ∀ a, balanceOf l₁ a = balanceOf l₂ a

def Ledger := Quot sameLedger

def Ledger.balance (l : Ledger) (a : Nat) : Nat :=
  Quot.lift (fun l => balanceOf l a) (fun _ _ h => h a) l

theorem order_is_irrelevant (x y : Entry) :
    (Quot.mk sameLedger [x, y] : Ledger) = Quot.mk sameLedger [y, x] := by
  apply Quot.sound
  intro a
  by_cases hx : x.who = a <;> by_cases hy : y.who = a <;>
    simp [balanceOf, hx, hy, Nat.add_comm]

/-! ## 2b.11 Decidability and proof by reflection -/

def allBelow (l : List Nat) (cap : Nat) : Bool := l.all (· < cap)

theorem allBelow_iff (l : List Nat) (cap : Nat) :
    allBelow l cap = true ↔ ∀ x ∈ l, x < cap := by
  simp [allBelow]

instance (l : List Nat) (cap : Nat) : Decidable (∀ x ∈ l, x < cap) :=
  decidable_of_iff _ (allBelow_iff l cap)

example : ∀ x ∈ [3, 1, 4, 1, 5], x < 10 := (allBelow_iff _ _).mp rfl
example : ∀ x ∈ [3, 1, 4, 1, 5], x < 10 := by decide

/-! ## 2b.12 From tactics to the kernel -/

theorem swap_and (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  constructor
  · exact h.2
  · exact h.1

/--
info: theorem NoSorry.M02b.swap_and : ∀ (P Q : Prop), P ∧ Q → Q ∧ P :=
fun P Q h => ⟨h.right, h.left⟩
-/
#guard_msgs in
#print swap_and

end NoSorry.M02b
