/-
Module 7b: The theory of verification. Text: course/07b-verification-theory.md.
-/
namespace NoSorry.M07b

/-! ## 7b.1 Transition systems -/

structure System (σ : Type) where
  init : σ → Prop
  next : σ → σ → Prop

inductive System.Reach {σ : Type} (M : System σ) : σ → Prop where
  | init {s} (h : M.init s) : M.Reach s
  | step {s s'} (h : M.Reach s) (n : M.next s s') : M.Reach s'

def System.Invariant {σ : Type} (M : System σ) (P : σ → Prop) : Prop := ∀ s, M.Reach s → P s

structure System.Inductive {σ : Type} (M : System σ) (I : σ → Prop) : Prop where
  init : ∀ s, M.init s → I s
  next : ∀ s s', I s → M.next s s' → I s'

theorem System.Inductive.invariant {σ : Type} {M : System σ} {I : σ → Prop}
    (h : M.Inductive I) : M.Invariant I := by
  intro s hs
  induction hs with
  | init h0 => exact h.init _ h0
  | step _ n ih => exact h.next _ _ ih n

/-! ## 7b.2 Every true invariant has an inductive strengthening -/

theorem invariant_iff_strengthening {σ : Type} (M : System σ) (P : σ → Prop) :
    M.Invariant P ↔ ∃ I, M.Inductive I ∧ ∀ s, I s → P s := by
  constructor
  · intro h
    exact ⟨M.Reach, ⟨fun _ => .init, fun _ _ hs n => .step hs n⟩, h⟩
  · intro ⟨I, hI, hIP⟩ s hs
    exact hIP s (hI.invariant s hs)

-- a sale that sells in lots of 10
def lots : System Nat where
  init := fun sold => sold = 0
  next := fun sold sold' => sold' = sold + 10

-- true, but not inductive: 95 is a counterexample to induction
theorem not_inductive : ¬ lots.Inductive (fun sold => sold ≠ 105) :=
  fun h => h.next 95 105 (by decide) rfl rfl

theorem lots_inductive : lots.Inductive (fun sold => sold % 10 = 0) where
  init := by intro s h; simp only [lots] at h; omega
  next := by intro s s' h n; simp only [lots] at n; omega

theorem never_105 : lots.Invariant (fun sold => sold ≠ 105) :=
  (invariant_iff_strengthening _ _).mpr ⟨_, lots_inductive, by intro s h; omega⟩

/-! ## 7b.3 Safety and liveness -/

abbrev Trace (σ : Type) := Nat → σ

def Agree {σ : Type} (n : Nat) (t u : Trace σ) : Prop := ∀ i, i < n → t i = u i

-- a violation is visible after finitely many steps, and nothing later repairs it
def Safety {σ : Type} (P : Trace σ → Prop) : Prop :=
  ∀ t, ¬ P t → ∃ n, ∀ u, Agree n t u → ¬ P u

-- every finite history can still be continued into a good trace
def Liveness {σ : Type} (P : Trace σ → Prop) : Prop :=
  ∀ t n, ∃ u, Agree n t u ∧ P u

def Always {σ : Type} (p : σ → Prop) : Trace σ → Prop := fun t => ∀ i, p (t i)
def Eventually {σ : Type} (p : σ → Prop) : Trace σ → Prop := fun t => ∃ i, p (t i)

theorem always_safety {σ : Type} (p : σ → Prop) : Safety (Always p) := by
  intro t ht
  obtain ⟨i, hi⟩ := Classical.not_forall.mp ht
  exact ⟨i + 1, fun u hu hall => hi (hu i (Nat.lt_succ_self i) ▸ hall i)⟩

theorem eventually_liveness {σ : Type} (p : σ → Prop) (w : σ) (hw : p w) :
    Liveness (Eventually p) := by
  intro t n
  refine ⟨fun i => if i < n then t i else w, ?_, n, by simpa using hw⟩
  intro i hi
  simp [hi]

theorem eventually_not_safety {σ : Type} (p : σ → Prop) (good bad : σ)
    (hg : p good) (hb : ¬ p bad) : ¬ Safety (Eventually p) := by
  intro h
  obtain ⟨n, hn⟩ := h (fun _ => bad) (fun ⟨_, hi⟩ => hb hi)
  obtain ⟨u, hu, hp⟩ := eventually_liveness p good hg (fun _ => bad) n
  exact hn u hu hp

-- Alpern and Schneider: every property is a safety property and a liveness property
def Closure {σ : Type} (P : Trace σ → Prop) : Trace σ → Prop :=
  fun t => ∀ n, ∃ u, Agree n t u ∧ P u

theorem closure_safety {σ : Type} (P : Trace σ → Prop) : Safety (Closure P) := by
  intro t ht
  obtain ⟨n, hn⟩ := Classical.not_forall.mp ht
  refine ⟨n, fun u hu hc => hn ?_⟩
  obtain ⟨v, hv, hP⟩ := hc n
  exact ⟨v, fun i hi => (hu i hi).trans (hv i hi), hP⟩

theorem rest_liveness {σ : Type} (P : Trace σ → Prop) :
    Liveness (fun t => P t ∨ ¬ Closure P t) := by
  intro t n
  by_cases h : ∃ u, Agree n t u ∧ P u
  · obtain ⟨u, hu, hP⟩ := h
    exact ⟨u, hu, .inl hP⟩
  · exact ⟨t, fun _ _ => rfl, .inr (fun hc => h (hc n))⟩

theorem decomposition {σ : Type} (P : Trace σ → Prop) (t : Trace σ) :
    P t ↔ Closure P t ∧ (P t ∨ ¬ Closure P t) := by
  constructor
  · exact fun h => ⟨fun _ => ⟨t, fun _ _ => rfl, h⟩, .inl h⟩
  · rintro ⟨hc, h | h⟩
    · exact h
    · exact absurd hc h

/-! ## 7b.4 Frozen funds: safe, and useless -/

inductive System.Steps {σ : Type} (M : System σ) : σ → σ → Prop where
  | refl {s} : M.Steps s s
  | tail {s t u} (h : M.Steps s t) (n : M.next t u) : M.Steps s u

-- from every reachable state, a good state can still be reached
def System.CanAlways {σ : Type} (M : System σ) (p : σ → Prop) : Prop :=
  ∀ s, M.Reach s → ∃ s', M.Steps s s' ∧ p s'

structure Safe where
  bal    : Nat
  cash   : Nat
  paused : Bool

inductive SafeStep : Safe → Safe → Prop where
  | deposit {s} (n : Nat) (h : s.paused = false) :
      SafeStep s { s with bal := s.bal + n, cash := s.cash + n }
  | withdraw {s} (n : Nat) (h : s.paused = false) (hn : n ≤ s.bal) :
      SafeStep s { s with bal := s.bal - n, cash := s.cash - n }
  | pause {s} : SafeStep s { s with paused := true }

def pausable : System Safe where
  init := fun s => s.bal = 0 ∧ s.cash = 0 ∧ s.paused = false
  next := SafeStep

theorem pausable_solvent : pausable.Invariant (fun s => s.bal = s.cash) := by
  apply System.Inductive.invariant
  constructor
  · intro s ⟨hb, hc, _⟩; omega
  · intro s s' h n
    cases n <;> simp_all

theorem paused_stuck {s s' : Safe} (h : pausable.Steps s s') (hp : s.paused = true) :
    s'.paused = true ∧ s'.bal = s.bal := by
  induction h with
  | refl => exact ⟨hp, rfl⟩
  | tail _ n ih =>
    cases n with
    | deposit n h => simp [ih.1] at h
    | withdraw n h => simp [ih.1] at h
    | pause => exact ⟨rfl, ih.2⟩

theorem funds_can_freeze : ¬ pausable.CanAlways (fun s => s.bal = 0) := by
  intro h
  have r0 : pausable.Reach ⟨0, 0, false⟩ := .init ⟨rfl, rfl, rfl⟩
  have r1 : pausable.Reach ⟨5, 5, false⟩ := .step r0 (.deposit 5 rfl)
  have r2 : pausable.Reach ⟨5, 5, true⟩ := .step r1 .pause
  obtain ⟨s', hs, hz⟩ := h _ r2
  have := (paused_stuck hs rfl).2
  simp_all

/-! ## 7b.5 Refinement -/

structure Simulation {σ α : Type} (C : System σ) (A : System α) (R : σ → α → Prop) : Prop where
  init : ∀ c, C.init c → ∃ a, A.init a ∧ R c a
  next : ∀ c c' a, R c a → C.next c c' → ∃ a', (A.next a a' ∨ a' = a) ∧ R c' a'

theorem Simulation.reach {σ α : Type} {C : System σ} {A : System α} {R : σ → α → Prop}
    (h : Simulation C A R) {c : σ} (hc : C.Reach c) : ∃ a, A.Reach a ∧ R c a := by
  induction hc with
  | init h0 =>
    obtain ⟨a, ha, hR⟩ := h.init _ h0
    exact ⟨a, .init ha, hR⟩
  | step _ n ih =>
    obtain ⟨a, ha, hR⟩ := ih
    obtain ⟨a', hs, hR'⟩ := h.next _ _ _ hR n
    cases hs with
    | inl hn => exact ⟨a', .step ha hn, hR'⟩
    | inr he => exact ⟨a', he ▸ ha, hR'⟩

theorem Simulation.transfer {σ α : Type} {C : System σ} {A : System α} {R : σ → α → Prop}
    (h : Simulation C A R) {I : α → Prop} {J : σ → Prop} (hI : A.Invariant I)
    (hJ : ∀ c a, R c a → I a → J c) : C.Invariant J := by
  intro c hc
  obtain ⟨a, ha, hR⟩ := h.reach hc
  exact hJ c a hR (hI a ha)

-- specification: one number, capped at 1000
inductive SpecStep : Nat → Nat → Prop where
  | deposit {b} (n : Nat) (h : b + n ≤ 1000) : SpecStep b (b + n)
  | withdraw {b} (n : Nat) (h : n ≤ b) : SpecStep b (b - n)

def spec : System Nat := { init := fun b => b = 0, next := SpecStep }

-- implementation: two running totals, plus a housekeeping call
structure Totals where
  inn : Nat
  out : Nat

inductive ImplStep : Totals → Totals → Prop where
  | deposit {t} (n : Nat) (h : t.inn - t.out + n ≤ 1000) : ImplStep t { t with inn := t.inn + n }
  | withdraw {t} (n : Nat) (h : n ≤ t.inn - t.out) : ImplStep t { t with out := t.out + n }
  | compact {t} : ImplStep t { inn := t.inn - t.out, out := 0 }

def impl : System Totals := { init := fun t => t.inn = 0 ∧ t.out = 0, next := ImplStep }

def Rel (t : Totals) (b : Nat) : Prop := t.inn = b + t.out

theorem impl_refines_spec : Simulation impl spec Rel where
  init := fun t ⟨hi, ho⟩ => ⟨0, rfl, by simp [Rel, hi, ho]⟩
  next := by
    intro t t' b hR hn
    simp only [Rel] at hR
    cases hn with
    | deposit n h => exact ⟨b + n, .inl (.deposit n (by omega)), by simp only [Rel]; omega⟩
    | withdraw n h => exact ⟨b - n, .inl (.withdraw n (by omega)), by simp only [Rel]; omega⟩
    | compact => exact ⟨b, .inr rfl, by simp only [Rel]; omega⟩

theorem spec_capped : spec.Invariant (fun b => b ≤ 1000) := by
  apply System.Inductive.invariant
  constructor
  · intro b h; simp only [spec] at h; omega
  · intro b b' h n
    cases n <;> omega

-- proved for one number, inherited by the implementation
theorem impl_capped : impl.Invariant (fun t => t.inn - t.out ≤ 1000) :=
  impl_refines_spec.transfer spec_capped (by intro t b hR hb; simp only [Rel] at hR; omega)

/-! ## 7b.6 Hyperproperties: comparing runs -/

def feeDown (a : Nat) : Nat := a * 30 / 10000
def feeUp   (a : Nat) : Nat := (a * 30 + 9999) / 10000

-- splitting a trade never costs more when fees round down, and can cost less
theorem feeDown_split (a b : Nat) : feeDown a + feeDown b ≤ feeDown (a + b) := by
  unfold feeDown; omega
theorem feeDown_evasion : ∃ a b, feeDown a + feeDown b = 0 ∧ feeDown (a + b) = 1 :=
  ⟨333, 333, by decide⟩
-- rounding up removes the incentive
theorem feeUp_split (a b : Nat) : feeUp (a + b) ≤ feeUp a + feeUp b := by
  unfold feeUp; omega

structure Market where
  spot : Nat      -- anyone can move this within one transaction
  twap : Nat      -- an average over past blocks

-- two states an attacker can choose between: same history, different spot price
def SameHistory (m m' : Market) : Prop := m.twap = m'.twap

def NonInterfering (limit : Market → Nat) : Prop :=
  ∀ m m', SameHistory m m' → limit m = limit m'

def spotLimit (collateral : Nat) (m : Market) : Nat := collateral * m.spot / 2
def twapLimit (collateral : Nat) (m : Market) : Nat := collateral * m.twap / 2

theorem twap_noninterfering (c : Nat) : NonInterfering (twapLimit c) := by
  intro m m' h
  simp only [SameHistory] at h
  simp [twapLimit, h]

theorem spot_interferes : ¬ NonInterfering (spotLimit 100) := by
  intro h
  have := h ⟨1, 1⟩ ⟨50, 1⟩ rfl
  simp [spotLimit] at this

/-! ## 7b.7 What no tool can do -/

-- `analyse c x` claims to decide `halts c x`. If the language can run the analyser on a
-- program's own code and then do the opposite, the claim is false.
theorem no_perfect_analyser {Code : Type} (halts : Code → Code → Prop)
    (analyse : Code → Code → Bool)
    (contrary : ∃ d, ∀ c, halts d c ↔ analyse c c = false) :
    ¬ ∀ c x, analyse c x = true ↔ halts c x := by
  intro h
  obtain ⟨d, hd⟩ := contrary
  have h1 := h d d
  have h2 := hd d
  cases ha : analyse d d <;> simp_all

/-! ## 7b.8 Bounded model checking -/

def moves (s : Nat) : List Nat := [s + 3, s * 2]

def explore : Nat → List Nat → List Nat
  | 0,     frontier => frontier
  | k + 1, frontier => frontier ++ explore k (frontier.flatMap moves)

def safeUpTo (k : Nat) : Bool := (explore k [1]).all (· ≤ 30)

#eval safeUpTo 3      -- true
#eval safeUpTo 4      -- false
#eval (explore 4 [1]).find? (· > 30)   -- some 32

/-! ## 7b.9 Abstract interpretation: sound, and sometimes wrong -/

structure Itv where
  lo : Nat
  hi : Nat
  deriving Repr

def Itv.Has (i : Itv) (x : Nat) : Prop := i.lo ≤ x ∧ x ≤ i.hi
def Itv.add (i j : Itv) : Itv := ⟨i.lo + j.lo, i.hi + j.hi⟩
def Itv.sub (i j : Itv) : Itv := ⟨i.lo - j.hi, i.hi - j.lo⟩

theorem Itv.add_sound {i j : Itv} {x y : Nat} (hx : i.Has x) (hy : j.Has y) :
    (i.add j).Has (x + y) := by
  simp only [Has, add] at *; omega

theorem Itv.sub_sound {i j : Itv} {x y : Nat} (hx : i.Has x) (hy : j.Has y) :
    (i.sub j).Has (x - y) := by
  simp only [Has, sub] at *; omega

-- the analysis cannot see that both operands are the same variable
#eval Itv.sub ⟨0, 10⟩ ⟨0, 10⟩     -- { lo := 0, hi := 10 }
example (x : Nat) : x - x = 0 := Nat.sub_self x

/-! ## 7b.10 Environments: an invariant must survive other people -/

structure Holdings where
  recorded : Nat      -- what the contract's own books say
  actual   : Nat      -- token.balanceOf(address(this))

inductive Ours : Holdings → Holdings → Prop where
  | deposit {h} (n : Nat) : Ours h { recorded := h.recorded + n, actual := h.actual + n }

inductive Env : Holdings → Holdings → Prop where
  | donate {h} (n : Nat) : Env h { h with actual := h.actual + n }

def withEnv {σ : Type} (init : σ → Prop) (ours env : σ → σ → Prop) : System σ where
  init := init
  next := fun s s' => ours s s' ∨ env s s'

theorem invariant_with_env {σ : Type} {init : σ → Prop} {ours env : σ → σ → Prop} {I : σ → Prop}
    (h0 : ∀ s, init s → I s) (hours : ∀ s s', I s → ours s s' → I s')
    (stable : ∀ s s', I s → env s s' → I s') : (withEnv init ours env).Invariant I := by
  apply System.Inductive.invariant
  exact ⟨h0, fun s s' hI n => n.elim (hours s s' hI) (stable s s' hI)⟩

def opened (h : Holdings) : Prop := h.recorded = 0 ∧ h.actual = 0

theorem covered : (withEnv opened Ours Env).Invariant (fun h => h.recorded ≤ h.actual) := by
  apply invariant_with_env
  · intro s ⟨h1, h2⟩; omega
  · intro s s' h n; cases n; simp only; omega
  · intro s s' h n; cases n; simp only; omega

theorem equality_breaks :
    ¬ (withEnv opened Ours Env).Invariant (fun h => h.recorded = h.actual) := by
  intro h
  have := h ⟨0, 1⟩ (.step (.init (s := ⟨0, 0⟩) ⟨rfl, rfl⟩) (.inr (.donate 1)))
  simp at this

/-! ## 7b.11 Testing a specification -/

abbrev Pair := Nat × Nat      -- (sender's balance, recipient's balance)

def Conserves (f : Pair → Nat → Pair) : Prop :=
  ∀ p n, n ≤ p.1 → (f p n).1 + (f p n).2 = p.1 + p.2

def Moves (f : Pair → Nat → Pair) : Prop :=
  ∀ p n, n ≤ p.1 → (f p n).1 + n = p.1 ∧ (f p n).2 = p.2 + n

def send      (p : Pair) (n : Nat) : Pair := (p.1 - n, p.2 + n)
def sendNoop  (p : Pair) (_ : Nat) : Pair := p
def sendTwice (p : Pair) (n : Nat) : Pair := (p.1 - n, p.2 + 2 * n)

theorem send_moves : Moves send := fun _ _ h => ⟨Nat.sub_add_cancel h, rfl⟩

-- conservation kills one mutant and lets the other live
theorem twice_killed : ¬ Conserves sendTwice := by
  intro h; have := h (1, 0) 1 (by decide); simp [sendTwice] at this
theorem noop_survives : Conserves sendNoop := fun _ _ _ => rfl
-- the stronger specification kills it
theorem noop_killed : ¬ Moves sendNoop := by
  intro h; have := h (1, 0) 1 (by decide); simp [sendNoop] at this

-- a vacuous theorem: no `n` meets both hypotheses
theorem looks_strong (n bal : Nat) (h₁ : n > bal) (h₂ : n ≤ bal) : bal = 10 ^ 30 := by omega

end NoSorry.M07b
