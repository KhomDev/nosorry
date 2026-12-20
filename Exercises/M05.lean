/-
Module 5 exercises. Replace every `sorry`. Solutions: Solutions/M05.lean.
-/
import NoSorry.M05

namespace Exercises.M05
open NoSorry.M05

-- 5.1 ★ Postconditions
theorem move_src (b : Address → Nat) (src dst : Address) (amt : Nat) (h : src ≠ dst) :
    move b src dst amt src = b src - amt := sorry

theorem move_dst (b : Address → Nat) (src dst : Address) (amt : Nat) (h : src ≠ dst) :
    move b src dst amt dst = b dst + amt := sorry

-- 5.2 ★★ Frame conditions
theorem transfer_frame {s s' : Token} {ctx : Ctx} {dst x : Address} {amt : Nat}
    (h : transfer s ctx dst amt = .ok s') (hx1 : x ≠ ctx.sender) (hx2 : x ≠ dst) :
    s'.bal x = s.bal x ∧ s'.allow = s.allow := sorry

-- 5.3 ★★ Minting
structure TokenO where
  owner  : Address
  bal    : Address → Nat
  supply : Nat

def mint (s : TokenO) (ctx : Ctx) (dst : Address) (amt : Nat) : Except String TokenO := sorry

theorem mint_preserves_inv {s s' : TokenO} {ctx : Ctx} {dst : Address} {amt : Nat}
    (accts : List Address) (hocc : occ dst accts = 1)
    (hinv : sumOver accts s.bal = s.supply) (h : mint s ctx dst amt = .ok s') :
    sumOver accts s'.bal = s'.supply := sorry

-- 5.4 ★★ Burning
def burn (s : TokenO) (ctx : Ctx) (amt : Nat) : Except String TokenO := sorry

theorem burn_preserves_inv {s s' : TokenO} {ctx : Ctx} {amt : Nat}
    (accts : List Address) (hocc : occ ctx.sender accts = 1)
    (hinv : sumOver accts s.bal = s.supply) (h : burn s ctx amt = .ok s') :
    sumOver accts s'.bal = s'.supply := sorry

-- 5.5 ★★★ transferFrom with infinite approval
def MAX : Nat := 2^256 - 1

def transferFrom (s : Token) (ctx : Ctx) (src dst : Address) (amt : Nat) :
    Except String Token := sorry

theorem transferFrom_preserves_sum {s s' : Token} {ctx : Ctx} {src dst : Address} {amt : Nat}
    (accts : List Address) (hocc : occ src accts = occ dst accts)
    (h : transferFrom s ctx src dst amt = .ok s') :
    sumOver accts s'.bal = sumOver accts s.bal := sorry

theorem transferFrom_allow {s s' : Token} {ctx : Ctx} {src dst : Address} {amt : Nat}
    (h : transferFrom s ctx src dst amt = .ok s') (hlt : s.allow src ctx.sender < MAX) :
    s'.allow src ctx.sender = s.allow src ctx.sender - amt := sorry

theorem transferFrom_other_allow {s s' : Token} {ctx : Ctx} {src dst : Address} {amt : Nat}
    (h : transferFrom s ctx src dst amt = .ok s') (o sp : Address)
    (hne : ¬ (o = src ∧ sp = ctx.sender)) :
    s'.allow o sp = s.allow o sp := sorry

-- 5.6 ★★★ Prove the bug
example : ∃ (b : Address → Nat) (a amt : Nat),
    amt ≤ b a ∧ sumOver [a] (moveCached b a a amt) ≠ sumOver [a] b := sorry

-- 5.7 ★★ Compare-and-set approve
inductive ACall' where
  | approve   (v : Nat)
  | approveIf (expected v : Nat)    -- sets v only if the allowance is still `expected`
  | spend     (amt : Nat)

def astep' (s : Allowance) : ACall' → Allowance := sorry

theorem approveIf_blocks_frontrun (amt : Nat) (h0 : 0 < amt) (h1 : amt ≤ 100) :
    (astep' (astep' before (.spend amt)) (.approveIf 100 50)).allowance = 100 - amt := sorry

-- 5.8 ★★ Fee-on-transfer
theorem depositMeasured_credit (v : FVault) (amt : Nat) :
    (depositMeasured v amt).credited = v.credited + (amt - tokenFee amt) := sorry

theorem depositNaive_breaks (amt : Nat) (h : 100 ≤ amt) :
    ¬ (depositNaive { held := 0, credited := 0 } amt).credited ≤
      (depositNaive { held := 0, credited := 0 } amt).held := sorry

end Exercises.M05
