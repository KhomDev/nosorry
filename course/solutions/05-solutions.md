# Solutions · 05 ERC-20 invariants

Exercises: [05 · ERC-20 invariants](../05-erc20-invariants.md#exercises) · Compiled solutions: [`Solutions/M05.lean`](../../Solutions/M05.lean)

Try each exercise for at least 20 minutes first. A solution you read teaches far less than one you fight for. There is usually more than one correct proof: if yours is different and Lean accepts it, it is right.

These solutions use `move`, `setKey`, `sumOver`, `occ`, `ind`, `sumOver_shift`, `sumOver_ind` and `move_pointwise` from [`NoSorry/M05.lean`](../../NoSorry/M05.lean). The recipe for every ledger proof is the same: prove a *pointwise* equation `new x + out x = old x + in x`, push it through `sumOver_shift`, and collapse the `ind` sums with `sumOver_ind` and the `occ` hypothesis.

---

## 5.1 Postconditions

No: `move` truncates, so both equations hold even when `amt > b src`. The bound matters for *conservation* (`move_pointwise`), not for these postconditions. That difference is exactly the kind of fact a model makes visible.

```lean
theorem move_src (b : Address → Nat) (src dst : Address) (amt : Nat) (h : src ≠ dst) :
    move b src dst amt src = b src - amt := by
  simp [move, setKey, h]

theorem move_dst (b : Address → Nat) (src dst : Address) (amt : Nat) (h : src ≠ dst) :
    move b src dst amt dst = b dst + amt := by
  simp [move, setKey, Ne.symm h]
```

## 5.2 Frame conditions

Unfold, split the two `if`s, and in the success branch `simp` evaluates `move` at an address that is neither the source nor the destination.

```lean
theorem transfer_frame {s s' : Token} {ctx : Ctx} {dst x : Address} {amt : Nat}
    (h : transfer s ctx dst amt = .ok s') (hx1 : x ≠ ctx.sender) (hx2 : x ≠ dst) :
    s'.bal x = s.bal x ∧ s'.allow = s.allow := by
  unfold transfer at h
  split at h
  next => simp at h
  next =>
    split at h
    next => simp at h; subst h; exact ⟨by simp [move, setKey, hx1, hx2], rfl⟩
    next => simp at h
```

## 5.3 Minting

Minting adds `amt` at `dst` and nothing elsewhere, so the pointwise equation has `ind dst amt` on the *in* side. `occ dst accts = 1` turns `sumOver accts (ind dst amt)` into `amt`.

```lean
theorem sumOver_zero (l : List Address) : sumOver l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumOver, ih]

structure TokenO where
  owner  : Address
  bal    : Address → Nat
  supply : Nat

def mint (s : TokenO) (ctx : Ctx) (dst : Address) (amt : Nat) : Except String TokenO :=
  if ctx.sender = s.owner then
    if dst = 0 then .error "mint to the zero address"
    else .ok { s with bal := setKey s.bal dst (s.bal dst + amt), supply := s.supply + amt }
  else .error "not owner"

theorem mint_pointwise (b : Address → Nat) (dst : Address) (amt : Nat) (x : Address) :
    setKey b dst (b dst + amt) x + (fun _ => 0) x = b x + ind dst amt x := by
  by_cases h : x = dst
  · subst h; simp [setKey, ind]
  · simp [setKey, ind, h]

theorem mint_preserves_inv {s s' : TokenO} {ctx : Ctx} {dst : Address} {amt : Nat}
    (accts : List Address) (hocc : occ dst accts = 1)
    (hinv : sumOver accts s.bal = s.supply) (h : mint s ctx dst amt = .ok s') :
    sumOver accts s'.bal = s'.supply := by
  unfold mint at h
  split at h
  next =>
    split at h
    next => simp at h
    next =>
      simp at h; subst h
      show sumOver accts (setKey s.bal dst (s.bal dst + amt)) = s.supply + amt
      have key := sumOver_shift accts s.bal (setKey s.bal dst (s.bal dst + amt))
        (fun _ => 0) (ind dst amt) (mint_pointwise s.bal dst amt)
      rw [sumOver_ind, hocc, sumOver_zero] at key
      omega
  next => simp at h
```

## 5.4 Burning

Burning is the mirror image, and needs the balance check: without `amt ≤ b a` the pointwise equation is false. `burnNoCheck` shows what goes wrong: two holders with 5 each, a burn of 10 by one of them truncates their balance to 0 but cuts supply by 10, so the sum (5) no longer equals the supply (0).

```lean
def burn (s : TokenO) (ctx : Ctx) (amt : Nat) : Except String TokenO :=
  if amt ≤ s.bal ctx.sender then
    .ok { s with bal := setKey s.bal ctx.sender (s.bal ctx.sender - amt),
                 supply := s.supply - amt }
  else .error "burn amount exceeds balance"

theorem burn_pointwise (b : Address → Nat) (a amt : Nat) (hle : amt ≤ b a) (x : Address) :
    setKey b a (b a - amt) x + ind a amt x = b x + (fun _ => 0) x := by
  by_cases h : x = a
  · subst h; simp [setKey, ind]; omega
  · simp [setKey, ind, h]

theorem burn_preserves_inv {s s' : TokenO} {ctx : Ctx} {amt : Nat}
    (accts : List Address) (hocc : occ ctx.sender accts = 1)
    (hinv : sumOver accts s.bal = s.supply) (h : burn s ctx amt = .ok s') :
    sumOver accts s'.bal = s'.supply := by
  unfold burn at h
  split at h
  next hle =>
    simp at h; subst h
    show sumOver accts (setKey s.bal ctx.sender (s.bal ctx.sender - amt)) = s.supply - amt
    have key := sumOver_shift accts s.bal (setKey s.bal ctx.sender (s.bal ctx.sender - amt))
      (ind ctx.sender amt) (fun _ => 0) (burn_pointwise s.bal ctx.sender amt hle)
    rw [sumOver_ind, hocc, sumOver_zero] at key
    omega
  next => simp at h

def burnNoCheck (s : TokenO) (ctx : Ctx) (amt : Nat) : TokenO :=
  { s with bal := setKey s.bal ctx.sender (s.bal ctx.sender - amt), supply := s.supply - amt }

example : ∃ (s : TokenO) (ctx : Ctx) (amt : Nat),
    sumOver [1, 2] s.bal = s.supply ∧
    sumOver [1, 2] (burnNoCheck s ctx amt).bal ≠ (burnNoCheck s ctx amt).supply :=
  ⟨{ owner := 0, bal := fun a => if a = 1 ∨ a = 2 then 5 else 0, supply := 10 },
   { sender := 1 }, 10, by decide, by decide⟩
```

## 5.5 transferFrom with infinite approval

Three theorems: the sum is unchanged (the `move_pointwise` recipe with `hocc` matching source and destination), a finite allowance decreases by exactly `amt`, and no other allowance moves. The `MAX` case is why the second theorem needs `hlt`: an infinite approval does not decrease, by design.

```lean
def MAX : Nat := 2^256 - 1

def transferFrom (s : Token) (ctx : Ctx) (src dst : Address) (amt : Nat) :
    Except String Token :=
  let a := s.allow src ctx.sender
  if dst = 0 then .error "ERC20: transfer to the zero address"
  else if amt ≤ a ∧ amt ≤ s.bal src then
    let newAllow := if a = MAX then a else a - amt
    .ok { s with bal   := move s.bal src dst amt,
                 allow := fun o sp => if o = src ∧ sp = ctx.sender then newAllow
                                      else s.allow o sp }
  else .error "ERC20: insufficient allowance or balance"

theorem transferFrom_preserves_sum {s s' : Token} {ctx : Ctx} {src dst : Address} {amt : Nat}
    (accts : List Address) (hocc : occ src accts = occ dst accts)
    (h : transferFrom s ctx src dst amt = .ok s') :
    sumOver accts s'.bal = sumOver accts s.bal := by
  simp only [transferFrom] at h
  split at h
  next => simp at h
  next =>
    split at h
    next hc =>
      simp at h; subst h
      show sumOver accts (move s.bal src dst amt) = sumOver accts s.bal
      have key := sumOver_shift accts s.bal (move s.bal src dst amt)
        (ind src amt) (ind dst amt) (move_pointwise s.bal src dst amt hc.2)
      rw [sumOver_ind, sumOver_ind, hocc] at key
      omega
    next => simp at h

theorem transferFrom_allow {s s' : Token} {ctx : Ctx} {src dst : Address} {amt : Nat}
    (h : transferFrom s ctx src dst amt = .ok s') (hlt : s.allow src ctx.sender < MAX) :
    s'.allow src ctx.sender = s.allow src ctx.sender - amt := by
  simp only [transferFrom] at h
  split at h
  next => simp at h
  next =>
    split at h
    next =>
      simp at h; subst h
      have hne : s.allow src ctx.sender ≠ MAX := by omega
      simp [hne]
    next => simp at h

theorem transferFrom_other_allow {s s' : Token} {ctx : Ctx} {src dst : Address} {amt : Nat}
    (h : transferFrom s ctx src dst amt = .ok s') (o sp : Address)
    (hne : ¬ (o = src ∧ sp = ctx.sender)) :
    s'.allow o sp = s.allow o sp := by
  simp only [transferFrom] at h
  split at h
  next => simp at h
  next =>
    split at h
    next => simp at h; subst h; simp [hne]
    next => simp at h
```

## 5.6 Prove the bug

With source and destination equal, `moveCached` writes the debit and then overwrites it with the stale credit: a self-transfer of 30 from 100 ends at 130. This is the cached-balance bug from the module, as a kernel-checked PoC.

```lean
example : ∃ (b : Address → Nat) (a amt : Nat),
    amt ≤ b a ∧ sumOver [a] (moveCached b a a amt) ≠ sumOver [a] b :=
  ⟨fun _ => 100, 1, 30, by decide, by decide⟩
```

## 5.7 Compare-and-set approve

`approveIf 100 50` only applies if the allowance is still 100. After the spender front-runs with a spend of `amt`, the allowance is `100 - amt ≠ 100`, so the approval is a no-op and the spender cannot collect old plus new. The `0 < amt` hypothesis is what makes `100 - amt ≠ 100`.

```lean
inductive ACall' where
  | approve   (v : Nat)
  | approveIf (expected v : Nat)    -- sets v only if the allowance is still `expected`
  | spend     (amt : Nat)

def astep' (s : Allowance) : ACall' → Allowance
  | .approve v => { s with allowance := v }
  | .approveIf e v => if s.allowance = e then { s with allowance := v } else s
  | .spend amt =>
    if amt ≤ s.allowance then { allowance := s.allowance - amt, spent := s.spent + amt }
    else s

theorem approveIf_blocks_frontrun (amt : Nat) (h0 : 0 < amt) (h1 : amt ≤ 100) :
    (astep' (astep' before (.spend amt)) (.approveIf 100 50)).allowance = 100 - amt := by
  have hne : ¬ (100 - amt = 100) := by omega
  simp [astep', before, h1, hne]
```

## 5.8 Fee-on-transfer, quantified

`depositMeasured` credits what actually arrived, so its credit equation is `amt - tokenFee amt`. The naive vault credits `amt` but holds only `amt - amt / 100`; for `amt ≥ 100` the fee is at least 1 and credits exceed holdings.

```lean
theorem depositMeasured_credit (v : FVault) (amt : Nat) :
    (depositMeasured v amt).credited = v.credited + (amt - tokenFee amt) := by
  simp only [depositMeasured]
  omega

theorem depositNaive_breaks (amt : Nat) (h : 100 ≤ amt) :
    ¬ (depositNaive { held := 0, credited := 0 } amt).credited ≤
      (depositNaive { held := 0, credited := 0 } amt).held := by
  simp only [depositNaive, tokenFee]
  omega
```

---

Previous: [04 solutions](./04-solutions.md) · Next: [06 solutions](./06-solutions.md)
