/-
Lists every theorem in NoSorry.* and Solutions.* whose proof uses anything beyond
the three standard axioms. `sorryAx` or an unknown axiom fails the run; the
auxiliary axioms that `bv_decide` adds when it trusts its native LRAT check are
reported by name, because they put compiled code in the trusted base.
Run: lake env lean scripts/AxiomAudit.lean
-/
import Lean
import NoSorry
import Solutions

open Lean Elab Command

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isBvDecideNative (a : Name) : Bool :=
  (a.toString.splitOn "._native.bv_decide.").length > 1

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut failures : Array String := #[]
  let mut natives : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`NoSorry).isPrefixOf mod || (`Solutions).isPrefixOf mod do continue
    for n in env.header.moduleData[i]!.constNames do
      let some (ConstantInfo.thmInfo _) := env.find? n | continue
      if n.isInternal then continue
      checked := checked + 1
      let axs ← collectAxioms n
      for a in axs do
        if standardAxioms.contains a then continue
        if isBvDecideNative a then
          natives := natives.push s!"{n}"
        else
          failures := failures.push s!"{n} uses {a}"
  logInfo m!"theorems checked: {checked}"
  for t in natives.toList.eraseDups do
    logInfo m!"trusts native code (bv_decide): {t}"
  if failures.isEmpty then
    logInfo m!"axiom audit passed"
  else
    for f in failures do logError m!"{f}"

#audit_axioms
