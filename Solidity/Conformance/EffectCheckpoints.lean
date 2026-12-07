/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Solidity.Conformance.Effects
import Lean

open Lean Meta Elab Command
open Solidity.Conformance.Effects Solidity.Execution

private def defineClosed (name : Name) (value : Expr) : MetaM Expr := do
  let typ ← inferType value
  addDecl <| .defnDecl {
    name := name
    levelParams := []
    type := typ
    value := value
    hints := .regular 1
    safety := .safe }
  return mkConst name

/-- Normalize data fields while preserving the functional interpretation of memory.
    Proof terms and types are parameters, never recursive data to evaluate. -/
private partial def checkpointValue (e : Expr) : MetaM Expr := do
  if (← isType e) || (← isProof e) then return e
  let v ← whnf e
  let f := v.getAppFn
  let .const n _ := f | return v
  let .ctorInfo ctor ← getConstInfo n | return v
  let mut args := v.getAppArgs
  for index in [ctor.numParams:args.size] do
    args ← args.modifyM index checkpointValue
  return mkAppN f args

/-- Name each definitionally checked transition separately so that the kernel
    shares intermediate configurations. The supplied bound must be exact. -/
elab "capture_machine " label:ident c:term "," policy:num "," steps:num : command => do
  let pathName := (← getCurrNamespace) ++ label.getId
  liftTermElabM do
    let input ← Term.elabTermAndSynthesize c (some (mkConst ``Case))
    let mut config ← defineClosed (pathName ++ `start) (mkApp (mkConst ``closedStart) input)
    for k in [:steps.getNat] do
      let choice ← whnf (mkApp2 (mkConst ``selectedChoice) (mkNatLit policy.getNat) config)
      let call := mkApp2 (mkConst ``closedStep) choice config
      let outcome ← withTransparency .all (whnf call)
      let ctor := outcome.getAppFn
      unless ctor.isConstOf ``Progress.next || ctor.isConstOf ``Progress.done do
        throwError "nonterminal or suspended step {k}: {ctor}"
      let state := outcome.getAppArgs.back!
      let reduced ← withTransparency .all (checkpointValue state)
      let next ← defineClosed (pathName ++ Name.mkSimple ("c" ++ toString (k+1))) reduced
      let rhs := mkAppN ctor (outcome.getAppArgs.pop.push next)
      let proof ← mkEqRefl rhs
      let name := pathName ++ Name.mkSimple ("h" ++ toString k)
      addDecl <| .thmDecl {name, levelParams := [], type := ← mkEq call rhs, value := proof}
      config := next
      if ctor.isConstOf ``Progress.done then
        unless k+1 == steps.getNat do throwError "machine stopped after {k+1} steps"
        return
    throwError "machine has not terminated after {steps.getNat} steps"

/-- Assemble the checked step equations into the ordinary finite execution relation. -/
macro "closed_path " label:ident "," steps:num : term => do
  let n := steps.getNat
  if n == 0 then Macro.throwError "expected a nonempty machine path"
  let h (k : Nat) := mkIdentFrom label (label.getId ++ Name.mkSimple ("h" ++ toString k))
  let mut term ← `(Solidity.Execution.Executes.done $(h (n-1)))
  for k in [:n-1] do
    term ← `(Solidity.Execution.Executes.next $(h (n-2-k)) $term)
  return term
