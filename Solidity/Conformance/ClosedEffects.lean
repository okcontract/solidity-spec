/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Solidity.Conformance.EffectCheckpoints
open Solidity.Conformance.Effects Contract.Interaction
namespace Solidity.Conformance.ClosedEffects
set_option maxRecDepth 100000
set_option maxHeartbeats 90000000
def loopBody := forContinueBreak.body
def aliasingBody := aliasedAddition.body
theorem pairedLoop : pureBody loopBody = some forContinueBreak := rfl
theorem pairedAlias : pureBody aliasingBody = some aliasedAddition := rfl

example : pureBody (loopBody ++ " return 6;") = none := rfl
example : pureBody (aliasingBody ++ " ") = none := rfl

private theorem ok_of_completed (result : Solidity.Aggregates.Result Unit) (completed : result.toOption.isSome = true) :
    result = .ok () := by
  cases result with
  | error e => cases completed
  | ok x => cases x; rfl

theorem admitsLoop : pureAdmission forContinueBreak := by
  refine ⟨11, ?_⟩
  apply ok_of_completed
  decide +kernel
theorem admitsAlias : pureAdmission aliasedAddition := by
  refine ⟨13, ?_⟩
  apply ok_of_completed
  decide +kernel

capture_machine AliasL aliasedAddition, 0, 48
theorem leftFirst : PermitsPure aliasingBody false [78, 72, 123, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17] := by
  apply permitsRun _ aliasedAddition _ _ AliasL.c48 pairedAlias admitsAlias
  · exact closed_path AliasL, 48
  · rfl

capture_machine AliasR aliasedAddition, 5, 54
theorem rightFirst : PermitsPure aliasingBody true [128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  apply permitsRun _ aliasedAddition _ _ AliasR.c54 pairedAlias admitsAlias
  · exact closed_path AliasR, 54
  · rfl

capture_machine Loop forContinueBreak, 0, 274
theorem loopResult : PermitsPure loopBody true [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] := by
  apply permitsRun _ forContinueBreak _ _ Loop.c274 pairedLoop admitsLoop
  · exact closed_path Loop, 274
  · rfl

end Solidity.Conformance.ClosedEffects
