/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Interaction.FunctionPruning

namespace Solidity.Conformance.FunctionPruningTests
open Contract.Interaction FunctionPruning

private def callee : Function := ⟨"used", [], [], []⟩
private def caller : Function := ⟨"entry", [], [], [.call [] "used" []]⟩
private def helpers := [callee, caller]
private def start : List Stmt := [.call [] "entry" []]

/-- Removing the indirectly reached callee changes the terminal result. -/
example (oracle : Oracle) (s : State) : (run oracle helpers 6 s start).isOk = true := by rfl
example (oracle : Oracle) (s : State) :
    (run oracle (retain (· != "used") helpers) 6 s start).isOk = false := by rfl

/-- Retaining a helper also obliges its complete body. -/
example : ¬ Closed (· != "used") caller.body := by
  intro h
  have use := h (.call [] "used" []) (List.Mem.head _)
  cases use with
  | local_ _ h => cases h
  | call _ _ _ h => cases h

end Solidity.Conformance.FunctionPruningTests
