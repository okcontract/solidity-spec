/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.MessageCallCost

namespace Solidity.Conformance.MessageCallTests
open Contract.Evm.MessageCall

example : quote 163 0 1000 0 true true = some ⟨0, 63⟩ := by decide
example : quote 164 0 1000 0 true true = some ⟨1, 63⟩ := by decide
example : quote 263 0 7 0 true true = some ⟨156, 7⟩ := by decide
example : quote 2600 0 1000 0 false false = some ⟨0, 0⟩ := by decide
example : admit 9000 0 1 0 0 1 true true true = .outOfGas := by decide
example : admit 9100 0 1 0 0 1 true true true = .writeInStaticContext := by decide
example : admit 9100 0 1 0 0 1 true true false = .skipped 2300 := by decide
example : admit 9100 0 1 1 0 1 true true false = .entered ⟨0, 2300⟩ := by decide
example : admit 34100 0 1024 1 0 1 true false false = .skipped 2300 := by decide
example : admit 34100 0 1023 1 0 1 true false false = .entered ⟨0, 2300⟩ := by decide

example : (resume () ⟨10, 3⟩ (.reverted [0xde] 4)).toOption.isNone := by decide
example : (resume () ⟨10, 3⟩ .unsupported).toOption.isNone := by decide
example : (resume () ⟨10, 3⟩ .exhausted).toOption.isNone := by decide
example : ((resume 7 ⟨10, 3⟩ .exceptional).toOption.map (fun r => (r.success, r.state, r.returnData, r.gas))) =
    some (false, 7, [], 10) := by decide

example : Ranges.cost ⟨-1, 0, -1, 0⟩ 0 = 0 := by decide
example : Ranges.cost ⟨31, 2, 32, 1⟩ 0 = 6 := by decide
example : Ranges.cost ⟨31, 2, 64, 1⟩ 0 = 9 := by decide
example : admitRanges ⟨31, 2, 32, 1⟩ 0 105 0 0 0 0 true true false = .outOfGas := by decide
example : admitRanges ⟨31, 2, 32, 1⟩ 0 106 0 0 0 0 true true false = .entered ⟨0, 0⟩ := by decide

end Solidity.Conformance.MessageCallTests
