/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.MessageExecution
namespace Solidity.Conformance.MessageOpcodeTests
open Contract.Evm Contract.Evm.MessageOpcode

def accounts (code : List UInt8) : Accounts :=
  ⟨{code := fun _ => code}, ⟨fun _ _ => 0, fun _ _ => false, 0⟩, fun _ => false⟩

def status : MessageCall.Exit Accounts → String
  | .returned .. => "return" | .reverted .. => "revert" | .exceptional => "exceptional"
  | .unsupported => "unsupported" | .exhausted => "exhausted"

def invokeCode (target : Address) (code : List UInt8) (fuel gas : Nat) :=
  executeMessage fuel ⟨accounts code, 100, target, 0, [], 0, false, gas⟩

example : status (invokeCode 10 [] 1 0) = "unsupported" := by decide +kernel
example : status (invokeCode 11 [] 1 0) = "return" := by decide +kernel
example : status (invokeCode 11 [] 0 0) = "exhausted" := by decide +kernel
example : status (invokeCode 11 [0x5a, 0x00] 3 1) = "exceptional" := by decide +kernel
example : status (invokeCode 11 [0xf1] 2 3000) = "exceptional" := by decide +kernel
example : status (invokeCode 11 [0xf4] 2 3000) = "unsupported" := by decide +kernel

-- Even a zero-sized read one byte beyond the return buffer halts the frame.
def copyStatus (first : Nat) : Bool :=
  match copyReturn {stack := [0, BitVec.ofNat 256 first, 0]} [0xaa] with
  | .next _ _ => true | _ => false
example : copyStatus 1 = true ∧ copyStatus 2 = false := by decide +kernel

-- GAS pushes the remaining gas after its own two-gas charge.
def observed (run : MessageCall.Exit Accounts) : Option (List UInt8 × Nat) :=
  match run with | .returned _ bytes gas => some (bytes,gas) | _ => none
example : observed (invokeCode 11 [0x5a,0x5f,0x52,0x60,0x20,0x5f,0xf3] 7 30) =
    some (Contract.Interaction.wordBytes 28, 15) := by decide +kernel

end Solidity.Conformance.MessageOpcodeTests
