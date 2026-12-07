/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.MessageExecution

namespace Contract.Evm.MessageOpcode
open MessageCall (Exit)

/-- The constructor has already received the incoming value and may have
    modified storage and transaction state. Apply the existing Cancun
    runtime-code checks and deposit charge to that reached world. -/
def deposit (before : Accounts) (ctx : Contract.Context) : Exit Accounts → Exit Accounts
  | .returned reached bytes gas =>
    let installed := finishDeployment before.world reached.world ctx {} (.finished gas (.returned bytes))
    if installed.status == .returned then
      .returned {reached with world := installed.world} bytes installed.gasRemaining
    else .exceptional
  | .reverted bytes gas => .reverted bytes gas
  | .exceptional => .exceptional
  | .exhausted => .exhausted
  | .unsupported => .unsupported

/-- Admitted creation frame after intrinsic gas, funds and depth checks,
    address selection and warming. Constructor arguments are part of the
    executable image. The new account
    has nonce one and empty runtime code throughout its constructor. -/
def createMessage (fuel : Nat) (image : List UInt8) (entry : Accounts) (ctx : Contract.Context)
    (_fresh : Fresh entry.world ctx.self) (value : Contract.Interaction.Word) (depth gas : Nat) : Exit Accounts :=
  if 49152 < image.length then .exceptional else
  let prepared := (entry.world.prepare ctx.self).transfer ctx.caller ctx.self value
  let invocation : Invocation := ⟨⟨ctx.self, depth, false⟩, ctx.caller, ⟨[], value⟩⟩
  deposit entry ctx (runCode fuel image invocation ⟨{}, {entry with world := prepared}, gas, []⟩)

theorem deposit_out_of_gas (before reached : Accounts) (ctx : Contract.Context) (bytes : List UInt8)
    (gas : Nat) (short : gas < 200 * bytes.length) :
    deposit before ctx (.returned reached bytes gas) = .exceptional := by
  simp [deposit, finishDeployment, Nat.not_le.mpr short]

theorem rejected_prefix_restores (before reached : Accounts) (ctx : Contract.Context) (bytes : List UInt8)
    (gas : Nat) (budget : MessageCall.Budget) (prefixByte : bytes.head? = some 0xef) :
    MessageCall.resume before budget (deposit before ctx (.returned reached bytes gas)) =
      .ok ⟨false,before,[],budget.retained⟩ := by
  simp [deposit, finishDeployment, prefixByte, MessageCall.resume]

theorem deposit_reverted (entry : Accounts) (ctx : Contract.Context) (bytes : List UInt8) (gas : Nat) :
    deposit entry ctx (.reverted bytes gas) = .reverted bytes gas := rfl

end Contract.Evm.MessageOpcode
