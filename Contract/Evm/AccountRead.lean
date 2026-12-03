/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Interaction.CodeHash
import Contract.Evm.MessageOpcode

namespace Contract.Evm.MessageOpcode
open Contract.Interaction (Word)

/-- Account fields observed by Cancun BALANCE, EXTCODESIZE and EXTCODEHASH. -/
def Accounts.account (s : Accounts) (target : Address) : Contract.Interaction.Account :=
  ⟨BitVec.ofNat 256 (s.world.balances target), UInt64.ofNat (s.world.nonces target), s.world.code target⟩

def Accounts.accountFits (s : Accounts) (target : Address) : Bool :=
  s.world.balances target < 2^256 && s.world.nonces target < 2^64 && (s.world.code target).length < 2^256

/-- Observable source world at a foreign-call boundary. Account-width
    admissibility is separate from converting the target's Nat fields. -/
def Accounts.sourceWorld (s : Accounts) : Contract.Interaction.World := {
  storage := fun a => s.world.storage (a.setWidth 160)
  logs := s.world.logs, other := s.world.other, accounts := s.account, transient := s.transient }

inductive AccountRead where | balance | codeSize | codeHash

def AccountRead.opcode : AccountRead → UInt8 | .balance => 0x31 | .codeSize => 0x3b | .codeHash => 0x3f

def AccountRead.value (op : AccountRead) (s : Accounts) (address : Address) : Word :=
  let a := s.account address
  match op with
  | .balance => a.balance
  | .codeSize => BitVec.ofNat 256 a.code.length
  | .codeHash => a.codeHash

def AccountRead.source (op : AccountRead) (world : Contract.Interaction.World) (address : Word) : Word :=
  match op with
  | .balance => (world.account address).balance
  | .codeSize => world.codeSize address
  | .codeHash => world.codeHash address

theorem account_read_source (op : AccountRead) (s : Accounts) (world : Contract.Interaction.World)
    (represented : ∀ a, world.accounts a = s.account a) (address : Word) :
    op.value s (address.setWidth 160) = op.source world address := by
  cases op <;> simp [AccountRead.source, AccountRead.value, Contract.Interaction.World.codeSize,
    Contract.Interaction.World.codeHash, Contract.Interaction.World.account, represented]

/-- The access set belongs to the frame snapshot. On exceptional halt its
    caller recovers the entry snapshot through MessageCall.resume. -/
def AccountRead.step (op : AccountRead) (p : Parent) : Guarded.Step Parent Halt :=
  if p.machine.stack.length > 1024 then .fault else
  match p.machine.stack with
  | [] => .fault
  | operand :: rest =>
    let target := operand.setWidth 160
    if !p.accounts.accountFits target then .unsupported op.opcode else
    let cost := MessageCall.extraCost (p.accounts.warm target) false 0
    .next cost 0 {p with
      machine := {p.machine with pc := p.machine.pc + 1, stack := op.value p.accounts target :: rest}
      accounts := p.accounts.touch target}

theorem account_read_transition (op : AccountRead) (p : Parent) (operand : Word) (rest)
    (stack : p.machine.stack = operand :: rest) (bound : p.machine.stack.length ≤ 1024)
    (fits : p.accounts.accountFits (operand.setWidth 160) = true) :
    let target := operand.setWidth 160
    op.step p = .next (if p.accounts.warm target then 100 else 2600) 0
      {p with
        machine := {p.machine with pc := p.machine.pc+1, stack := op.value p.accounts target :: rest}
        accounts := p.accounts.touch target} := by
  dsimp only
  unfold AccountRead.step
  rw [ite_eq_right (Nat.not_lt.mpr bound), stack]
  simp [MessageCall.extraCost, fits]

end Contract.Evm.MessageOpcode
