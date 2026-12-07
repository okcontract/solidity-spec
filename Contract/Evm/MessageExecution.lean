/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.InstalledMessage
import Contract.Evm.AccountRead

namespace Contract.Evm.MessageOpcode
open Contract.Interaction (Word)
open MessageCall (Exit)

/-- Frame-local context for code executing at the current address. -/
structure Invocation where
  ctx : Context
  caller : Address
  input : Input

private def machineStep (p : Parent) (result : Evm.Step) : Guarded.Step Parent Halt :=
  match result with
  | .next cost m => .next cost 0 {p with machine := m}
  | .halt cost halt => .halt cost halt
  | .unsupported op => .unsupported op
  | .fault => .fault

/-- EIP-211 uses unbounded addition for the returndata range check; in
    particular the start of a zero-length read may equal the buffer end. -/
def copyReturn (s : Machine) (bytes : List UInt8) : Evm.Step :=
  match s.stack with
  | out :: first :: size :: rest =>
    if bytes.length < first.toNat + size.toNat then .fault else
    .next (3 + 3 * ((size.toNat + 31) / 32) + expansionCost s.memoryWords out.toNat size.toNat)
      {s with
        pc := s.pc + 1
        stack := rest
        memory := s.memory.write out.toNat ((bytes.drop first.toNat).take size.toNat)
        memoryWords := expandedWords s.memoryWords out.toNat size.toNat}
  | _ => .fault

/-- Import the checked storage transition. Publish its new world and slot
    warmth before running the next opcode, which may reenter this account. -/
private def storageStep (code : List UInt8) (i : Invocation) (p : Parent) : Guarded.Step Parent Halt :=
  let a := i.ctx.self
  let world := p.accounts.world
  let tx := p.accounts.tx
  let slotState : Stateful.State := {machine := p.machine, storage := world.storage a, warm := tx.warm a, refund := tx.refund}
  match Stateful.step code i.input ⟨tx.original a, i.ctx.isStatic⟩ slotState with
  | .next cost guard s => .next cost guard {p with
      machine := s.machine
      accounts := {p.accounts with world := Stateful.World.store world a s.storage, tx := tx.commit a s}}
  | .halt cost h => .halt cost h.halt
  | .fault => .fault
  | .unsupported op => .unsupported op

/-- EIP-1153 charges one hundred gas. TSTORE can execute below the SSTORE
    stipend threshold. Static messages may read their owner's transient slots. -/
def transientStep (store : Bool) (i : Invocation) (p : Parent) : Guarded.Step Parent Halt :=
  let s := p.machine
  if s.stack.length > 1024 then .fault else
  match store, s.stack with
  | false, key :: rest =>
    .next 100 0 {p with machine := {s with pc := s.pc + 1, stack := p.accounts.transient i.ctx.self key :: rest}}
  | true, key :: value :: rest =>
    if i.ctx.isStatic then .fault else
    .next 100 0 {p with machine := {s with pc := s.pc + 1, stack := rest},
                         accounts := p.accounts.tstore i.ctx.self key value}
  | _, _ => .fault

theorem transient_read (i : Invocation) (p : Parent) (key : Contract.Interaction.Word) (rest)
    (stack : p.machine.stack = key :: rest) (bound : p.machine.stack.length ≤ 1024) :
    transientStep false i p = .next 100 0 {p with machine := {p.machine with
      pc := p.machine.pc + 1, stack := p.accounts.transient i.ctx.self key :: rest}} := by
  unfold transientStep
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr bound), stack]

theorem transient_write (i : Invocation) (p : Parent) (key value : Contract.Interaction.Word) (rest)
    (stack : p.machine.stack = key :: value :: rest) (bound : p.machine.stack.length ≤ 1024) :
    transientStep true i p = if i.ctx.isStatic then .fault else .next 100 0
      {p with
        machine := {p.machine with pc := p.machine.pc + 1, stack := rest}
        accounts := p.accounts.tstore i.ctx.self key value} := by
  unfold transientStep
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr bound), stack]

def localStep (code : List UInt8) (op : UInt8) (i : Invocation) (p : Parent) : Guarded.Step Parent Halt :=
  let s := p.machine
  match op with
  | 0x30 => machineStep p (push s 2 1 (i.ctx.self.setWidth 256))
  | 0x31 => AccountRead.step .balance p
  | 0x3b => AccountRead.step .codeSize p
  | 0x3f => AccountRead.step .codeHash p
  | 0x33 => machineStep p (push s 2 1 (i.caller.setWidth 256))
  | 0x3d => machineStep p (push s 2 1 (BitVec.ofNat 256 p.returnData.length))
  | 0x3e => machineStep p (copyReturn s p.returnData)
  | 0x5a => machineStep p (push s 2 1 (BitVec.ofNat 256 (p.remaining - 2)))
  | 0x54 | 0x55 => storageStep code i p
  | 0x5c => transientStep false i p
  | 0x5d => transientStep true i p
  | _ => machineStep p (Evm.step code i.input s)

def Child.invocation (m : Child) : Invocation :=
  ⟨⟨m.target, m.depth, m.isStatic⟩, m.caller, m.input⟩

def Child.start (m : Child) : Parent :=
  ⟨{}, {m.entry with world := m.entry.world.transfer m.caller m.target m.value}, m.gas, []⟩

/-- The library receives new calldata in the caller's storage context. The
    caller and value observed by its code come from the enclosing message. -/
def delegatedInvocation (i : Invocation) (m : Child) : Invocation :=
  ⟨⟨i.ctx.self, m.depth, i.ctx.isStatic⟩, i.caller, ⟨m.calldata, i.input.value⟩⟩

def delegatedStart (m : Child) : Parent := ⟨{}, m.entry, m.gas, []⟩

/-- Execute the current frame's fixed code image. A child loads its code
    from the reached world, including when the code account differs from
    its storage account under DELEGATECALL.
    Fuel bounds the evaluation tree height. A child failure returns to the
    caller and restores the post-access snapshot. Checker failures propagate. -/
def runCode : Nat → List UInt8 → Invocation → Parent → Exit Accounts
  | 0, _, _, _ => .exhausted
  | fuel+1, code, i, p =>
    let op := code[p.machine.pc]?.getD 0
    if callOpcode op then
      let schedule := fun (m : Child) => if precompile m.target then .unsupported
        else if op == 0xf4 then runCode fuel m.code (delegatedInvocation i m) (delegatedStart m)
        else runCode fuel m.code m.invocation m.start
      match step code schedule i.ctx p with
      | .next after => runCode fuel code i after
      | .exceptional => .exceptional
      | .incomplete .exhausted => .exhausted
      | .incomplete _ => .unsupported
    else match localStep code op i p with
    | .next cost guard after =>
      if cost ≤ p.remaining ∧ guard ≤ p.remaining then
        runCode fuel code i {after with remaining := p.remaining-cost} else .exceptional
    | .halt cost halt =>
      if p.remaining < cost then .exceptional else
      match halt with
      | .returned bytes => .returned p.accounts bytes (p.remaining-cost)
      | .reverted bytes => .reverted bytes (p.remaining-cost)
    | .unsupported _ => .unsupported
    | .fault => .exceptional

def runMessages (fuel : Nat) (i : Invocation) (p : Parent) : Exit Accounts :=
  runCode fuel (p.accounts.world.code i.ctx.self) i p

theorem delegate_context (i : Invocation) (m : Child) :
    (delegatedInvocation i m).ctx.self = i.ctx.self ∧ (delegatedInvocation i m).ctx.isStatic = i.ctx.isStatic ∧
    (delegatedInvocation i m).caller = i.caller ∧ (delegatedInvocation i m).input.value = i.input.value ∧
    (delegatedInvocation i m).input.calldata = m.calldata ∧ (delegatedStart m).accounts = m.entry :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Top-level message entry after transaction admission and intrinsic gas.
    A precompile is outside this installed-bytecode execution domain. -/
def executeMessage (fuel : Nat) (child : Child) : Exit Accounts :=
  if precompile child.target then .unsupported else runMessages fuel child.invocation child.start

theorem empty_fuel (i : Invocation) (p : Parent) : runMessages 0 i p = .exhausted := rfl

theorem returnCopy_overflow (machine : Machine) (bytes : List UInt8) (out first size : Word) (rest : List Word)
    (stack : machine.stack = out :: first :: size :: rest) (past : bytes.length < first.toNat + size.toNat) :
    copyReturn machine bytes = .fault := by simp [copyReturn, stack, past]

end Contract.Evm.MessageOpcode
