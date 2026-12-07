/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.MessageCallCost

namespace Contract.Evm.MessageOpcode
open Contract.Interaction (Word Memory)
open MessageCall (Budget Exit Incomplete Resume Ranges)

/-- The account access set is a frame effect, alongside the storage-key set
    and refund counter in the transaction. Parents retain their own account
    warming when a child fails. -/
structure Accounts where
  world : World
  tx : Stateful.Transaction
  warm : Address → Bool
  transient : Address → Word → Word

/-- Fresh root transaction. Child frames receive the parent's reached Accounts. -/
def Accounts.beginTransaction (world : World) (tx : Stateful.Transaction) (warm : Address → Bool) : Accounts :=
  ⟨world, tx, warm, fun _ _ => 0⟩

def Accounts.tstore (s : Accounts) (owner : Address) (slot value : Word) : Accounts :=
  {s with transient := fun a k => if a == owner && k == slot then value else s.transient a k}

theorem transient_store_source (s : Accounts) (source : Contract.Interaction.World)
    (related : s.transient = source.transient) (owner : Address) (slot value : Word) :
    (s.tstore owner slot value).transient = (source.tstore (owner.setWidth 256) slot value).transient := by
  funext a k
  simp [Accounts.tstore, Contract.Interaction.World.tstore, related]

theorem new_transaction_clears (before : Accounts) (tx : Stateful.Transaction) (warm : Address → Bool)
    (source : Contract.Interaction.World) :
    (Accounts.beginTransaction before.world tx warm).transient = source.clearTransient.transient := rfl

structure Parent where
  machine : Machine
  accounts : Accounts
  remaining : Nat
  returnData : List UInt8

structure Context where
  self : Address
  depth : Nat
  isStatic : Bool

structure Arguments where
  gas : Word
  target : Address
  value : Word
  ranges : Ranges
  isStatic : Bool
  rest : List Word

def decode (opcode : UInt8) (stack : List Word) : Option Arguments :=
  match opcode, stack with
  | 0xf1, gas :: to :: value :: i :: n :: o :: m :: rest => some ⟨gas, to.setWidth 160, value, ⟨i,n,o,m⟩, false, rest⟩
  | 0xfa, gas :: to :: i :: n :: o :: m :: rest => some ⟨gas, to.setWidth 160, 0, ⟨i,n,o,m⟩, true, rest⟩
  | 0xf4, gas :: to :: i :: n :: o :: m :: rest => some ⟨gas, to.setWidth 160, 0, ⟨i,n,o,m⟩, false, rest⟩
  | _, _ => none

structure Child where
  entry : Accounts
  caller : Address
  target : Address
  value : Word
  calldata : List UInt8
  depth : Nat
  isStatic : Bool
  gas : Nat

def Child.code (m : Child) : List UInt8 := m.entry.world.code m.target

inductive Outcome where
  | next (parent : Parent)
  | exceptional
  | incomplete (reason : Incomplete)

def Accounts.touch (s : Accounts) (to : Address) : Accounts := {s with warm := fun a => a == to || s.warm a}
def Accounts.alive (s : Accounts) (to : Address) : Bool :=
  s.world.balances to != 0 || s.world.nonces to != 0 || !(s.world.code to).isEmpty

/-- Extend sparse memory with zero, including for arbitrary initial functions
    that specify irrelevant bytes beyond their current word extent. -/
def expanded (m : Machine) : Memory := fun i => if i < m.memoryWords * 32 then m.memory i else 0

def finish (p : Parent) (a : Arguments) (result : Resume Accounts) : Parent :=
  ⟨{pc := p.machine.pc+1, stack := (if result.success then 1 else 0) :: a.rest,
    memory := MessageCall.copyOutput (expanded p.machine) a.ranges.outputOffset.toNat a.ranges.outputSize.toNat result.returnData,
    memoryWords := a.ranges.words p.machine.memoryWords}, result.state, result.gas, result.returnData⟩

def child (ctx : Context) (p : Parent) (a : Arguments) (b : Budget) : Child :=
  ⟨p.accounts.touch a.target, ctx.self, a.target, a.value,
   (expanded p.machine).read a.ranges.inputOffset.toNat a.ranges.inputSize.toNat,
   ctx.depth+1, ctx.isStatic || a.isStatic, b.entered⟩

def admission (ctx : Context) (p : Parent) (a : Arguments) :=
  MessageCall.admitRanges a.ranges p.machine.memoryWords p.remaining ctx.depth (p.accounts.world.balances ctx.self)
    a.gas a.value (p.accounts.warm a.target) (p.accounts.alive a.target) ctx.isStatic

/-- An arbitrary scheduler represents the execution of the child's installed
    code or precompile, including callbacks. It receives the post-warming,
    pre-transfer snapshot. Value transfer belongs to the child frame. -/
def invoke (schedule : Child → Exit Accounts) (ctx : Context) (p : Parent) (a : Arguments) : Outcome :=
  match admission ctx p a with
  | .outOfGas | .writeInStaticContext => .exceptional
  | .skipped left => .next (finish p a ⟨false, p.accounts.touch a.target, [], left⟩)
  | .entered budget =>
    match MessageCall.resume (p.accounts.touch a.target) budget (schedule (child ctx p a budget)) with
    | .error why => .incomplete why
    | .ok response => .next (finish p a response)

/-- Opcodes with message-call stack and memory admission. DELEGATECALL passes zero to
    gas admission and the scheduler inherits the enclosing caller and value. -/
def callOpcode (op : UInt8) : Bool := op == 0xf1 || op == 0xfa || op == 0xf4

def step (code : List UInt8) (schedule : Child → Exit Accounts) (ctx : Context) (p : Parent) : Outcome :=
  let op := code[p.machine.pc]?.getD 0
  if !callOpcode op then .incomplete .unsupported else
  if p.machine.stack.length > 1024 then .exceptional else
  match decode op p.machine.stack with
  | none => .exceptional
  | some a => invoke schedule ctx p a

theorem decodes_at_pc (code : List UInt8) (schedule : Child → Exit Accounts) (ctx : Context) (p : Parent)
    (op : UInt8) (here : code[p.machine.pc]? = some op) (call : op = 0xf1 ∨ op = 0xfa)
    (bounded : p.machine.stack.length ≤ 1024) (a : Arguments) (parsed : decode op p.machine.stack = some a) :
    step code schedule ctx p = invoke schedule ctx p a := by
  rcases call with rfl | rfl <;> simp [step, callOpcode, here, Nat.not_lt.mpr bounded, parsed]

theorem reverted (schedule : Child → Exit Accounts) (ctx : Context) (p : Parent) (a : Arguments)
    (b : Budget) (admitted : admission ctx p a = .entered b) (bytes : List UInt8) (left : Nat)
    (ran : schedule (child ctx p a b) = .reverted bytes left) (within : left ≤ b.entered) :
    invoke schedule ctx p a = .next (finish p a ⟨false, p.accounts.touch a.target, bytes, b.retained + left⟩) := by
  simp [invoke, admitted, ran, MessageCall.resume, within]

theorem post_failure (p : Parent) (a : Arguments) (bytes : List UInt8) (gas : Nat) :
    let after := finish p a ⟨false, p.accounts.touch a.target, bytes, gas⟩
    after.machine.pc = p.machine.pc+1 ∧ after.machine.stack = 0 :: a.rest ∧
      after.accounts.world = p.accounts.world ∧ after.accounts.tx = p.accounts.tx ∧ after.accounts.warm a.target = true ∧
      after.remaining = gas ∧ after.returnData = bytes ∧
      after.machine.memory.read a.ranges.outputOffset.toNat (min a.ranges.outputSize.toNat bytes.length) =
        bytes.take a.ranges.outputSize.toNat := by
  simp [finish, Accounts.touch, MessageCall.copyOutput_read]

end Contract.Evm.MessageOpcode
