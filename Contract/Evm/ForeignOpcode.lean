/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.ForeignResponse

namespace Contract.Evm.MessageOpcode
open Contract.Interaction (CallKind CallRequest Oracle)
open MessageCall (Exit Budget)

def directKind (a : Arguments) : CallKind :=
  if a.isStatic then .staticcall else .call

/-- The source environment supplies transaction and block identity. The EVM
    call site supplies the current caller address, read-only flag and memory. -/
def directSource (outer : Contract.Interaction.State) (ctx : Context) (p : Parent) : Contract.Interaction.State :=
  {outer with context := {outer.context with self := ctx.self.setWidth 256, readOnly := ctx.isStatic, depth := ctx.depth},
              world := p.accounts.sourceWorld, memory := expanded p.machine, returndata := p.returnData}

def directRequest (s : Contract.Interaction.State) (a : Arguments) : CallRequest :=
  s.callRequest (directKind a) a.gas (a.target.setWidth 256) a.value a.ranges.inputOffset.toNat a.ranges.inputSize.toNat

def RequestRel (q : CallRequest) (a : Arguments) (b : Budget) (m : Child) : Prop :=
  q.kind = directKind a ∧ q.caller = m.caller.setWidth 256 ∧ q.target = m.target.setWidth 256 ∧ q.executionAddress = q.target ∧
  q.input = m.calldata ∧ q.value = m.value ∧ q.readOnly = m.isStatic ∧
  q.gas = a.gas ∧ m.gas = b.entered ∧ q.depth = some m.depth

private theorem address_mask (a : Address) :
    a.setWidth 256 &&& BitVec.ofNat 256 (2^160-1) = a.setWidth 256 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 160 ≤ 256),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow a.isLt

theorem direct_request (outer ctx p a b) :
    RequestRel {directRequest (directSource outer ctx p) a with depth := some (ctx.depth+1)} a b (child ctx p a b) := by
  unfold RequestRel directRequest Contract.Interaction.State.callRequest directKind directSource child
  cases ctx.isStatic <;> cases a.isStatic <;> simp <;> exact address_mask a.target

/-- Use the caller's fixed external environment at every boundary. Its response
    must represent the scheduled child, including a possibly reentrant trace.
    At a zero-value call, the source oracle enters with the current world. -/
def SameEnvironment (oracle : Oracle) (outer : Contract.Interaction.State)
    (ctx : Context) (p : Parent) (a : Arguments) (b : Budget)
    (schedule : Child → Exit Accounts) (speculative : Contract.Interaction.World) : Prop :=
  let s := directSource outer ctx p
  let q := directRequest s a
  foreignResponse speculative (schedule (child ctx p a b)) =
    some (oracle {q with depth := some (ctx.depth+1)} s.world)

private theorem funded_zero (oracle : Oracle) (outer : Contract.Interaction.State)
    (ctx : Context) (p : Parent) (a : Arguments) (zero : a.value = 0) (depth : ctx.depth < 1024) :
    let s := directSource outer ctx p
    let q := directRequest s a
    Contract.Interaction.Calls.funded oracle ctx.depth q s.world =
      .ok (oracle {q with depth := some (ctx.depth+1)} s.world) := by
  dsimp only
  unfold Contract.Interaction.Calls.funded directRequest Contract.Interaction.State.callRequest directKind
  split <;> simp [zero, Nat.not_le_of_lt depth, Contract.Interaction.World.transfer]

theorem direct_foreign_in (code : List UInt8) (outer : Contract.Interaction.State)
    (ctx : Context) (p : Parent) (op : UInt8) (a : Arguments) (b : Budget)
    (oracle : Oracle) (schedule : Child → Exit Accounts) (speculative : Contract.Interaction.World)
    (site : code[p.machine.pc]? = some op) (direct : op = 0xf1 ∨ op = 0xfa)
    (stack : p.machine.stack.length ≤ 1024) (decoded : decode op p.machine.stack = some a)
    (zero : a.value = 0) (depth : ctx.depth < 1024) (admitted : admission ctx p a = .entered b)
    (valid : AdmissibleReply (directKind a) (directSource outer ctx p) b (schedule (child ctx p a b)))
    (environment : SameEnvironment oracle outer ctx p a b schedule speculative) :
    let s := directSource outer ctx p
    let q := directRequest s a
    let outcome := schedule (child ctx p a b)
    ∃ reply after,
      RequestRel {q with depth := some (ctx.depth+1)} a b (child ctx p a b) ∧
      Contract.Interaction.Calls.funded oracle ctx.depth q s.world = .ok reply ∧
      foreignResponse speculative outcome = some reply ∧ step code schedule ctx p = .next after ∧
      ResponseRel (s.callResponse q.kind reply a.ranges.outputOffset.toNat a.ranges.outputSize.toNat)
        a reply.success (remaining b outcome) after := by
  dsimp only
  obtain ⟨reply, after, projected, invoked, related⟩ :=
    foreign_resume ctx p a b (directKind a) (directSource outer ctx p) speculative rfl rfl admitted schedule valid
  refine ⟨reply, after, direct_request _ _ _ _ _, ?_, projected, ?_, related⟩
  · rw [funded_zero oracle outer ctx p a zero depth]
    rw [Option.some.inj (environment.symm.trans projected)]
  · have call : callOpcode op = true := by rcases direct with rfl | rfl <;> rfl
    simpa [step, site, call, Nat.not_lt.mpr stack, decoded] using invoked

/-- Source operand list in the opcode's arity and order. -/
def directOperands (a : Arguments) : List Contract.Interaction.Word :=
  [a.gas, a.target.setWidth 256] ++ (if a.isStatic then [] else [a.value]) ++
    [a.ranges.inputOffset, a.ranges.inputSize, a.ranges.outputOffset, a.ranges.outputSize]

/-- The source interpreter has a bounded memory materializer. Expose its two
    concrete checks before connecting the actual funded external evaluator. -/
def Materializes (a : Arguments) : Prop :=
  Contract.Interaction.materialize a.ranges.inputOffset a.ranges.inputSize =
      .ok (a.ranges.inputOffset.toNat, a.ranges.inputSize.toNat) ∧
  Contract.Interaction.materialize a.ranges.outputOffset a.ranges.outputSize =
      .ok (a.ranges.outputOffset.toNat, a.ranges.outputSize.toNat)

theorem eval_direct (oracle : Oracle) (s : Contract.Interaction.State) (a : Arguments)
    (reply : Contract.Interaction.CallResponse) (zero : a.value = 0) (memory : Materializes a)
    (funded : Contract.Interaction.Calls.funded oracle s.context.depth (directRequest s a) s.world = .ok reply) :
    Contract.Interaction.external oracle s (directKind a) (directOperands a) true =
      .ok (if reply.success then 1 else 0,
        s.callResponse (directKind a) reply a.ranges.outputOffset.toNat a.ranges.outputSize.toNat) := by
  obtain ⟨input, output⟩ := memory
  cases static : a.isStatic <;>
    simp [directRequest, directKind, static, zero] at funded <;>
    simp [Contract.Interaction.external, directKind, directOperands, static, zero, input, output,
      Bind.bind, Pure.pure, Except.bind, Except.pure, funded]

end Contract.Evm.MessageOpcode
