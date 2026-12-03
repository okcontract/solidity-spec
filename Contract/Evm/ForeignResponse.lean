/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.AccountRead

namespace Contract.Evm.MessageOpcode
open Contract.Interaction (Word CallKind CallResponse)
open MessageCall (Budget Exit)

def Accounts.Fits (s : Accounts) : Prop := ∀ a, s.accountFits a = true

theorem touch_sourceWorld (s : Accounts) (target : Address) :
    (s.touch target).sourceWorld = s.sourceWorld := rfl

/-- The source oracle sees the complete committed world on success. Its
    speculative world on failure is arbitrary, including reentrant writes. -/
def foreignResponse (speculative : Contract.Interaction.World) : Exit Accounts → Option CallResponse
  | .returned reached data _ => some ⟨true, reached.sourceWorld, data⟩
  | .reverted data _ => some ⟨false, speculative, data⟩
  | .exceptional => some ⟨false, speculative, []⟩
  | .exhausted | .unsupported => none

def commits (kind : CallKind) (readOnly : Bool) : Bool :=
  kind == .call || (kind == .delegatecall && !readOnly)

/-- Read-only code may change the transaction access set. It preserves
    storage, transient storage, logs, account fields and the remaining
    observable world. Success in a mutable frame may change all of them. -/
def AdmissibleReply (kind : CallKind) (s : Contract.Interaction.State)
    (budget : Budget) : Exit Accounts → Prop
  | .returned reached _ left =>
    left ≤ budget.entered ∧ reached.Fits ∧ ((kind = .staticcall ∨ s.context.readOnly = true) → reached.sourceWorld = s.world)
  | .reverted _ left => left ≤ budget.entered
  | .exceptional => True
  | .unsupported | .exhausted => False

/-- The returned status word, full byte memory, returndata and world all
    agree. The gas observation is the exact resumed EIP-150 parent budget. -/
def ResponseRel (s : Contract.Interaction.State) (a : Arguments) (success : Bool) (gas : Nat)
    (after : Parent) : Prop :=
  after.machine.stack = (if success then 1 else 0) :: a.rest ∧
  after.machine.memory = s.memory ∧ after.returnData = s.returndata ∧
  after.accounts.sourceWorld = s.world ∧ after.remaining = gas

def remaining (budget : Budget) : Exit Accounts → Nat
  | .returned _ _ left | .reverted _ left => budget.retained + left
  | _ => budget.retained

theorem foreign_resume (ctx : Context) (p : Parent) (a : Arguments) (b : Budget)
    (kind : CallKind) (s : Contract.Interaction.State) (speculative : Contract.Interaction.World)
    (world : p.accounts.sourceWorld = s.world) (memory : expanded p.machine = s.memory)
    (admitted : admission ctx p a = .entered b)
    (schedule : Child → Exit Accounts)
    (valid : AdmissibleReply kind s b (schedule (child ctx p a b))) :
    ∃ reply after, foreignResponse speculative (schedule (child ctx p a b)) = some reply ∧
      invoke schedule ctx p a = .next after ∧
      ResponseRel (s.callResponse kind reply a.ranges.outputOffset.toNat a.ranges.outputSize.toNat)
        a reply.success (remaining b (schedule (child ctx p a b))) after := by
  generalize h : schedule (child ctx p a b) = exit at valid ⊢
  cases exit with
  | returned reached bytes left =>
    rcases valid with ⟨gas, _, readOnly⟩
    refine ⟨_, finish p a ⟨true, reached, bytes, b.retained + left⟩, rfl, ?_, ?_⟩
    · simp [invoke, admitted, h, MessageCall.resume, gas]
    · refine ⟨rfl, ?_, rfl, ?_, rfl⟩
      · simp [finish, MessageCall.copyOutput, Contract.Interaction.State.callResponse, memory]
      · change reached.sourceWorld = if true && commits kind s.context.readOnly then reached.sourceWorld else s.world
        cases hcommit : commits kind s.context.readOnly with
        | false =>
          apply readOnly
          cases kind <;> cases h : s.context.readOnly <;> simp_all [commits]
        | true => rfl
  | reverted bytes left =>
    change left ≤ b.entered at valid
    refine ⟨_, finish p a ⟨false, p.accounts.touch a.target, bytes, b.retained + left⟩, rfl, ?_, ?_⟩
    · simp [invoke, admitted, h, MessageCall.resume, valid]
    · simp [ResponseRel, finish, remaining, Contract.Interaction.State.callResponse,
        MessageCall.copyOutput, memory, touch_sourceWorld, world]
  | exceptional =>
    refine ⟨_, finish p a ⟨false, p.accounts.touch a.target, [], b.retained⟩, rfl, ?_, ?_⟩
    · simp [invoke, admitted, h, MessageCall.resume]
    · simp [ResponseRel, finish, remaining, Contract.Interaction.State.callResponse,
        MessageCall.copyOutput, memory, touch_sourceWorld, world]
  | unsupported | exhausted => exact False.elim valid

end Contract.Evm.MessageOpcode
