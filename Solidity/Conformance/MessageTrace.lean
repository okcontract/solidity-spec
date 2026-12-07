/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.MessageExecution
import Solidity.Observation

namespace Solidity.Conformance.MessageTrace
open Contract.Evm Contract.Evm.MessageOpcode Contract.Evm.MessageCall
open Solidity.Observation (Action)

def entered (code : List UInt8) (i : Invocation) (p : Parent) : Option (Arguments × Budget) := do
  let op := code[p.machine.pc]?.getD 0
  if !callOpcode op || p.machine.stack.length > 1024 then none else
  let a ← decode op p.machine.stack
  match admission i.ctx p a with
  | .entered b => some (a,b)
  | _ => none

/-- The child action belongs to the only scheduler invocation consulted by this
    instruction. Every other scheduler entry may change arbitrarily. -/
theorem scheduled_at (code : List UInt8) (i : Invocation) (p : Parent) (f g : Child → Exit Accounts)
    (same : ∀ a b, entered code i p = some (a,b) → f (child i.ctx p a b) = g (child i.ctx p a b)) :
    step code f i.ctx p = step code g i.ctx p := by
  cases message : callOpcode (code[p.machine.pc]?.getD 0) with
  | false => simp [MessageOpcode.step, message]
  | true =>
    by_cases oversized : p.machine.stack.length > 1024
    · simp [MessageOpcode.step, message, oversized]
    · cases dec : decode (code[p.machine.pc]?.getD 0) p.machine.stack with
      | none => simp [MessageOpcode.step, message, oversized, dec]
      | some a =>
        simp only [MessageOpcode.step, message, Bool.not_true, Bool.false_eq_true, ite_false, oversized, dec]
        unfold invoke
        cases ad : admission i.ctx p a with
        | outOfGas | writeInStaticContext | skipped => rfl
        | entered b =>
          have reached : entered code i p = some (a,b) := by simp [entered, message, oversized, dec, ad]
          simp only [same _ _ reached]

def halt : Exit Accounts → Option Solidity.Observation.Halt
  | .returned _ bs _ => some (.returned bs)
  | .reverted bs _ => some (.reverted bs)
  | .exceptional => some .exceptional
  | .unsupported | .exhausted => none

def entryAction (op : UInt8) (i : Invocation) (m : Child) : Action :=
  if op == 0xf4 then .enterCall .delegatecall i.caller i.ctx.self m.target i.input.value m.calldata
  else .enterCall (if op == 0xfa then .staticcall else .call) m.caller m.target m.target m.value m.calldata

/-- Select empty, direct or delegated child execution using the same code owner and context as runCode. -/
def childRun (recur : List UInt8 → Invocation → Parent → α) (fallback : α)
    (op : UInt8) (i : Invocation) (m : Child) : α :=
  if precompile m.target then fallback
  else if op == 0xf4 then recur m.code (delegatedInvocation i m) (delegatedStart m)
  else recur m.code m.invocation m.start

/-- Ordered, nested call actions for completed message frames. Each executed
    child contributes its entire trace even if the enclosing frame reverts.
    Exhaustion, undecoded instructions and invalid gas produce no certificate. -/
def actions : Nat → List UInt8 → Invocation → Parent → Option (List Action)
  | 0, _, _, _ => none
  | fuel+1, code, i, p => do
    let op := code[p.machine.pc]?.getD 0
    if callOpcode op then
      let schedule := childRun (runCode fuel) .unsupported op i
      match step code schedule i.ctx p with
      | .next next =>
        let inside ← match entered code i p with
          | none => some []
          | some (a,b) => do
            let m := child i.ctx p a b
            let stopped ← halt (schedule m)
            let body ← childRun (actions fuel) none op i m
            pure (entryAction op i m :: body ++ [.leaveCall stopped])
        let rest ← actions fuel code i next
        pure (inside ++ rest)
      | .exceptional => return []
      | .incomplete _ => none
    else match localStep code op i p with
      | .next cost guard after =>
        if cost ≤ p.remaining ∧ guard ≤ p.remaining then actions fuel code i {after with remaining := p.remaining-cost}
        else return []
      | .halt .. | .fault => return []
      | .unsupported _ => none

/-- A scheduled child contributes its enter, nested actions and exit in order.
    Actions in the caller after resumption are retained even if a child failed. -/
theorem append_scheduled (fuel : Nat) (code : List UInt8) (i : Invocation) (p : Parent)
    (a : Arguments) (b : Budget) (next : Parent) (stopped : Solidity.Observation.Halt) (inside rest : List Action)
    (isCall : callOpcode (code[p.machine.pc]?.getD 0) = true)
    (decoded : entered code i p = some (a,b))
    (advanced : step code (childRun (runCode fuel) .unsupported (code[p.machine.pc]?.getD 0) i) i.ctx p = .next next)
    (finished : halt (childRun (runCode fuel) .unsupported (code[p.machine.pc]?.getD 0) i (child i.ctx p a b)) = some stopped)
    (nested : childRun (actions fuel) none (code[p.machine.pc]?.getD 0) i (child i.ctx p a b) = some inside)
    (resumed : actions fuel code i next = some rest) :
    actions (fuel+1) code i p =
      some ((entryAction (code[p.machine.pc]?.getD 0) i (child i.ctx p a b) :: inside ++ [.leaveCall stopped]) ++ rest) := by
  simp [actions, isCall, decoded, advanced, finished, nested, resumed]

/-- Only modeled, terminal target frames can expose a completed action trace. -/
def observed (fuel : Nat) (code : List UInt8) (i : Invocation) (p : Parent) :
    Option (Solidity.Observation.Halt × List Action) := do
  let stopped ← halt (runCode fuel code i p)
  let trace ← actions fuel code i p
  return (stopped,trace)

theorem completed (fuel code i p stopped trace) (h : observed fuel code i p = some (stopped,trace)) :
    halt (runCode fuel code i p) = some stopped ∧ actions fuel code i p = some trace := by
  unfold observed at h
  cases hr : halt (runCode fuel code i p) <;> simp [hr] at h
  cases ht : actions fuel code i p <;> simp [ht] at h
  obtain ⟨rfl,rfl⟩ := h
  simp

end Solidity.Conformance.MessageTrace
