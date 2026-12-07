/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.MessageExecution

namespace Contract.Evm.MessageOpcode

/-- The non-message instruction prefix of one frame. A GAS sample is the
    word pushed after charging the opcode. Rollback or entry to another
    message terminates this straight frame prefix. -/
structure Checkpoint where
  state : Parent
  samples : List Nat

def gasPrefix (code : List UInt8) (i : Invocation) : Nat → Parent → Option Checkpoint
  | 0, p => some ⟨p, []⟩
  | n+1, p =>
    let op := code[p.machine.pc]?.getD 0
    if callOpcode op then none else
    match localStep code op i p with
    | .next cost guard after =>
      if cost ≤ p.remaining ∧ guard ≤ p.remaining then do
        let tail ← gasPrefix code i n {after with remaining := p.remaining - cost}
        return ⟨tail.state, if op == 0x5a then (p.remaining - cost) :: tail.samples else tail.samples⟩
      else none
    | _ => none

theorem gasPrefix_continuation (code : List UInt8) (i : Invocation) (n : Nat) (p : Parent) (checkpoint : Checkpoint)
    (reached : gasPrefix code i n p = some checkpoint) (fuel : Nat) :
    runCode (n + fuel) code i p = runCode fuel code i checkpoint.state := by
  induction n generalizing p checkpoint with
  | zero =>
    simp [gasPrefix] at reached
    subst checkpoint
    simp [Nat.zero_add]
  | succ n ih =>
    rw [Nat.succ_add, runCode]
    unfold gasPrefix at reached
    dsimp only at reached
    split at reached
    next isCall => cases reached
    next ordinary =>
      rw [ite_eq_right ordinary]
      cases h : localStep code (code[p.machine.pc]?.getD 0) i p with
      | next cost guard after =>
        simp only [h] at reached ⊢
        split at reached
        next enough =>
          rw [ite_eq_left enough]
          cases tail : gasPrefix code i n {after with remaining := p.remaining - cost} with
          | none => simp [tail] at reached
          | some point =>
            simp [tail] at reached
            subst checkpoint
            exact ih _ point tail
        next poor => cases reached
      | halt cost hlt => simp [h] at reached
      | unsupported op => simp [h] at reached
      | fault => simp [h] at reached

end Contract.Evm.MessageOpcode
