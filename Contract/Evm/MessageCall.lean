/-
// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.
-/
import Contract.Evm.StorageFrames
import Contract.Interaction.MemoryProofs

/-! Cancun CALL after stack and memory-range decoding. Memory expansion is
supplied by its owning memory model. A successful quote retains the parent's
unforwarded gas separately from the callee's stipend. -/
namespace Contract.Evm.MessageCall
open Contract.Interaction (Word Memory)

structure Budget where
  retained : Nat
  entered : Nat
  deriving DecidableEq, Repr

def extraCost (warm alive : Bool) (value : Word) : Nat :=
  (if warm then 100 else 2600) + (if value = 0#256 then 0 else 9000 + if alive then 0 else 25000)

def quote (gas memory : Nat) (requested value : Word) (warm alive : Bool) : Option Budget :=
  let overhead := memory + extraCost warm alive value
  if overhead ≤ gas then
    let available := gas - overhead
    let forward := min requested.toNat (available - available / 64)
    some ⟨available - forward, forward + if value = 0#256 then 0 else 2300⟩
  else none

theorem quote_oog (gas memory : Nat) (requested value : Word) (warm alive : Bool)
    (short : gas < memory + extraCost warm alive value) : quote gas memory requested value warm alive = none := by
  simp [quote, Nat.not_le_of_lt short]

/-- The prelude cannot charge memory or access a second time on return. Even
    when the callee spends nothing, a value stipend is covered by CALLVALUE. -/
theorem gas_bound (gas memory : Nat) (requested value : Word) (warm alive : Bool) (budget : Budget)
    (charged : quote gas memory requested value warm alive = some budget) :
    budget.retained + budget.entered ≤ gas := by
  by_cases paid : memory + extraCost warm alive value ≤ gas
  · have atMost := Nat.min_le_right requested.toNat ((gas - (memory + extraCost warm alive value)) -
        (gas - (memory + extraCost warm alive value)) / 64)
    have cap := Nat.sub_le (gas - (memory + extraCost warm alive value))
      ((gas - (memory + extraCost warm alive value)) / 64)
    simp [quote, paid] at charged
    subst budget
    have stipend : (if value = 0#256 then 0 else 2300) ≤ extraCost warm alive value := by
      cases warm <;> cases alive <;> by_cases zero : value = 0#256 <;> simp [extraCost, zero]
    simp only
    omega
  · simp [quote, paid] at charged

/-- The child state includes the effects of possible reentrancy. The parent
    supplies its snapshot after warming the callee account and before transfer. -/
inductive Exit (σ : Type) where
  | returned (state : σ) (bytes : List UInt8) (gasLeft : Nat)
  | reverted (bytes : List UInt8) (gasLeft : Nat)
  | exceptional
  | unsupported
  | exhausted

inductive Incomplete where
  | unsupported | exhausted | invalidGas
  deriving DecidableEq, Repr

structure Resume (σ : Type) where
  success : Bool
  state : σ
  returnData : List UInt8
  gas : Nat

def resume (entry : σ) (budget : Budget) (child : Exit σ) : Except Incomplete (Resume σ) :=
  match child with
  | .returned state bytes left =>
    if left ≤ budget.entered then .ok ⟨true, state, bytes, budget.retained + left⟩ else .error .invalidGas
  | .reverted bytes left =>
    if left ≤ budget.entered then .ok ⟨false, entry, bytes, budget.retained + left⟩ else .error .invalidGas
  | .exceptional => .ok ⟨false, entry, [], budget.retained⟩
  | .unsupported => .error .unsupported
  | .exhausted => .error .exhausted

theorem resume_refines (entry : σ) (budget : Budget) (child : Exit σ) (next : Resume σ)
    (ran : resume entry budget child = .ok next) :
    next.gas ≤ budget.retained + budget.entered ∧ (next.success = false → next.state = entry) := by
  cases child with
  | returned state bytes left =>
    simp only [resume] at ran
    split at ran
    · cases ran; simp_all
    · cases ran
  | reverted bytes left =>
    simp only [resume] at ran
    split at ran
    · cases ran; simp_all
    · cases ran
  | exceptional => cases ran; simp
  | unsupported | exhausted => cases ran

/-- An admissible child return commits its reached world, including effects
    caused by external code, and refunds only the unspent child gas. -/
theorem returned_commit (entry child : σ) (budget : Budget) (bytes : List UInt8) (left : Nat)
    (inBudget : left ≤ budget.entered) :
    resume entry budget (.returned child bytes left) = .ok ⟨true, child, bytes, budget.retained + left⟩ := by
  simp [resume, inBudget]

/-- Resume the inner caller before evaluating the rest of its body. Its
    return or failure then determines what the outer caller observes. -/
def nested (outer inside : σ) (parent child : Budget) (exit : Exit σ)
    (continuation : Resume σ → Exit σ) : Except Incomplete (Resume σ) := do
  let next ← resume inside child exit
  resume outer parent (continuation next)

/-- A parent can read a committed child's result and revert. The caller of
    that parent retains its own entry snapshot and the parent's revert data. -/
theorem nested_rollback (outer inside child : σ) (a b : Budget) (innerBytes outerBytes : List UInt8)
    (leftInner leftOuter : Nat) (innerGas : leftInner ≤ b.entered) (outerGas : leftOuter ≤ a.entered)
    (continuation : Resume σ → Exit σ)
    (reverts : continuation ⟨true, child, innerBytes, b.retained + leftInner⟩ = .reverted outerBytes leftOuter) :
    nested outer inside a b (.returned child innerBytes leftInner) continuation =
      .ok ⟨false, outer, outerBytes, a.retained + leftOuter⟩ := by
  unfold nested
  rw [returned_commit inside child b innerBytes leftInner innerGas]
  change resume outer a (continuation _) = _
  rw [reverts]
  simp [resume, outerGas]

abbrev Snapshot := Evm.World × Stateful.Transaction

/-- Read the actual code installed at the child address. The enclosing CALL
    has already admitted depth, transfer, static context and memory expansion. -/
def execute (entry : Snapshot) (ctx : Contract.Context) (input : Input) (isStatic : Bool) (fuel : Nat)
    (budget : Budget) : Except Incomplete (Resume Snapshot) :=
  let frame := Stateful.executeCall entry.1 entry.2 ctx input isStatic fuel budget.entered
  let exit : Exit Snapshot := match frame.status with
    | .returned => .returned (frame.world, frame.transaction) frame.bytes frame.gasRemaining
    | .reverted => .reverted frame.bytes frame.gasRemaining
    | .exceptional => .exceptional
    | .unsupported => .unsupported
    | .exhausted => .exhausted
  resume entry budget exit

/-- Any resumed parent computation reads its own post-prelude snapshot after
    a reverted or exceptional child, including warm slots and signed refunds. -/
theorem read_after_failure (entry : Snapshot) (ctx : Contract.Context) (input : Input) (isStatic : Bool)
    (fuel : Nat) (budget : Budget) (next : Resume Snapshot)
    (ran : execute entry ctx input isStatic fuel budget = .ok next) (failed : next.success = false)
    (read : Snapshot → α) : read next.state = read entry := by
  unfold execute at ran
  exact congrArg read ((resume_refines entry budget _ next ran).2 failed)

inductive Admission where
  | outOfGas
  | writeInStaticContext
  | skipped (gasLeft : Nat)
  | entered (budget : Budget)
  deriving DecidableEq, Repr

/-- Cancun charges before checking a static value transfer. Depth and balance
    refusals resume the parent with the entire unused child budget. The
    caller supplies the memory expansion cost and the pre-access warmth. -/
def admit (gas memory depth balance : Nat) (requested value : Word) (warm alive isStatic : Bool) : Admission :=
  match quote gas memory requested value warm alive with
  | none => .outOfGas
  | some budget =>
    if isStatic && value != 0 then .writeInStaticContext
    else if balance < value.toNat || 1024 < depth + 1 then .skipped (budget.retained + budget.entered)
    else .entered budget

theorem skipped_gas (gas memory depth balance : Nat) (requested value : Word) (warm alive isStatic : Bool)
    (ran : admit gas memory depth balance requested value warm alive isStatic = .skipped left) : left ≤ gas := by
  unfold admit at ran
  split at ran
  next => cases ran
  next budget charged =>
    split at ran
    next => cases ran
    next =>
      split at ran
      next => cases ran; exact gas_bound _ _ _ _ _ _ _ charged
      next => cases ran

/-- CALL copies at most the requested output range. Bytes beyond the actual
    returned data remain those in the parent's expanded memory. -/
def copyOutput (memory : Memory) (offset size : Nat) (bytes : List UInt8) : Memory :=
  memory.write offset (bytes.take size)

theorem copyOutput_read (memory : Memory) (offset size : Nat) (bytes : List UInt8) :
    (copyOutput memory offset size bytes).read offset (min size bytes.length) = bytes.take size := by
  simpa only [copyOutput, List.length_take] using Memory.read_write memory offset (bytes.take size)

theorem copyOutput_frame (memory : Memory) (offset size readAt count : Nat) (bytes : List UInt8)
    (disjoint : readAt + count ≤ offset ∨ offset + min size bytes.length ≤ readAt) :
    (copyOutput memory offset size bytes).read readAt count = memory.read readAt count := by
  apply Memory.read_write_disjoint
  simpa only [List.length_take] using disjoint

end Contract.Evm.MessageCall
