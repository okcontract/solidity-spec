/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.Execution
import Contract.Evm.Frames
import Contract.Evm.Guarded

namespace Contract.Evm.PureFork

inductive Fork where | shanghai | cancun | prague | osaka
  deriving DecidableEq, Repr

/-- Opcode assignments from the execution-specs tables. An assigned opcode
    outside the pure interpreter remains unsupported. An unassigned byte faults. -/
def Fork.assigned (fork : Fork) (op : UInt8) : Bool :=
  op ≤ 0x0b || (0x10 ≤ op && op ≤ 0x1d) || op == 0x20 ||
  (0x30 ≤ op && op ≤ 0x48) || (0x50 ≤ op && op ≤ 0x5b) ||
  (0x5f ≤ op && op ≤ 0xa4) || (0xf0 ≤ op && op ≤ 0xf5) ||
  op == 0xfa || op == 0xfd || op == 0xff ||
  (fork != .shanghai && ((0x49 ≤ op && op ≤ 0x4a) || (0x5c ≤ op && op ≤ 0x5e))) ||
  (fork == .osaka && op == 0x1e)

def step (fork : Fork) (code : List UInt8) (input : Input) (s : Machine) : Guarded.Step Machine Halt :=
  match Evm.step code input s with
  | .next cost next => .next cost 0 next
  | .halt cost result => .halt cost result
  | .fault => .fault
  | .unsupported op => if fork.assigned op then .unsupported op else .fault

def project : Guarded.Metered Halt → Metered
  | .finished gas result => .finished gas result
  | .exceptional => .exceptional
  | .unsupported op => .unsupported op
  | .exhausted => .exhausted

def run (fork : Fork) (code : List UInt8) (i : Input) (fuel gas : Nat) (s : Machine) : Metered :=
  project (Guarded.runMetered (step fork code i) fuel gas s)

def specialize (fork : Fork) : Metered → Metered
  | .unsupported op => if fork.assigned op then .unsupported op else .exceptional
  | other => other

/-- Exact agreement on the common pure instruction semantics, including gas
    and resource exhaustion. Undecoded bytes follow the selected fork table. -/
theorem metered (fork : Fork) (code : List UInt8) (i : Input) (fuel gas : Nat) (s : Machine) :
    run fork code i fuel gas s = specialize fork (Evm.runMetered code i fuel gas s) := by
  induction fuel generalizing s gas with
  | zero => rfl
  | succ fuel ih =>
    unfold run
    cases h : Evm.step code i s with
    | next cost after =>
      by_cases enough : cost ≤ gas
      · simpa [Guarded.runMetered, step, h, Evm.runMetered, enough, run] using ih (gas-cost) after
      · simp [Guarded.runMetered, step, h, Evm.runMetered, enough, specialize, project]
    | halt cost result =>
      by_cases enough : cost ≤ gas <;> simp [Guarded.runMetered, step, h, Evm.runMetered, enough, specialize, project]
    | fault => simp [Guarded.runMetered, step, h, Evm.runMetered, specialize, project]
    | unsupported op =>
      cases assigned : fork.assigned op <;> simp [Guarded.runMetered, step, h, Evm.runMetered, assigned, specialize, project]

theorem metered_of_completed (fork : Fork) (code i fuel s cost result gas)
    (ran : Evm.run code i fuel s = .finished cost result) :
    run fork code i fuel gas s = if cost ≤ gas then .finished (gas-cost) result else .exceptional := by
  rw [metered, metered_of_run _ _ _ _ _ _ _ ran]
  split <;> rfl

/-- Entry has already passed the selected fork's transaction admission.
    Effective code is supplied after any transaction-level delegation lookup. -/
def call (fork : Fork) (world : World) (ctx : Contract.Context) (i : Input) (fuel gas : Nat) :=
  observeCall world ctx i (run fork (world.code ctx.self) i fuel gas {})

def creation (fork : Fork) (code : List UInt8) (world : World) (ctx : Contract.Context)
    (_fresh : Fresh world ctx.self) (i : Input) (fuel gas : Nat) : Observation :=
  if code.length ≤ 49152 then finishDeployment world (world.prepare ctx.self) ctx i (run fork code i fuel gas {})
  else ⟨.exceptional, [], world, 0⟩

theorem call_of_completed (fork : Fork) (world ctx i fuel gas cost result)
    (ran : Evm.run (world.code ctx.self) i fuel {} = .finished cost result) :
    call fork world ctx i fuel gas = executeCall world ctx i fuel gas := by
  unfold call executeCall
  rw [metered_of_completed _ _ _ _ _ _ _ _ ran, metered_of_run _ _ _ _ _ _ _ ran]

theorem creation_of_completed (fork : Fork) (code world ctx fresh i fuel gas cost result)
    (ran : Evm.run code i fuel {} = .finished cost result) :
    creation fork code world ctx fresh i fuel gas = executeCreation code world ctx fresh i fuel gas := by
  unfold creation executeCreation
  rw [metered_of_completed _ _ _ _ _ _ _ _ ran, metered_of_run _ _ _ _ _ _ _ ran]

theorem call_of_supported (fork : Fork) (world ctx i fuel gas)
    (supported : (executeCall world ctx i fuel gas).status ≠ .unsupported) :
    call fork world ctx i fuel gas = executeCall world ctx i fuel gas := by
  unfold call executeCall at *
  rw [metered]
  generalize h : Evm.runMetered (world.code ctx.self) i fuel gas {} = result at supported ⊢
  cases result with
  | unsupported op => exact False.elim (supported rfl)
  | finished | exceptional | exhausted => rfl

theorem creation_of_supported (fork : Fork) (code world ctx fresh i fuel gas)
    (supported : (executeCreation code world ctx fresh i fuel gas).status ≠ .unsupported) :
    creation fork code world ctx fresh i fuel gas = executeCreation code world ctx fresh i fuel gas := by
  unfold creation executeCreation at *
  by_cases size : code.length ≤ 49152
  · rw [ite_eq_left size] at supported
    rw [ite_eq_left size, ite_eq_left size, metered]
    generalize h : Evm.runMetered code i fuel gas {} = result at supported ⊢
    cases result with
    | unsupported op => exact False.elim (supported rfl)
    | finished | exceptional | exhausted => rfl
  · rw [ite_eq_right size, ite_eq_right size]

end Contract.Evm.PureFork
