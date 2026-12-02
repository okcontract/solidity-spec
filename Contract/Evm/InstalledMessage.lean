/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.MessageOpcode

namespace Contract.Evm.MessageOpcode
open MessageCall (Budget Exit Resume)
open Contract.Interaction (Word)

/-- Addresses reserved for the ten Cancun precompiles require their own
    semantics even if the target account has empty deployed code. -/
def precompile (a : Address) : Bool := 1 ≤ a.toNat && a.toNat ≤ 10

def Child.context (m : Child) : Contract.Context := ⟨m.caller, m.target⟩
def Child.input (m : Child) : Input := ⟨m.calldata, m.value⟩
def Accounts.snapshot (entry : Accounts) : MessageCall.Snapshot := (entry.world, entry.tx)

def Child.frame (m : Child) (fuel : Nat) : Stateful.Frame :=
  Stateful.executeCall m.entry.world m.entry.tx m.context m.input m.isStatic fuel m.gas

/-- Execute the storage-opcode subset on the actual target account. A nested
    message or precompile outside this interpreter's domain propagates as
    unsupported. EVM exceptions remain completed frame outcomes. -/
def runInstalled (fuel : Nat) (m : Child) : Exit Accounts :=
  if precompile m.target then .unsupported else
  let f := m.frame fuel
  match f.status with
  | .returned => .returned {m.entry with world := f.world, tx := f.transaction} f.bytes f.gasRemaining
  | .reverted => .reverted f.bytes f.gasRemaining
  | .exceptional => .exceptional
  | .unsupported => .unsupported
  | .exhausted => .exhausted

def project (r : Resume Accounts) : Resume MessageCall.Snapshot :=
  ⟨r.success, r.state.snapshot, r.returnData, r.gas⟩

/-- Every completed installed-child result agrees with the storage-frame
    interpreter already used by artifact certificates. This equality includes
    both incomplete outcomes and exact gas, bytes and original/updated state. -/
theorem project_installed (m : Child) (fuel : Nat) (budget : Budget)
    (ordinary : precompile m.target = false) (grant : m.gas = budget.entered) :
    (MessageCall.resume m.entry budget (runInstalled fuel m)).map project =
      MessageCall.execute m.entry.snapshot m.context m.input m.isStatic fuel budget := by
  unfold runInstalled Child.frame MessageCall.execute
  simp only [ordinary, Bool.false_eq_true, ↓reduceIte, grant, Accounts.snapshot]
  cases (Stateful.executeCall m.entry.world m.entry.tx m.context m.input m.isStatic fuel budget.entered).status <;>
    simp only [MessageCall.resume] <;> try rfl
  all_goals split <;> rfl

/-- A kernel-checked failed child frame determines the entire next parent
    directly, including account warmth and frame-local output copying. -/
theorem invoke_installed_failed (ctx : Context) (p : Parent) (a : Arguments) (fuel : Nat) (b : Budget)
    (admitted : admission ctx p a = .entered b) (ordinary : precompile a.target = false)
    (next : Resume MessageCall.Snapshot) (failed : next.success = false)
    (ran : MessageCall.execute p.accounts.snapshot (child ctx p a b).context
      (child ctx p a b).input (ctx.isStatic || a.isStatic) fuel b = .ok next) :
    invoke (runInstalled fuel) ctx p a =
      .next (finish p a ⟨false, p.accounts.touch a.target, next.returnData, next.gas⟩) := by
  let m := child ctx p a b
  have same := project_installed m fuel b ordinary rfl
  change (MessageCall.resume m.entry b (runInstalled fuel m)).map project = _ at same
  rw [show MessageCall.execute m.entry.snapshot m.context m.input m.isStatic fuel b = .ok next from ran] at same
  cases r : MessageCall.resume m.entry b (runInstalled fuel m) with
  | error reason => rw [r] at same; cases same
  | ok res =>
    rw [r] at same
    obtain rfl := Except.ok.inj same
    have restored := (MessageCall.resume_refines _ _ _ _ r).2 failed
    cases res with
    | mk success state bytes gas =>
      change success = false at failed
      subst success
      change state = m.entry at restored
      subst state
      unfold invoke
      rw [admitted]
      change (match MessageCall.resume m.entry b (runInstalled fuel m) with
        | .error why => Outcome.incomplete why | .ok result => .next (finish p a result)) = _
      rw [r]
      rfl


end Contract.Evm.MessageOpcode
