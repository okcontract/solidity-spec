/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.MessageCreation
import Contract.Evm.GasPrefix
import Contract.Evm.ForeignOpcode
import Solidity.Conformance.MessageTrace
namespace Solidity.Conformance.MessageOpcodeTests
open Contract.Evm Contract.Evm.MessageOpcode

def accounts (code : List UInt8) : Accounts :=
  Accounts.beginTransaction {code := fun _ => code} ⟨fun _ _ => 0, fun _ _ => false, 0⟩ (fun _ => false)

def status : MessageCall.Exit Accounts → String
  | .returned .. => "return" | .reverted .. => "revert" | .exceptional => "exceptional"
  | .unsupported => "unsupported" | .exhausted => "exhausted"

def invokeCode (target : Address) (code : List UInt8) (fuel gas : Nat) :=
  executeMessage fuel ⟨accounts code, 100, target, 0, [], 0, false, gas⟩

example : status (invokeCode 10 [] 1 0) = "unsupported" := by decide +kernel
example : status (invokeCode 11 [] 1 0) = "return" := by decide +kernel
example : status (invokeCode 11 [] 0 0) = "exhausted" := by decide +kernel
example : status (invokeCode 11 [0x5a, 0x00] 3 1) = "exceptional" := by decide +kernel
example : status (invokeCode 11 [0xf1] 2 3000) = "exceptional" := by decide +kernel
example : status (invokeCode 11 [0xf4] 2 3000) = "exceptional" := by decide +kernel

-- Even a zero-sized read one byte beyond the return buffer halts the frame.
def copyStatus (first : Nat) : Bool :=
  match copyReturn {stack := [0, BitVec.ofNat 256 first, 0]} [0xaa] with
  | .next _ _ => true | _ => false
example : copyStatus 1 = true ∧ copyStatus 2 = false := by decide +kernel

-- GAS pushes the remaining gas after its own two-gas charge.
def observed (run : MessageCall.Exit Accounts) : Option (List UInt8 × Nat) :=
  match run with | .returned _ bytes gas => some (bytes,gas) | _ => none
example : observed (invokeCode 11 [0x5a,0x5f,0x52,0x60,0x20,0x5f,0xf3] 7 30) =
    some (Contract.Interaction.wordBytes 28, 15) := by decide +kernel

namespace Delegate
open Contract.Interaction (Word wordBytes)
set_option maxRecDepth 32768

private def sender : Address := 0x20
private def parent : Address := 0x21
private def lib : Address := 0x22

-- DELEGATECALL with empty input/output, then return its success word.
private def dispatch : List UInt8 :=
  [0x5f,0x5f,0x5f,0x5f,0x60,0x22,0x5a,0xf4,0x5f,0x52,0x60,0x20,0x5f,0xf3]
-- Store CALLVALUE, CALLER and ADDRESS in slots 0 through 2.
private def writes : List UInt8 :=
  [0x34,0x5f,0x55,0x33,0x60,1,0x55,0x30,0x60,2,0x55]

private def entry (tail : List UInt8) : Accounts :=
  let world : World := { balances := fun a => if a = sender then 100 else 0
                         code := fun a => if a = parent then dispatch else if a = lib then writes ++ tail else [] }
  Accounts.beginTransaction world ⟨world.storage, fun _ _ => false, 0⟩ (fun a => a == sender || a == parent || precompile a)

private def observed (r : MessageCall.Exit Accounts) : Option (List UInt8 × List Nat) :=
  match r with
  | .returned a b _ => some (b, [(a.world.storage parent 0).toNat,(a.world.storage parent 1).toNat,
      (a.world.storage parent 2).toNat,(a.world.storage lib 0).toNat,a.world.balances sender,
      a.world.balances parent,a.world.balances lib,if a.warm lib then 1 else 0])
  | _ => none

example : observed (executeMessage 64 ⟨entry [0],sender,parent,5,[],0,false,200000⟩) =
    some (wordBytes 1, [5,32,33,0,95,5,0,1]) := by decide +kernel

-- The delegated writes roll back while the outer transfer and warming survive.
example : observed (executeMessage 64 ⟨entry [0x5f,0x5f,0xfd],sender,parent,5,[],0,false,200000⟩) =
    some (wordBytes 0, [0,0,0,0,95,5,0,1]) := by decide +kernel

example : observed (executeMessage 64 ⟨entry [0],sender,parent,0,[],0,true,200000⟩) =
    some (wordBytes 0, [0,0,0,0,100,0,0,1]) := by decide +kernel
end Delegate

namespace Creation
private def state : Accounts :=
  let world : World := {balances := fun a => if a = 32 then 90 else if a = 33 then 9 else 0}
  Accounts.beginTransaction world ⟨world.storage, fun _ _ => false, 0⟩ (fun _ => false)

private def initImage (tail : List UInt8) : List UInt8 := [0x34,0x5f,0x55] ++ tail
private def create (tail : List UInt8) :=
  createMessage 64 (initImage tail) state ⟨32,33⟩ ⟨rfl,rfl,fun _ => rfl⟩ 11 0 100000

private def installed (result : MessageCall.Exit Accounts) : Option (List Nat × List UInt8) :=
  match result with
  | .returned a bytes _ => some ([a.world.balances 32, a.world.balances 33, a.world.nonces 33,
      (a.world.storage 33 0).toNat], bytes)
  | _ => none

-- CALLVALUE is visible during initialization. A prefunded target retains its
-- balance, and the sender is charged once when the new runtime is installed.
example : installed (create [0x5f,0x5f,0xf3]) = some ([79,20,1,11], []) := by decide +kernel
example : status (create [0x60,0xef,0x5f,0x52,0x60,1,0x60,31,0xf3]) = "exceptional" := by decide +kernel
end Creation

namespace Transient
private def owner : Address := 33
private def library : Address := 34
private def entry (parent child : List UInt8) : Accounts :=
  let world : World := {code := fun a => if a = owner then parent else if a = library then child else []}
  Accounts.beginTransaction world ⟨world.storage, fun _ _ => false, 0⟩ (fun _ => false)
private def run (parent child : List UInt8) (gas : Nat) (isStatic := false) :=
  executeMessage 96 ⟨entry parent child, 32, owner, 0, [], 0, isStatic, gas⟩
private def slots : MessageCall.Exit Accounts → Option (Nat × Nat × Nat)
  | .returned a _ gas => some ((a.transient owner 0).toNat, (a.transient library 0).toNat, gas)
  | _ => none
private def store : List UInt8 := [0x60,7,0x5f,0x5d,0]
example : slots (run store [] 105) = some (7,0,0) := by decide +kernel
example : status (run store [] 104) = "exceptional" := by decide +kernel
example : status (run store [] 105 true) = "exceptional" := by decide +kernel
example : slots (run [0x5f,0x5c,0] [] 102 true) = some (0,0,0) := by decide +kernel
-- Observe the transient word immediately after returning from delegated code.
private def parent := ([0x5f,0x5f,0x5f,0x5f,0x60,0x22,0x5a,0xf4,0x50,
  0x5f,0x5c,0x5f,0x52,0x60,0x20,0x5f,0xf3] : List UInt8)
private def result : MessageCall.Exit Accounts → Option (List UInt8 × Nat × Nat)
  | .returned a bytes _ => some (bytes,(a.transient owner 0).toNat,(a.transient library 0).toNat)
  | _ => none
example : result (run parent store 30000) = some (Contract.Interaction.wordBytes 7,7,0) := by decide +kernel
example : result (run parent [0x60,7,0x5f,0x5d,0x5f,0x5f,0xfd] 30000) =
    some (Contract.Interaction.wordBytes 0,0,0) := by decide +kernel
end Transient

private def copyObservation (input : Input) (machine : Machine) :
    Option (Nat × Nat × List UInt8) :=
  match Contract.Evm.step [0x37] input machine with
  | .next cost after => some (cost, after.memoryWords, after.memory.read 0 5)
  | _ => none

example : copyObservation ⟨[1,2],0⟩ {stack := [1,1,3], memoryWords := 1, memory := fun _ => 0xaa} =
    some (6,1,[0xaa,2,0,0,0xaa]) := by decide +kernel
example : copyObservation {} {stack := [31,9,2]} = some (12,2,[0,0,0,0,0]) := by decide +kernel
example : copyObservation {} {stack := [2^255,2^255,0]} = some (3,0,[0,0,0,0,0]) := by decide +kernel
example : copyObservation {} {stack := [0,0]} = none := by decide +kernel

namespace AccountReads
private def world : World := { balances := fun a => if a = 34 then 7 else 0 }
private def base := Accounts.beginTransaction world ⟨world.storage, fun _ _ => false, 0⟩ (fun _ => false)
private def read (op : AccountRead) (a : Accounts) (stack : List Contract.Interaction.Word) :=
  op.step ⟨{stack := stack},a,10000,[]⟩
private def view (x : Guarded.Step Parent Halt) : Option (Nat × Nat × Bool) :=
  match x with
  | .next gas _ p => some (gas, p.machine.stack.head!.toNat, p.accounts.warm 34)
  | _ => none

example : view (read .balance base [2^160 + 34]) = some (2600,7,true) := by decide +kernel
example : view (read .codeSize (base.touch 34) [34]) = some (100,0,true) := by decide +kernel
example : view (read .codeHash base [35]) = some (2600,0,false) := by decide +kernel
example : view (read .codeHash base [34]) =
    some (2600,0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470,true) := by decide +kernel
example : (match read .balance base [] with | .fault => true | _ => false) = true := rfl
example : (match read .balance {base with world := {world with balances := fun _ => 2^256}} [34] with
  | .unsupported op => op == 0x31 | _ => false) = true := by decide +kernel
end AccountReads

namespace GasSamples
private def samples (code : List UInt8) (n gas : Nat) : Option (List Nat × Nat × Nat) :=
  let root : Child := ⟨accounts code,100,11,0,[],0,false,gas⟩
  (gasPrefix code root.invocation n root.start).map fun point =>
    (point.samples, point.state.remaining, point.state.machine.pc)

example : samples [0x5a,0x50,0x5a,0x00] 3 10 = some ([8,4],4,3) := by decide +kernel
example : samples [0x5a] 1 2 = some ([0],0,1) := by decide +kernel
example : samples [0x5a] 1 1 = none := by decide +kernel
example : samples [0xfa] 1 20000 = none := by decide +kernel
example : samples [0x00] 1 2 = none := by decide +kernel
example : samples [0x5a] 0 1 = some ([],1,0) := by decide +kernel
end GasSamples

namespace ExternalEnvironment
example (outer : Contract.Interaction.State) (ctx : Context) (p : Parent) (a : Arguments)
    (inherited : ctx.isStatic = true) (direct : a.isStatic = false) :
    let q := directRequest (directSource outer ctx p) a
    q.kind = .call ∧ q.readOnly = true := by
  simp [directRequest,directSource,directKind,Contract.Interaction.State.callRequest,direct,inherited]

example (s : Contract.Interaction.State) (b : MessageCall.Budget) (reached : Accounts) (data : List UInt8)
    (locked : s.context.readOnly = true) (changed : reached.sourceWorld ≠ s.world) :
    ¬ AdmissibleReply .call s b (.returned reached data b.entered) := by
  intro admitted
  exact changed (admitted.2.2 (Or.inr locked))

example (s : Contract.Interaction.State) (b : MessageCall.Budget) (reached : Accounts) (data : List UInt8)
    (changed : reached.sourceWorld ≠ s.world) : ¬ AdmissibleReply .staticcall s b (.returned reached data 0) := by
  intro admitted
  exact changed (admitted.2.2 (Or.inl rfl))

example (s : Contract.Interaction.State) (b : MessageCall.Budget) (bytes : List UInt8) :
    ¬ AdmissibleReply .call s b (.reverted bytes (b.entered+1)) := Nat.not_succ_le_self _

example (s : Contract.Interaction.State) (b : MessageCall.Budget) : ¬ AdmissibleReply .call s b .exhausted := id
example (speculative : Contract.Interaction.World) (data : List UInt8) (left : Nat) :
    foreignResponse speculative (.reverted data left) = some ⟨false,speculative,data⟩ := rfl
example (s : Contract.Interaction.State) (b : MessageCall.Budget) (reached : Accounts) (fits : reached.Fits)
    (writable : s.context.readOnly = false) :
    AdmissibleReply .call s b (.returned reached [] b.entered) := by
  exact ⟨Nat.le_refl _, fits, by simp [writable]⟩
-- The observer distinguishes the actual CALL from STATICCALL in the same
-- read-only context. A hostile returned world cannot commit in either case.
private def reportKind : Contract.Interaction.Oracle := fun q w =>
  ⟨true, {w with storage := fun _ _ => 99}, [if q.kind == .call && q.readOnly then 1 else 0]⟩
private def readOnlyState : Contract.Interaction.State := {context := {readOnly := true}}
private def projectReply (r : Except Contract.Interaction.Fault (Contract.Interaction.Word × Contract.Interaction.State)) :=
  r.toOption.map fun (success, s) => (success, s.returndata, s.world.storage 0 0)
example : projectReply (Contract.Interaction.external reportKind readOnlyState .call [100,33,0,0,0,0,0] true) =
    some (1, [1], 0) := rfl
example : projectReply (Contract.Interaction.external reportKind readOnlyState .staticcall [100,33,0,0,0,0] true) =
    some (1, [0], 0) := rfl
example : (Contract.Interaction.external reportKind readOnlyState .call [100,33,1,0,0,0,0] true).toOption.isNone := rfl
end ExternalEnvironment

namespace OrderedActions
open Solidity.Conformance.MessageTrace

-- The child has empty code. The caller executes both opcodes before reverting.
private def emptyCall : List UInt8 := [0x5f,0x5f,0x5f,0x5f,0x5f,0x60,0x21,0x61,3,0xe8,0xf1,0x50]
private def emptyStatic : List UInt8 := [0x5f,0x5f,0x5f,0x5f,0x60,0x21,0x61,3,0xe8,0xfa,0x50]
private def program := emptyCall ++ emptyStatic ++ [0x5f,0x5f,0xfd]
private def msg : Child := ⟨Accounts.beginTransaction {code := fun a => if a = 32 then program else []}
  ⟨fun _ _ => 0, fun _ _ => false, 0⟩ (fun _ => false),100,32,0,[],0,false,30000⟩

example : Solidity.Conformance.MessageTrace.observed 64 program msg.invocation msg.start = some (.reverted [], [
    .enterCall .call 32 33 33 0 [], .leaveCall (.returned []),
    .enterCall .staticcall 32 33 33 0 [], .leaveCall (.returned [])]) := rfl
example : Solidity.Conformance.MessageTrace.observed 1 program msg.invocation msg.start = none := rfl
end OrderedActions

end Solidity.Conformance.MessageOpcodeTests
