/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Interaction.Eval

namespace Contract.Interaction.FunctionPruning

def localOnly : Stmt → Bool
  | .call .. | .branch .. | .scope .. | .while_ .. | .for_ .. => false
  | _ => true

/-- Track calls in both arms of every branch and in both blocks of a loop.
    A foreign invocation consults the same oracle on both sides. -/
inductive Uses (keep : String → Bool) : Stmt → Prop
  | local_ (s : Stmt) (h : localOnly s = true) : Uses keep s
  | call (names fn args) (retained : keep fn = true) : Uses keep (.call names fn args)
  | scope (b) (body : ∀ i ∈ b, Uses keep i) : Uses keep (.scope b)
  | branch (c yes no) (first : ∀ i ∈ yes, Uses keep i) (second : ∀ i ∈ no, Uses keep i) :
      Uses keep (.branch c yes no)
  | while_ (c b) (body : ∀ i ∈ b, Uses keep i) : Uses keep (.while_ c b)
  | for_ (b p) (body : ∀ i ∈ b, Uses keep i) (post : ∀ i ∈ p, Uses keep i) : Uses keep (.for_ b p)

abbrev Closed (keep : String → Bool) (code : List Stmt) := ∀ i ∈ code, Uses keep i
def retain (keep : String → Bool) (helpers : List Function) := helpers.filter (fun f => keep f.name)

private theorem lookup (keep : String → Bool) (name : String) (used : keep name = true)
    (helpers : List Function) :
    (retain keep helpers).find? (·.name == name) = helpers.find? (·.name == name) := by
  induction helpers with
  | nil => rfl
  | cons f fs ih =>
    by_cases same : f.name = name
    · simp [retain, same, used]
    · by_cases kept : keep f.name = true <;> simpa [retain, kept, same] using ih

private theorem oneClosed (h : Uses keep i) : Closed keep [i] := by
  intro j mem
  obtain rfl := List.mem_singleton.mp mem
  exact h

/-- The whole result agrees, including interpreter exhaustion, faults, nonlocal
    control and all source effects. Fuel and the external oracle are shared. -/
theorem prune (keep : String → Bool) (helpers : List Function)
    (closed : ∀ f ∈ helpers, keep f.name = true → Closed keep f.body)
    (oracle : Oracle) (fuel : Nat) (s : State) (code : List Stmt) (safe : Closed keep code) :
    run oracle (retain keep helpers) fuel s code = run oracle helpers fuel s code := by
  induction fuel generalizing s code with
  | zero => rfl
  | succ fuel ih =>
    cases code with
    | nil => rfl
    | cons i rest =>
      have head := safe i (by simp)
      have tail : Closed keep rest := fun j mem => safe j (List.mem_cons_of_mem i mem)
      have stepEq :
          step oracle (retain keep helpers) (run oracle (retain keep helpers) fuel) s i =
            step oracle helpers (run oracle helpers fuel) s i := by
        cases head with
        | local_ i h => cases i <;> first | rfl | cases h
        | scope b h => simp only [step, fun t => ih t b h]
        | branch c yes no first second =>
          have choice (v : Word) : Closed keep (if v = 0 then no else yes) := by split <;> assumption
          simp only [step, fun t v => ih t _ (choice v)]
        | while_ c b body => simp only [step, fun t => ih t b body, fun t => ih t _ (oneClosed (.while_ c b body))]
        | for_ b p body post => simp only [step, fun t => ih t b body, fun t => ih t p post, fun t => ih t _ (oneClosed (.for_ b p body post))]
        | call names fn args marked =>
          rw [step, step, lookup keep fn marked]
          cases h : helpers.find? (·.name == fn) with
          | none => rfl
          | some f =>
            have mem := List.mem_of_find?_eq_some h
            have nm : f.name = fn := eq_of_beq (List.find?_some (p := fun g : Function => g.name == fn) h)
            simp only [fun t => ih t f.body (closed f mem (nm ▸ marked))]
      simp only [run, stepEq, fun t => ih t rest tail]

end Contract.Interaction.FunctionPruning
