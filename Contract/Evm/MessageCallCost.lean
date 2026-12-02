/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.MessageCall

namespace Contract.Evm.MessageCall
open Contract.Interaction (Word)

/-- Both caller memory ranges are decoded as full-width words. Their sum is
    calculated in Nat, including when the last byte lies beyond 2^256-1. -/
structure Ranges where
  inputOffset : Word
  inputSize : Word
  outputOffset : Word
  outputSize : Word

def Ranges.words (r : Ranges) (before : Nat) : Nat :=
  expandedWords (expandedWords before r.inputOffset.toNat r.inputSize.toNat) r.outputOffset.toNat r.outputSize.toNat

def Ranges.cost (r : Ranges) (before : Nat) := memoryCost (r.words before) - memoryCost before

private theorem old_le_expanded (words offset size : Nat) : words ≤ expandedWords words offset size := by
  by_cases empty : size = 0
  · simp [expandedWords, empty]
  · simpa only [expandedWords, ite_eq_right empty] using Nat.le_max_left words ((offset + size + 31) / 32)

private theorem monotone_memory (a b : Nat) (le : a ≤ b) : memoryCost a ≤ memoryCost b := by
  exact Nat.add_le_add (Nat.mul_le_mul_left 3 le) (Nat.div_le_div_right (Nat.mul_le_mul le le))

theorem ranges_cost (r : Ranges) (old : Nat) : r.cost old =
    expansionCost old r.inputOffset.toNat r.inputSize.toNat +
      expansionCost (expandedWords old r.inputOffset.toNat r.inputSize.toNat) r.outputOffset.toNat r.outputSize.toNat := by
  have first := monotone_memory _ _ (old_le_expanded old r.inputOffset.toNat r.inputSize.toNat)
  have both := monotone_memory _ _ (old_le_expanded (expandedWords old r.inputOffset.toNat r.inputSize.toNat)
    r.outputOffset.toNat r.outputSize.toNat)
  unfold Ranges.cost Ranges.words expansionCost
  omega

def admitRanges (r : Ranges) (old gas depth balance : Nat) (requested value : Word) (warm alive isStatic : Bool) :=
  admit gas (r.cost old) depth balance requested value warm alive isStatic

/-- At a permissible depth, a zero-value CALL can reserve any finite caller
    continuation budget and enter with exactly the requested word of child
    gas. The stated gas is a sufficient allocation; its availability remains
    an environment precondition for a gas-limited block or transaction. -/
theorem admits_budget (r : Ranges) (old keep depth balance : Nat) (want : Word)
    (warm alive isStatic : Bool) (depthOK : depth < 1024) :
    ∃ gas b, admitRanges r old gas depth balance want 0 warm alive isStatic = .entered b ∧
      b.entered = want.toNat ∧ keep ≤ b.retained := by
  let cap := 64 * (keep + want.toNat + 1)
  let overhead := r.cost old + extraCost warm alive 0
  refine ⟨overhead + cap, ⟨cap - want.toNat, want.toNat⟩, ?_, rfl, ?_⟩
  · have within : want.toNat ≤ cap - cap / 64 := by dsimp [cap]; omega
    have depth' : ¬1024 < depth + 1 := by omega
    simp [admitRanges, admit, quote, overhead, Nat.min_eq_left within, depth']
  · dsimp [cap]; omega

end Contract.Evm.MessageCall
