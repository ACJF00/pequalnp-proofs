import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2048 in
theorem PEqualNP.Outside.L_lib_7695 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (3 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x2 ∧ (keep = false ∨ x2 ≠ x3) ∧ x2 ≠ x4 ∧ x3 ≠ x4; ∀ a b : Fin 3, (fits true a b ↔ (3 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (88 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
