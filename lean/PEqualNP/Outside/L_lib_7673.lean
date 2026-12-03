import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7673 : let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit a.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ (keep = false ∨ a ≠ b) ∧ a ≠ x2 ∧ a ≠ x3 ∧ a ≠ x6 ∧ b ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x5 ∧ x3 ≠ x6 ∧ x4 ≠ x5; ∀ a b : Fin 3, (fits true a b ↔ (38 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (16 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits a b
  fin_cases a <;> fin_cases b <;> refine ⟨?_, ?_⟩ <;> simp only [fits] <;> decide
