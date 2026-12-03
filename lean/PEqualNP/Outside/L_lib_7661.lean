import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Bitwise
import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
theorem PEqualNP.Outside.L_lib_7661 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 : Fin 3, (6 : Nat).testBit a.val = true ∧ (5 : Nat).testBit b.val = true ∧ (3 : Nat).testBit x2.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ (keep = false ∨ b ≠ x2) ∧ x2 ≠ x3; ∀ a b : Fin 3, (fits true a b ↔ (352 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (8 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  simp only [fits]
  decide
