import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

set_option synthInstance.maxSize 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7701 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit a.val = true ∧ (6 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ b ≠ x3 ∧ b ≠ x4 ∧ b ≠ x5 ∧ (keep = false ∨ x2 ≠ x3) ∧ x2 ≠ x5 ∧ x2 ≠ x6 ∧ x3 ≠ x4 ∧ x5 ≠ x6; ∀ a b : Fin 3, (fits true a b ↔ (160 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (256 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  decide
