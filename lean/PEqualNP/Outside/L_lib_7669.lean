import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7669_aux

def F (keep : Bool) (a b : Fin 3) : Prop := ∃ x2 x3 x4 : Fin 3, (5 : Nat).testBit a.val = true ∧ (6 : Nat).testBit b.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ a ≠ b ∧ a ≠ x3 ∧ b ≠ x2 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ (keep = false ∨ x3 ≠ x4)

instance (keep : Bool) (a b : Fin 3) : Decidable (F keep a b) := by
  unfold F; infer_instance

theorem main : ∀ a b : Fin 3, (F true a b ↔ (130 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((F false a b ∧ ¬ F true a b) ↔ (4 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide

end PEqualNP.Outside.L_lib_7669_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_7669 : let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (5 : Nat).testBit a.val = true ∧ (6 : Nat).testBit b.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ a ≠ b ∧ a ≠ x3 ∧ b ≠ x2 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ (keep = false ∨ x3 ≠ x4); ∀ a b : Fin 3, (fits true a b ↔ (130 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (4 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  exact PEqualNP.Outside.L_lib_7669_aux.main
