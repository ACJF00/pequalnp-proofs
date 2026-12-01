import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5461_aux

def cover : Finset (Fin 6 → Fin 3) :=
  {![0, 0, 0, 2, 2, 0], ![0, 0, 1, 1, 1, 2], ![0, 1, 0, 2, 0, 2], ![0, 2, 0, 0, 1, 1],
   ![0, 2, 1, 0, 0, 1], ![1, 0, 0, 2, 0, 1], ![1, 1, 0, 1, 1, 2], ![1, 1, 2, 0, 2, 0],
   ![1, 2, 1, 0, 1, 2], ![2, 0, 0, 1, 0, 0], ![2, 1, 1, 0, 1, 2], ![2, 1, 1, 1, 2, 0],
   ![2, 1, 2, 1, 0, 1]}

set_option maxRecDepth 100000 in
theorem card_le : cover.card ≤ 13 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : ∀ x : Fin 6 → Bool,
    (Nat.testBit ((3655976845 : Nat) + (417713750 : Nat) * 4294967296)
      (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  decide

end PEqualNP.Outside.L_lib_5461_aux

theorem PEqualNP.Outside.L_lib_5461 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3655976845 : Nat) + (417713750 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) :=
  ⟨PEqualNP.Outside.L_lib_5461_aux.cover, PEqualNP.Outside.L_lib_5461_aux.card_le,
    PEqualNP.Outside.L_lib_5461_aux.main⟩
