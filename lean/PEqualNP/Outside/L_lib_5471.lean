import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5471_aux

def cover : Finset (Fin 6 → Fin 3) :=
  {![0, 0, 0, 2, 0, 0], ![0, 0, 1, 0, 2, 1], ![0, 1, 0, 0, 2, 2], ![0, 1, 2, 0, 0, 2],
   ![0, 1, 2, 1, 2, 1], ![1, 0, 0, 0, 0, 2], ![1, 0, 1, 1, 2, 0], ![1, 0, 1, 2, 1, 2],
   ![1, 1, 0, 2, 2, 0], ![1, 1, 2, 1, 1, 2], ![1, 2, 1, 0, 1, 1], ![2, 0, 0, 1, 1, 0]}

set_option maxRecDepth 10000 in
theorem card_le : cover.card ≤ 12 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem main : ∀ x : Fin 6 → Bool,
    (Nat.testBit ((2871798095 : Nat) + (3971236950 : Nat) * 4294967296)
      (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  decide

end PEqualNP.Outside.L_lib_5471_aux

theorem PEqualNP.Outside.L_lib_5471 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 12 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2871798095 : Nat) + (3971236950 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) :=
  ⟨PEqualNP.Outside.L_lib_5471_aux.cover, PEqualNP.Outside.L_lib_5471_aux.card_le,
    PEqualNP.Outside.L_lib_5471_aux.main⟩
