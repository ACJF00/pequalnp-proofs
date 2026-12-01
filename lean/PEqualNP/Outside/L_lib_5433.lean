import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5433_aux

def cover : Finset (Fin 6 → Fin 3) :=
  {![0, 0, 1, 2, 1, 2], ![0, 0, 2, 0, 0, 0], ![0, 1, 0, 2, 0, 0], ![0, 1, 1, 2, 2, 1],
   ![0, 1, 2, 1, 1, 1], ![0, 2, 1, 1, 0, 2], ![1, 0, 0, 2, 0, 0], ![1, 0, 0, 2, 1, 1],
   ![1, 1, 0, 1, 1, 0], ![1, 1, 1, 2, 1, 0], ![1, 2, 0, 1, 0, 1], ![2, 0, 1, 1, 2, 0],
   ![2, 1, 1, 1, 2, 1]}

end PEqualNP.Outside.L_lib_5433_aux

open PEqualNP.Outside.L_lib_5433_aux in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_5433 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3096475159 : Nat) + (3595754048 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  intro code
  refine ⟨cover, by decide, ?_⟩
  simp only [code]
  decide
