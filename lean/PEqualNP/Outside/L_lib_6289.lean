import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6289_aux

def cover : Finset (Fin 6 → Fin 3) :=
  {![0, 0, 0, 2, 0, 2], ![0, 0, 1, 0, 1, 2], ![0, 2, 0, 2, 0, 0], ![0, 2, 1, 1, 0, 1],
   ![0, 2, 2, 0, 1, 1], ![1, 0, 1, 2, 0, 2], ![1, 0, 2, 1, 1, 2], ![1, 1, 0, 0, 2, 0],
   ![1, 1, 0, 1, 2, 1], ![2, 0, 0, 2, 0, 0], ![2, 0, 1, 1, 2, 0], ![2, 0, 2, 0, 1, 1],
   ![2, 1, 1, 0, 0, 2], ![2, 1, 1, 1, 1, 2]}

end PEqualNP.Outside.L_lib_6289_aux

open PEqualNP.Outside.L_lib_6289_aux in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_6289 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4061673455 : Nat) + (3933698529 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  intro code
  refine ⟨cover, by decide, ?_⟩
  intro x
  have key : ∀ a b c d e f : Bool, (Nat.testBit ((4061673455 : Nat) + (3933698529 : Nat) * 4294967296) (code ![a, b, c, d, e, f]) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if (![a, b, c, d, e, f] : Fin 6 → Bool) i then 1 else 0)) := by
    decide
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]; exact key _ _ _ _ _ _
