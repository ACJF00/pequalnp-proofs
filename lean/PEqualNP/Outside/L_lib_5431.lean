import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5431_aux

def L : List (Fin 6 → Fin 3) :=
  [![0, 0, 2, 1, 2, 0], ![0, 0, 2, 2, 0, 2], ![0, 1, 2, 0, 2, 1], ![1, 0, 0, 2, 1, 2],
   ![1, 1, 1, 2, 2, 1], ![1, 2, 0, 0, 2, 0], ![1, 2, 0, 2, 1, 0], ![2, 0, 1, 0, 1, 0],
   ![2, 1, 0, 0, 1, 0], ![2, 1, 1, 2, 0, 1], ![2, 1, 2, 0, 0, 1], ![2, 1, 2, 1, 0, 0],
   ![2, 2, 1, 0, 0, 1]]

theorem code_eq (x : Fin 6 → Bool) : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
    (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
    (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
  simp [Fin.sum_univ_succ]
  omega

theorem main : ∀ x : Fin 6 → Bool,
    (Nat.testBit ((457104667 : Nat) + (2194067965 : Nat) * 4294967296)
      ((if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
       (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0)) = true ↔
     ∃ cube ∈ L, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  decide +kernel

end PEqualNP.Outside.L_lib_5431_aux

open PEqualNP.Outside.L_lib_5431_aux in
theorem PEqualNP.Outside.L_lib_5431 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((457104667 : Nat) + (2194067965 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  intro c
  refine ⟨L.toFinset, (List.toFinset_card_le L).trans (by decide), fun x => ?_⟩
  simp only [c, code_eq x, List.mem_toFinset]
  exact main x
