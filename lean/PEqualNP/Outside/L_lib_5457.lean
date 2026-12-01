import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5457 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 12 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3088111882 : Nat) + (122801516 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  intro code
  refine ⟨{![0, 0, 0, 2, 1, 1], ![0, 0, 1, 0, 1, 2], ![0, 0, 2, 1, 0, 0], ![0, 1, 1, 0, 2, 1],
    ![0, 2, 0, 1, 2, 1], ![1, 0, 1, 0, 0, 1], ![1, 1, 2, 1, 2, 0], ![1, 2, 0, 0, 0, 0],
    ![2, 0, 0, 1, 1, 1], ![2, 0, 1, 1, 1, 0], ![2, 1, 0, 2, 0, 1], ![2, 1, 1, 1, 0, 2]},
    by decide, ?_⟩
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  simp only [code]
  rw [hx]
  generalize x 0 = b0, x 1 = b1, x 2 = b2, x 3 = b3, x 4 = b4, x 5 = b5
  simp only [Fin.sum_univ_six]
  revert b0 b1 b2 b3 b4 b5
  decide
