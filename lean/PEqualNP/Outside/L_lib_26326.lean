import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26326_aux

set_option maxRecDepth 100000 in
theorem core : ∀ a0 a1 : Fin 3, a0 ≠ a1 → ∀ a4 : Fin 3, a0 ≠ a4 → ∀ a8 : Fin 3, a0 ≠ a8 → a1 ≠ a8 →
    a4 ≠ a8 → ∀ a9 : Fin 3, a1 ≠ a9 → a8 ≠ a9 → ∀ a6 : Fin 3, a0 ≠ a6 → a4 ≠ a6 →
    ∀ a3 : Fin 3, a1 ≠ a3 → a3 ≠ a6 → ∀ a7 : Fin 3, a0 ≠ a7 → a6 ≠ a7 →
    ∀ a2 : Fin 3, a2 ≠ a3 → a2 ≠ a4 → ∀ a5 : Fin 3, a2 ≠ a5 → a5 ≠ a7 → a5 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26326_aux

theorem PEqualNP.Outside.L_lib_26326 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 6), (0, 7), (0, 8), (1, 3), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (3, 6), (4, 6), (4, 8), (5, 7), (5, 9), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26326_aux.core (col 0) (col 1) (h (0, 1) (by simp))
    (col 4) (h (0, 4) (by simp)) (col 8) (h (0, 8) (by simp)) (h (1, 8) (by simp))
    (h (4, 8) (by simp)) (col 9) (h (1, 9) (by simp)) (h (8, 9) (by simp))
    (col 6) (h (0, 6) (by simp)) (h (4, 6) (by simp))
    (col 3) (h (1, 3) (by simp)) (h (3, 6) (by simp))
    (col 7) (h (0, 7) (by simp)) (h (6, 7) (by simp))
    (col 2) (h (2, 3) (by simp)) (h (2, 4) (by simp))
    (col 5) (h (2, 5) (by simp)) (h (5, 7) (by simp)) (h (5, 9) (by simp))
