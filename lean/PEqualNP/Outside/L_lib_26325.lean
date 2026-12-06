import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26325_aux

theorem key : ∀ x0 x5 : Fin 3, x0 ≠ x5 → ∀ x9 : Fin 3, x5 ≠ x9 →
    ∀ x3 : Fin 3, x3 ≠ x5 → x3 ≠ x9 → ∀ x4 : Fin 3, x3 ≠ x4 → x4 ≠ x5 →
    ∀ x2 : Fin 3, x2 ≠ x3 → x2 ≠ x4 → ∀ x6 : Fin 3, x0 ≠ x6 → x2 ≠ x6 →
    ∀ x7 : Fin 3, x2 ≠ x7 → x6 ≠ x7 → x7 ≠ x9 →
    ∀ x1 : Fin 3, x1 ≠ x7 → x1 ≠ x9 →
    ∀ x8 : Fin 3, x0 ≠ x8 → x1 ≠ x8 → x4 ≠ x8 → False := by
  decide

end PEqualNP.Outside.L_lib_26325_aux

theorem PEqualNP.Outside.L_lib_26325 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 6), (2, 7), (3, 4), (3, 5), (3, 9), (4, 5), (4, 8), (5, 9), (6, 7), (7, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26325_aux.key (col 0) (col 5) (h (0, 5) (by simp))
    (col 9) (h (5, 9) (by simp))
    (col 3) (h (3, 5) (by simp)) (h (3, 9) (by simp))
    (col 4) (h (3, 4) (by simp)) (h (4, 5) (by simp))
    (col 2) (h (2, 3) (by simp)) (h (2, 4) (by simp))
    (col 6) (h (0, 6) (by simp)) (h (2, 6) (by simp))
    (col 7) (h (2, 7) (by simp)) (h (6, 7) (by simp)) (h (7, 9) (by simp))
    (col 1) (h (1, 7) (by simp)) (h (1, 9) (by simp))
    (col 8) (h (0, 8) (by simp)) (h (1, 8) (by simp)) (h (4, 8) (by simp))
