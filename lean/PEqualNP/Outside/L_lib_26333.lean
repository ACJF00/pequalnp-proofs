import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26333_aux

theorem key : ∀ a0 a5 : Fin 3, a0 ≠ a5 → ∀ a6 : Fin 3, a0 ≠ a6 → a5 ≠ a6 →
    ∀ a1 : Fin 3, a1 ≠ a5 → a1 ≠ a6 →
    ∀ a3 : Fin 3, a1 ≠ a3 → a3 ≠ a5 →
    ∀ a9 : Fin 3, a3 ≠ a9 → a5 ≠ a9 →
    ∀ a7 : Fin 3, a0 ≠ a7 → a3 ≠ a7 →
    ∀ a4 : Fin 3, a1 ≠ a4 → a4 ≠ a6 →
    ∀ a8 : Fin 3, a0 ≠ a8 → a4 ≠ a8 →
    ∀ a2 : Fin 3, a2 ≠ a7 → a2 ≠ a8 → a2 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26333_aux

theorem PEqualNP.Outside.L_lib_26333 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 7), (3, 9), (4, 6), (4, 8), (5, 6), (5, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_26333_aux.key (col 0) (col 5) (h (0, 5) (by simp))
    (col 6) (h (0, 6) (by simp)) (h (5, 6) (by simp))
    (col 1) (h (1, 5) (by simp)) (h (1, 6) (by simp))
    (col 3) (h (1, 3) (by simp)) (h (3, 5) (by simp))
    (col 9) (h (3, 9) (by simp)) (h (5, 9) (by simp))
    (col 7) (h (0, 7) (by simp)) (h (3, 7) (by simp))
    (col 4) (h (1, 4) (by simp)) (h (4, 6) (by simp))
    (col 8) (h (0, 8) (by simp)) (h (4, 8) (by simp))
    (col 2) (h (2, 7) (by simp)) (h (2, 8) (by simp)) (h (2, 9) (by simp))
