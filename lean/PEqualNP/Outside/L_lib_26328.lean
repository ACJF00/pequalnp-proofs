import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26328_aux

theorem core : ∀ c7 c2 : Fin 3, c2 ≠ c7 → ∀ c3 : Fin 3, c3 ≠ c7 → c2 ≠ c3 →
    ∀ c4 : Fin 3, c2 ≠ c4 → c4 ≠ c7 → ∀ c9 : Fin 3, c3 ≠ c9 → c7 ≠ c9 →
    ∀ c8 : Fin 3, c4 ≠ c8 → c8 ≠ c9 → ∀ c0 : Fin 3, c0 ≠ c2 → c0 ≠ c8 →
    ∀ c5 : Fin 3, c0 ≠ c5 → c5 ≠ c7 → ∀ c6 : Fin 3, c5 ≠ c6 → c6 ≠ c7 →
    ∀ c1 : Fin 3, c1 ≠ c2 → c1 ≠ c6 → c1 ≠ c8 → False := by
  decide

end PEqualNP.Outside.L_lib_26328_aux

theorem PEqualNP.Outside.L_lib_26328 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 5), (0, 8), (1, 2), (1, 6), (1, 8), (2, 3), (2, 4), (2, 7), (3, 7), (3, 9), (4, 7), (4, 8), (5, 6), (5, 7), (6, 7), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26328_aux.core (col 7) (col 2) (h (2, 7) (by simp))
    (col 3) (h (3, 7) (by simp)) (h (2, 3) (by simp))
    (col 4) (h (2, 4) (by simp)) (h (4, 7) (by simp))
    (col 9) (h (3, 9) (by simp)) (h (7, 9) (by simp))
    (col 8) (h (4, 8) (by simp)) (h (8, 9) (by simp))
    (col 0) (h (0, 2) (by simp)) (h (0, 8) (by simp))
    (col 5) (h (0, 5) (by simp)) (h (5, 7) (by simp))
    (col 6) (h (5, 6) (by simp)) (h (6, 7) (by simp))
    (col 1) (h (1, 2) (by simp)) (h (1, 6) (by simp)) (h (1, 8) (by simp))
