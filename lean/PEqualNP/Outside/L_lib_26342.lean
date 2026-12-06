import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26342_aux

set_option maxRecDepth 100000 in
theorem key : ∀ c0 c2 : Fin 3, c0 ≠ c2 → ∀ c4 : Fin 3, c0 ≠ c4 → c2 ≠ c4 →
    ∀ c1 : Fin 3, c1 ≠ c2 → c1 ≠ c4 →
    ∀ c8 : Fin 3, c0 ≠ c8 → c4 ≠ c8 →
    ∀ c3 : Fin 3, c0 ≠ c3 → c3 ≠ c8 →
    ∀ c9 : Fin 3, c1 ≠ c9 → c8 ≠ c9 →
    ∀ c5 : Fin 3, c4 ≠ c5 →
    ∀ c7 : Fin 3, c3 ≠ c7 → c5 ≠ c7 →
    ∀ c6 : Fin 3, c5 ≠ c6 → c6 ≠ c7 → c6 ≠ c9 → False := by
  decide

end PEqualNP.Outside.L_lib_26342_aux

theorem PEqualNP.Outside.L_lib_26342 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 4), (0, 8), (1, 2), (1, 4), (1, 9), (2, 4), (3, 7), (3, 8), (4, 5), (4, 8), (5, 6), (5, 7), (6, 7), (6, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26342_aux.key (col 0) (col 2) (h (0, 2) (by simp))
    (col 4) (h (0, 4) (by simp)) (h (2, 4) (by simp))
    (col 1) (h (1, 2) (by simp)) (h (1, 4) (by simp))
    (col 8) (h (0, 8) (by simp)) (h (4, 8) (by simp))
    (col 3) (h (0, 3) (by simp)) (h (3, 8) (by simp))
    (col 9) (h (1, 9) (by simp)) (h (8, 9) (by simp))
    (col 5) (h (4, 5) (by simp))
    (col 7) (h (3, 7) (by simp)) (h (5, 7) (by simp))
    (col 6) (h (5, 6) (by simp)) (h (6, 7) (by simp)) (h (6, 9) (by simp))
