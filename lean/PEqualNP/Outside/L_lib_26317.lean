import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26317_aux

theorem aux : ∀ c0 : Fin 3, ∀ c2 : Fin 3, c0 ≠ c2 → ∀ c6 : Fin 3, c0 ≠ c6 → c2 ≠ c6 →
    ∀ c5 : Fin 3, c2 ≠ c5 → c5 ≠ c6 → ∀ c3 : Fin 3, c3 ≠ c5 → c3 ≠ c6 →
    ∀ c7 : Fin 3, c0 ≠ c7 → c6 ≠ c7 → ∀ c4 : Fin 3, c0 ≠ c4 → c3 ≠ c4 →
    ∀ c9 : Fin 3, c4 ≠ c9 → c7 ≠ c9 → ∀ c1 : Fin 3, c1 ≠ c4 → c1 ≠ c5 →
    ∀ c8 : Fin 3, c1 ≠ c8 → c4 ≠ c8 → c8 ≠ c9 → False := by
  decide

end PEqualNP.Outside.L_lib_26317_aux

theorem PEqualNP.Outside.L_lib_26317 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 4), (0, 6), (0, 7), (1, 4), (1, 5), (1, 8), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 8), (4, 9), (5, 6), (6, 7), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_26317_aux.aux (col 0) (col 2) (h (0, 2) (by simp))
    (col 6) (h (0, 6) (by simp)) (h (2, 6) (by simp))
    (col 5) (h (2, 5) (by simp)) (h (5, 6) (by simp))
    (col 3) (h (3, 5) (by simp)) (h (3, 6) (by simp))
    (col 7) (h (0, 7) (by simp)) (h (6, 7) (by simp))
    (col 4) (h (0, 4) (by simp)) (h (3, 4) (by simp))
    (col 9) (h (4, 9) (by simp)) (h (7, 9) (by simp))
    (col 1) (h (1, 4) (by simp)) (h (1, 5) (by simp))
    (col 8) (h (1, 8) (by simp)) (h (4, 8) (by simp)) (h (8, 9) (by simp))
