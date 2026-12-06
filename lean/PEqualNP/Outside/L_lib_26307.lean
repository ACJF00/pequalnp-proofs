import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26307_aux

set_option synthInstance.maxSize 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem key : ∀ x1 x2 : Fin 3, x1 ≠ x2 →
    ∀ x3 : Fin 3, x1 ≠ x3 → x2 ≠ x3 →
    ∀ x7 : Fin 3, x1 ≠ x7 → x2 ≠ x7 →
    ∀ x4 : Fin 3, x1 ≠ x4 → x4 ≠ x7 →
    ∀ x8 : Fin 3, x4 ≠ x8 →
    ∀ x0 : Fin 3, x0 ≠ x1 → x0 ≠ x8 →
    ∀ x6 : Fin 3, x0 ≠ x6 → x1 ≠ x6 →
    ∀ x5 : Fin 3, x2 ≠ x5 → x5 ≠ x6 →
    ∀ x9 : Fin 3, x2 ≠ x9 → x3 ≠ x9 → x5 ≠ x9 → x8 ≠ x9 → False := by
  decide

end PEqualNP.Outside.L_lib_26307_aux

theorem PEqualNP.Outside.L_lib_26307 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 6), (0, 8), (1, 2), (1, 3), (1, 4), (1, 6), (1, 7), (2, 3), (2, 5), (2, 7), (2, 9), (3, 9), (4, 7), (4, 8), (5, 6), (5, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_26307_aux.key (col 1) (col 2) (h (1, 2) (by simp))
    (col 3) (h (1, 3) (by simp)) (h (2, 3) (by simp))
    (col 7) (h (1, 7) (by simp)) (h (2, 7) (by simp))
    (col 4) (h (1, 4) (by simp)) (h (4, 7) (by simp))
    (col 8) (h (4, 8) (by simp))
    (col 0) (h (0, 1) (by simp)) (h (0, 8) (by simp))
    (col 6) (h (0, 6) (by simp)) (h (1, 6) (by simp))
    (col 5) (h (2, 5) (by simp)) (h (5, 6) (by simp))
    (col 9) (h (2, 9) (by simp)) (h (3, 9) (by simp)) (h (5, 9) (by simp)) (h (8, 9) (by simp))
