import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26334_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem key : ∀ a2 a9 : Fin 3, a2 ≠ a9 → ∀ a5 : Fin 3, a2 ≠ a5 → a5 ≠ a9 →
    ∀ a0 : Fin 3, a0 ≠ a2 → a0 ≠ a5 → ∀ a6 : Fin 3, a2 ≠ a6 → a6 ≠ a9 →
    ∀ a1 : Fin 3, a1 ≠ a2 → a1 ≠ a6 → ∀ a7 : Fin 3, a0 ≠ a7 → a2 ≠ a7 →
    ∀ a3 : Fin 3, a3 ≠ a7 → a3 ≠ a9 → ∀ a4 : Fin 3, a3 ≠ a4 → a4 ≠ a9 →
    ∀ a8 : Fin 3, a1 ≠ a8 → a2 ≠ a8 → a4 ≠ a8 → False := by
  decide

end PEqualNP.Outside.L_lib_26334_aux

theorem PEqualNP.Outside.L_lib_26334 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 5), (0, 7), (1, 2), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 4), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_26334_aux.key (col 2) (col 9) (h (2, 9) (by simp))
    (col 5) (h (2, 5) (by simp)) (h (5, 9) (by simp))
    (col 0) (h (0, 2) (by simp)) (h (0, 5) (by simp))
    (col 6) (h (2, 6) (by simp)) (h (6, 9) (by simp))
    (col 1) (h (1, 2) (by simp)) (h (1, 6) (by simp))
    (col 7) (h (0, 7) (by simp)) (h (2, 7) (by simp))
    (col 3) (h (3, 7) (by simp)) (h (3, 9) (by simp))
    (col 4) (h (3, 4) (by simp)) (h (4, 9) (by simp))
    (col 8) (h (1, 8) (by simp)) (h (2, 8) (by simp)) (h (4, 8) (by simp))
