import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26323_aux

theorem key : ∀ a0 a2 : Fin 3, a0 ≠ a2 → ∀ a7 : Fin 3, a0 ≠ a7 → ∀ a8 : Fin 3, a0 ≠ a8 →
    ∀ a6 : Fin 3, a2 ≠ a6 → a6 ≠ a7 → ∀ a3 : Fin 3, a2 ≠ a3 → a3 ≠ a6 →
    ∀ a5 : Fin 3, a2 ≠ a5 → a3 ≠ a5 → ∀ a1 : Fin 3, a1 ≠ a5 → a1 ≠ a7 → a1 ≠ a8 →
    ∀ a9 : Fin 3, a1 ≠ a9 → a5 ≠ a9 → a8 ≠ a9 →
    ∀ a4 : Fin 3, a3 ≠ a4 → a4 ≠ a8 → a4 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26323_aux

theorem PEqualNP.Outside.L_lib_26323 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 3), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 8), (4, 9), (5, 9), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have g : ∀ a b : ℕ, (a, b) ∈ [(0, 2), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 3),
      (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 8), (4, 9), (5, 9), (6, 7), (8, 9)] →
      col a ≠ col b := fun a b hm => h (a, b) hm
  exact PEqualNP.Outside.L_lib_26323_aux.key (col 0) (col 2) (g 0 2 (by simp))
    (col 7) (g 0 7 (by simp)) (col 8) (g 0 8 (by simp))
    (col 6) (g 2 6 (by simp)) (g 6 7 (by simp))
    (col 3) (g 2 3 (by simp)) (g 3 6 (by simp))
    (col 5) (g 2 5 (by simp)) (g 3 5 (by simp))
    (col 1) (g 1 5 (by simp)) (g 1 7 (by simp)) (g 1 8 (by simp))
    (col 9) (g 1 9 (by simp)) (g 5 9 (by simp)) (g 8 9 (by simp))
    (col 4) (g 3 4 (by simp)) (g 4 8 (by simp)) (g 4 9 (by simp))
