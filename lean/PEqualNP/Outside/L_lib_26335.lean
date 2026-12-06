import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26335_aux

theorem key : ∀ a0 a2 : Fin 3, a0 ≠ a2 → ∀ a7 : Fin 3, a0 ≠ a7 → ∀ a9 : Fin 3, a0 ≠ a9 →
    ∀ a1 : Fin 3, a1 ≠ a2 → a1 ≠ a9 → ∀ a8 : Fin 3, a1 ≠ a8 → a2 ≠ a8 →
    ∀ a4 : Fin 3, a1 ≠ a4 → a4 ≠ a7 → a4 ≠ a8 → a4 ≠ a9 →
    ∀ a5 : Fin 3, a2 ≠ a5 → a5 ≠ a7 → ∀ a6 : Fin 3, a2 ≠ a6 → a5 ≠ a6 →
    ∀ a3 : Fin 3, a1 ≠ a3 → a3 ≠ a4 → a3 ≠ a6 → False := by
  decide

end PEqualNP.Outside.L_lib_26335_aux

theorem PEqualNP.Outside.L_lib_26335 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 7), (0, 9), (1, 2), (1, 3), (1, 4), (1, 8), (1, 9), (2, 5), (2, 6), (2, 8), (3, 4), (3, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have g : ∀ a b : ℕ, (a, b) ∈ [(0, 2), (0, 7), (0, 9), (1, 2), (1, 3), (1, 4), (1, 8), (1, 9), (2, 5), (2, 6), (2, 8), (3, 4), (3, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7)] → col a ≠ col b :=
    fun a b hm => h (a, b) hm
  exact PEqualNP.Outside.L_lib_26335_aux.key (col 0) (col 2) (g 0 2 (by simp))
    (col 7) (g 0 7 (by simp)) (col 9) (g 0 9 (by simp))
    (col 1) (g 1 2 (by simp)) (g 1 9 (by simp))
    (col 8) (g 1 8 (by simp)) (g 2 8 (by simp))
    (col 4) (g 1 4 (by simp)) (g 4 7 (by simp)) (g 4 8 (by simp)) (g 4 9 (by simp))
    (col 5) (g 2 5 (by simp)) (g 5 7 (by simp))
    (col 6) (g 2 6 (by simp)) (g 5 6 (by simp))
    (col 3) (g 1 3 (by simp)) (g 3 4 (by simp)) (g 3 6 (by simp))
