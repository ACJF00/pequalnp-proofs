import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26331_aux

theorem key : ∀ a b : Fin 3, a ≠ b → ∀ h : Fin 3, a ≠ h → b ≠ h → ∀ i : Fin 3, a ≠ i → b ≠ i →
    ∀ c : Fin 3, c ≠ h → ∀ e : Fin 3, c ≠ e → b ≠ e → e ≠ i → ∀ j : Fin 3, c ≠ j → e ≠ j →
    ∀ d : Fin 3, c ≠ d → d ≠ j → ∀ f : Fin 3, c ≠ f → d ≠ f →
    ∀ g : Fin 3, b ≠ g → e ≠ g → f ≠ g → False := by decide

end PEqualNP.Outside.L_lib_26331_aux

theorem PEqualNP.Outside.L_lib_26331 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 7), (1, 9), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 9), (4, 6), (4, 8), (4, 9), (5, 6)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26331_aux.key (col 0) (col 2) (h (0, 2) (by simp))
    (col 7) (h (0, 7) (by simp)) (h (2, 7) (by simp))
    (col 8) (h (0, 8) (by simp)) (h (2, 8) (by simp))
    (col 1) (h (1, 7) (by simp))
    (col 4) (h (1, 4) (by simp)) (h (2, 4) (by simp)) (h (4, 8) (by simp))
    (col 9) (h (1, 9) (by simp)) (h (4, 9) (by simp))
    (col 3) (h (1, 3) (by simp)) (h (3, 9) (by simp))
    (col 5) (h (1, 5) (by simp)) (h (3, 5) (by simp))
    (col 6) (h (2, 6) (by simp)) (h (4, 6) (by simp)) (h (5, 6) (by simp))
