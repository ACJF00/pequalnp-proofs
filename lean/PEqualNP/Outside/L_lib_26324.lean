import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26324_aux

theorem key : ∀ c2 c3 c4 : Fin 3, c2 ≠ c3 → c2 ≠ c4 → c3 ≠ c4 →
    ∀ c9 : Fin 3, c2 ≠ c9 → c3 ≠ c9 →
    ∀ c5 : Fin 3, c3 ≠ c5 → c4 ≠ c5 →
    ∀ c0 : Fin 3, c0 ≠ c5 → c0 ≠ c9 →
    ∀ c6 : Fin 3, c0 ≠ c6 → c2 ≠ c6 →
    ∀ c7 : Fin 3, c2 ≠ c7 → c6 ≠ c7 →
    ∀ c8 : Fin 3, c0 ≠ c8 → c4 ≠ c8 →
    ∀ c1 : Fin 3, c1 ≠ c7 → c1 ≠ c8 → c1 ≠ c9 → False := by
  decide

end PEqualNP.Outside.L_lib_26324_aux

theorem PEqualNP.Outside.L_lib_26324 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 9), (4, 5), (4, 8), (6, 7)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have e : ∀ a b : ℕ, (a, b) ∈ [(0, 5), (0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 9), (4, 5), (4, 8), (6, 7)] → col a ≠ col b :=
    fun a b hab => h (a, b) hab
  exact PEqualNP.Outside.L_lib_26324_aux.key (col 2) (col 3) (col 4)
    (e 2 3 (by simp)) (e 2 4 (by simp)) (e 3 4 (by simp))
    (col 9) (e 2 9 (by simp)) (e 3 9 (by simp))
    (col 5) (e 3 5 (by simp)) (e 4 5 (by simp))
    (col 0) (e 0 5 (by simp)) (e 0 9 (by simp))
    (col 6) (e 0 6 (by simp)) (e 2 6 (by simp))
    (col 7) (e 2 7 (by simp)) (e 6 7 (by simp))
    (col 8) (e 0 8 (by simp)) (e 4 8 (by simp))
    (col 1) (e 1 7 (by simp)) (e 1 8 (by simp)) (e 1 9 (by simp))
