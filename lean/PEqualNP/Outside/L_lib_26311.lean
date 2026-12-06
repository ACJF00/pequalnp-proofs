import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26311_aux

theorem core : ∀ c5 c6 : Fin 3, c5 ≠ c6 → ∀ c7 : Fin 3, c5 ≠ c7 → c6 ≠ c7 →
    ∀ c1 : Fin 3, c1 ≠ c5 → c1 ≠ c6 → ∀ c2 : Fin 3, c2 ≠ c5 → c2 ≠ c7 →
    ∀ c0 : Fin 3, c0 ≠ c1 → c0 ≠ c2 → ∀ c3 : Fin 3, c3 ≠ c6 → c3 ≠ c7 →
    ∀ c9 : Fin 3, c5 ≠ c9 → ∀ c4 : Fin 3, c3 ≠ c4 → c4 ≠ c9 →
    ∀ c8 : Fin 3, c0 ≠ c8 → c4 ≠ c8 → c8 ≠ c9 → False := by
  decide

end PEqualNP.Outside.L_lib_26311_aux

theorem PEqualNP.Outside.L_lib_26311 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 8), (1, 5), (1, 6), (2, 5), (2, 7), (3, 4), (3, 6), (3, 7), (4, 8), (4, 9), (5, 6), (5, 7), (5, 9), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26311_aux.core (col 5) (col 6) (h (5, 6) (by simp))
    (col 7) (h (5, 7) (by simp)) (h (6, 7) (by simp))
    (col 1) (fun e => h (1, 5) (by simp) e) (fun e => h (1, 6) (by simp) e)
    (col 2) (fun e => h (2, 5) (by simp) e) (fun e => h (2, 7) (by simp) e)
    (col 0) (fun e => h (0, 1) (by simp) e) (fun e => h (0, 2) (by simp) e)
    (col 3) (fun e => h (3, 6) (by simp) e) (fun e => h (3, 7) (by simp) e)
    (col 9) (h (5, 9) (by simp))
    (col 4) (h (3, 4) (by simp)) (h (4, 9) (by simp))
    (col 8) (h (0, 8) (by simp)) (h (4, 8) (by simp)) (h (8, 9) (by simp))
