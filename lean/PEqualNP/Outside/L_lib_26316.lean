import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26316_aux

theorem key (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3)
    (h1 : a0 ≠ a1) (h2 : a0 ≠ a3) (h3 : a0 ≠ a5) (h4 : a1 ≠ a5) (h5 : a1 ≠ a8)
    (h6 : a2 ≠ a4) (h7 : a2 ≠ a5) (h8 : a2 ≠ a6) (h9 : a3 ≠ a5) (h10 : a3 ≠ a6)
    (h11 : a4 ≠ a5) (h12 : a4 ≠ a7) (h13 : a4 ≠ a8) (h14 : a5 ≠ a6) (h15 : a5 ≠ a7)
    (h16 : a6 ≠ a9) (h17 : a7 ≠ a9) (h18 : a8 ≠ a9) : False := by
  fin_cases a5 <;> fin_cases a0 <;> simp_all <;> fin_cases a1 <;> simp_all <;>
  fin_cases a3 <;> simp_all <;> fin_cases a6 <;> simp_all <;>
  fin_cases a2 <;> simp_all <;> fin_cases a4 <;> simp_all <;>
  fin_cases a7 <;> simp_all <;> fin_cases a8 <;> simp_all <;>
  fin_cases a9 <;> simp_all

end PEqualNP.Outside.L_lib_26316_aux

theorem PEqualNP.Outside.L_lib_26316 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 3), (0, 5), (1, 5), (1, 8), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6), (5, 7), (6, 9), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_26316_aux.key (col 0) (col 1) (col 2) (col 3) (col 4)
    (col 5) (col 6) (col 7) (col 8) (col 9)
    (h (0, 1) (by simp)) (h (0, 3) (by simp)) (h (0, 5) (by simp)) (h (1, 5) (by simp))
    (h (1, 8) (by simp)) (h (2, 4) (by simp)) (h (2, 5) (by simp)) (h (2, 6) (by simp))
    (h (3, 5) (by simp)) (h (3, 6) (by simp)) (h (4, 5) (by simp)) (h (4, 7) (by simp))
    (h (4, 8) (by simp)) (h (5, 6) (by simp)) (h (5, 7) (by simp)) (h (6, 9) (by simp))
    (h (7, 9) (by simp)) (h (8, 9) (by simp))
