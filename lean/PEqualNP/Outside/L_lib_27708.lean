import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27708_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem key : ∀ x0 x1 : Fin 3, x0 ≠ x1 → ∀ x3 : Fin 3, x1 ≠ x3 → ∀ x4 : Fin 3, x1 ≠ x4 →
    ∀ x9 : Fin 3, x0 ≠ x9 → x4 ≠ x9 → ∀ x10 : Fin 3, x0 ≠ x10 →
    ∀ x7 : Fin 3, x0 ≠ x7 → x7 ≠ x10 → ∀ x2 : Fin 3, x2 ≠ x3 → x2 ≠ x7 →
    ∀ x5 : Fin 3, x2 ≠ x5 → x3 ≠ x5 → x5 ≠ x9 →
    ∀ x6 : Fin 3, x3 ≠ x6 → x4 ≠ x6 → x6 ≠ x10 →
    ∀ x8 : Fin 3, x4 ≠ x8 → x5 ≠ x8 → x8 ≠ x10 → False := by
  decide

end PEqualNP.Outside.L_lib_27708_aux

theorem PEqualNP.Outside.L_lib_27708 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 7), (0, 9), (0, 10), (1, 3), (1, 4), (2, 3), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 8), (4, 9), (5, 8), (5, 9), (6, 10), (7, 10), (8, 10)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_27708_aux.key (col 0) (col 1) (h (0, 1) (by decide))
    (col 3) (h (1, 3) (by decide)) (col 4) (h (1, 4) (by decide))
    (col 9) (h (0, 9) (by decide)) (h (4, 9) (by decide))
    (col 10) (h (0, 10) (by decide))
    (col 7) (h (0, 7) (by decide)) (h (7, 10) (by decide))
    (col 2) (h (2, 3) (by decide)) (h (2, 7) (by decide))
    (col 5) (h (2, 5) (by decide)) (h (3, 5) (by decide)) (h (5, 9) (by decide))
    (col 6) (h (3, 6) (by decide)) (h (4, 6) (by decide)) (h (6, 10) (by decide))
    (col 8) (h (4, 8) (by decide)) (h (5, 8) (by decide)) (h (8, 10) (by decide))
