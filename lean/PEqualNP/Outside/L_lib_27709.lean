import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27709_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem key : ∀ a0 a1 : Fin 3, a0 ≠ a1 → ∀ a2 : Fin 3, a1 ≠ a2 → ∀ a3 : Fin 3, a2 ≠ a3 →
    ∀ a4 : Fin 3, a3 ≠ a4 → ∀ a5 : Fin 3, a0 ≠ a5 → a4 ≠ a5 →
    ∀ a6 : Fin 3, a1 ≠ a6 → a5 ≠ a6 → ∀ a7 : Fin 3, a2 ≠ a7 → a6 ≠ a7 →
    ∀ a8 : Fin 3, a0 ≠ a8 → a3 ≠ a8 → a7 ≠ a8 →
    ∀ a9 : Fin 3, a1 ≠ a9 → a4 ≠ a9 → a8 ≠ a9 →
    ∀ a10 : Fin 3, a2 ≠ a10 → a5 ≠ a10 → a9 ≠ a10 →
    ∀ a11 : Fin 3, a3 ≠ a11 → a6 ≠ a11 → a10 ≠ a11 →
    ∀ a12 : Fin 3, a0 ≠ a12 → a4 ≠ a12 → a7 ≠ a12 → a11 ≠ a12 → False := by
  decide

end PEqualNP.Outside.L_lib_27709_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27709 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 5), (0, 8), (0, 12), (1, 2), (1, 6), (1, 9), (2, 3), (2, 7), (2, 10), (3, 4), (3, 8), (3, 11), (4, 5), (4, 9), (4, 12), (5, 6), (5, 10), (6, 7), (6, 11), (7, 8), (7, 12), (8, 9), (9, 10), (10, 11), (11, 12)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_27709_aux.key (col 0) (col 1) (h (0, 1) (by decide))
    (col 2) (h (1, 2) (by decide)) (col 3) (h (2, 3) (by decide))
    (col 4) (h (3, 4) (by decide)) (col 5) (h (0, 5) (by decide)) (h (4, 5) (by decide))
    (col 6) (h (1, 6) (by decide)) (h (5, 6) (by decide))
    (col 7) (h (2, 7) (by decide)) (h (6, 7) (by decide))
    (col 8) (h (0, 8) (by decide)) (h (3, 8) (by decide)) (h (7, 8) (by decide))
    (col 9) (h (1, 9) (by decide)) (h (4, 9) (by decide)) (h (8, 9) (by decide))
    (col 10) (h (2, 10) (by decide)) (h (5, 10) (by decide)) (h (9, 10) (by decide))
    (col 11) (h (3, 11) (by decide)) (h (6, 11) (by decide)) (h (10, 11) (by decide))
    (col 12) (h (0, 12) (by decide)) (h (4, 12) (by decide)) (h (7, 12) (by decide))
    (h (11, 12) (by decide))
