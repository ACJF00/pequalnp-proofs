import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26343_aux

theorem key : ∀ c0 c1 : Fin 3, c0 ≠ c1 → ∀ c4 : Fin 3, c0 ≠ c4 → c1 ≠ c4 →
    ∀ c5 : Fin 3, c0 ≠ c5 → c1 ≠ c5 → ∀ c6 : Fin 3, c0 ≠ c6 → c1 ≠ c6 →
    ∀ c7 : Fin 3, c0 ≠ c7 → c4 ≠ c7 → ∀ c8 : Fin 3, c1 ≠ c8 → c4 ≠ c8 →
    ∀ c9 : Fin 3, c4 ≠ c9 → ∀ c2 : Fin 3, c2 ≠ c5 → c2 ≠ c7 → c2 ≠ c9 →
    ∀ c3 : Fin 3, c3 ≠ c6 → c3 ≠ c8 → c3 ≠ c9 → False := by
  decide

end PEqualNP.Outside.L_lib_26343_aux

theorem PEqualNP.Outside.L_lib_26343 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp] at h
  obtain ⟨h01, h04, h05, h06, h07, h14, h15, h16, h18, h25, h27, h29, h36, h38, h39,
    h47, h48, h49, -⟩ := h
  exact PEqualNP.Outside.L_lib_26343_aux.key _ _ h01 _ h04 h14 _ h05 h15 _ h06 h16
    _ h07 h47 _ h18 h48 _ h49 _ h25 h27 h29 _ h36 h38 h39
