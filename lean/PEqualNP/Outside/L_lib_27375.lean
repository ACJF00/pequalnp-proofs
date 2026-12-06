import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27375_aux
theorem f3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
end PEqualNP.Outside.L_lib_27375_aux

open PEqualNP.Outside.L_lib_27375_aux in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27375 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 24), (0, 28), (0, 29), (1, 13), (1, 17), (1, 25), (2, 19), (2, 20), (2, 24), (2, 27), (3, 10), (3, 19), (3, 20), (4, 5), (4, 30), (5, 7), (5, 10), (5, 14), (5, 15), (5, 17), (5, 25), (6, 10), (6, 20), (6, 29), (7, 13), (7, 23), (8, 9), (8, 16), (8, 26), (8, 30), (9, 13), (9, 17), (9, 23), (10, 13), (10, 15), (10, 28), (11, 13), (11, 17), (11, 25), (11, 26), (11, 30), (12, 13), (12, 22), (12, 25), (12, 26), (13, 16), (13, 18), (14, 15), (14, 17), (14, 24), (14, 27), (14, 28), (15, 19), (15, 22), (16, 17), (17, 21), (17, 24), (17, 26), (18, 25), (18, 28), (18, 30), (19, 21), (19, 22), (20, 29), (21, 22), (21, 24), (21, 29), (22, 27), (23, 25), (23, 30), (27, 29), (28, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, e62, e63, e64, e65, e66, e67, e68, e69, e70, e71, e72⟩ := h
  rcases f3 (col 17) with c17 | c17 | c17
  · rcases f3 (col 5) with c5 | c5 | c5
    · exact e20 (c5.trans c17.symm)
    · rcases f3 (col 14) with c14 | c14 | c14
      · exact e49 (c14.trans c17.symm)
      · exact e18 (c5.trans c14.symm)
      · rcases f3 (col 15) with c15 | c15 | c15
        · rcases f3 (col 10) with c10 | c10 | c10
          · exact e35 (c10.trans c15.symm)
          · exact e17 (c5.trans c10.symm)
          · rcases f3 (col 24) with c24 | c24 | c24
            · exact e57 (c17.trans c24.symm)
            · rcases f3 (col 21) with c21 | c21 | c21
              · exact e56 (c17.trans c21.symm)
              · exact e66 (c21.trans c24.symm)
              · rcases f3 (col 19) with c19 | c19 | c19
                · exact e53 (c15.trans c19.symm)
                · rcases f3 (col 22) with c22 | c22 | c22
                  · exact e54 (c15.trans c22.symm)
                  · exact e63 (c19.trans c22.symm)
                  · exact e65 (c21.trans c22.symm)
                · exact e62 (c19.trans c21.symm)
            · exact e50 (c14.trans c24.symm)
        · exact e19 (c5.trans c15.symm)
        · exact e48 (c14.trans c15.symm)
    · rcases f3 (col 14) with c14 | c14 | c14
      · exact e49 (c14.trans c17.symm)
      · rcases f3 (col 15) with c15 | c15 | c15
        · rcases f3 (col 10) with c10 | c10 | c10
          · exact e35 (c10.trans c15.symm)
          · rcases f3 (col 24) with c24 | c24 | c24
            · exact e57 (c17.trans c24.symm)
            · exact e50 (c14.trans c24.symm)
            · rcases f3 (col 21) with c21 | c21 | c21
              · exact e56 (c17.trans c21.symm)
              · rcases f3 (col 19) with c19 | c19 | c19
                · exact e53 (c15.trans c19.symm)
                · exact e62 (c19.trans c21.symm)
                · rcases f3 (col 22) with c22 | c22 | c22
                  · exact e54 (c15.trans c22.symm)
                  · exact e65 (c21.trans c22.symm)
                  · exact e63 (c19.trans c22.symm)
              · exact e66 (c21.trans c24.symm)
          · exact e17 (c5.trans c10.symm)
        · exact e48 (c14.trans c15.symm)
        · exact e19 (c5.trans c15.symm)
      · exact e18 (c5.trans c14.symm)
  · rcases f3 (col 5) with c5 | c5 | c5
    · rcases f3 (col 14) with c14 | c14 | c14
      · exact e18 (c5.trans c14.symm)
      · exact e49 (c14.trans c17.symm)
      · rcases f3 (col 15) with c15 | c15 | c15
        · exact e19 (c5.trans c15.symm)
        · rcases f3 (col 10) with c10 | c10 | c10
          · exact e17 (c5.trans c10.symm)
          · exact e35 (c10.trans c15.symm)
          · rcases f3 (col 24) with c24 | c24 | c24
            · rcases f3 (col 21) with c21 | c21 | c21
              · exact e66 (c21.trans c24.symm)
              · exact e56 (c17.trans c21.symm)
              · rcases f3 (col 19) with c19 | c19 | c19
                · rcases f3 (col 22) with c22 | c22 | c22
                  · exact e63 (c19.trans c22.symm)
                  · exact e54 (c15.trans c22.symm)
                  · exact e65 (c21.trans c22.symm)
                · exact e53 (c15.trans c19.symm)
                · exact e62 (c19.trans c21.symm)
            · exact e57 (c17.trans c24.symm)
            · exact e50 (c14.trans c24.symm)
        · exact e48 (c14.trans c15.symm)
    · exact e20 (c5.trans c17.symm)
    · rcases f3 (col 14) with c14 | c14 | c14
      · rcases f3 (col 15) with c15 | c15 | c15
        · exact e48 (c14.trans c15.symm)
        · rcases f3 (col 10) with c10 | c10 | c10
          · rcases f3 (col 24) with c24 | c24 | c24
            · exact e50 (c14.trans c24.symm)
            · exact e57 (c17.trans c24.symm)
            · rcases f3 (col 21) with c21 | c21 | c21
              · rcases f3 (col 19) with c19 | c19 | c19
                · exact e62 (c19.trans c21.symm)
                · exact e53 (c15.trans c19.symm)
                · rcases f3 (col 22) with c22 | c22 | c22
                  · exact e65 (c21.trans c22.symm)
                  · exact e54 (c15.trans c22.symm)
                  · exact e63 (c19.trans c22.symm)
              · exact e56 (c17.trans c21.symm)
              · exact e66 (c21.trans c24.symm)
          · exact e35 (c10.trans c15.symm)
          · exact e17 (c5.trans c10.symm)
        · exact e19 (c5.trans c15.symm)
      · exact e49 (c14.trans c17.symm)
      · exact e18 (c5.trans c14.symm)
  · rcases f3 (col 5) with c5 | c5 | c5
    · rcases f3 (col 14) with c14 | c14 | c14
      · exact e18 (c5.trans c14.symm)
      · rcases f3 (col 15) with c15 | c15 | c15
        · exact e19 (c5.trans c15.symm)
        · exact e48 (c14.trans c15.symm)
        · rcases f3 (col 10) with c10 | c10 | c10
          · exact e17 (c5.trans c10.symm)
          · rcases f3 (col 24) with c24 | c24 | c24
            · rcases f3 (col 21) with c21 | c21 | c21
              · exact e66 (c21.trans c24.symm)
              · rcases f3 (col 19) with c19 | c19 | c19
                · rcases f3 (col 22) with c22 | c22 | c22
                  · exact e63 (c19.trans c22.symm)
                  · exact e65 (c21.trans c22.symm)
                  · exact e54 (c15.trans c22.symm)
                · exact e62 (c19.trans c21.symm)
                · exact e53 (c15.trans c19.symm)
              · exact e56 (c17.trans c21.symm)
            · exact e50 (c14.trans c24.symm)
            · exact e57 (c17.trans c24.symm)
          · exact e35 (c10.trans c15.symm)
      · exact e49 (c14.trans c17.symm)
    · rcases f3 (col 14) with c14 | c14 | c14
      · rcases f3 (col 15) with c15 | c15 | c15
        · exact e48 (c14.trans c15.symm)
        · exact e19 (c5.trans c15.symm)
        · rcases f3 (col 10) with c10 | c10 | c10
          · rcases f3 (col 24) with c24 | c24 | c24
            · exact e50 (c14.trans c24.symm)
            · rcases f3 (col 21) with c21 | c21 | c21
              · rcases f3 (col 19) with c19 | c19 | c19
                · exact e62 (c19.trans c21.symm)
                · rcases f3 (col 22) with c22 | c22 | c22
                  · exact e65 (c21.trans c22.symm)
                  · exact e63 (c19.trans c22.symm)
                  · exact e54 (c15.trans c22.symm)
                · exact e53 (c15.trans c19.symm)
              · exact e66 (c21.trans c24.symm)
              · exact e56 (c17.trans c21.symm)
            · exact e57 (c17.trans c24.symm)
          · exact e17 (c5.trans c10.symm)
          · exact e35 (c10.trans c15.symm)
      · exact e18 (c5.trans c14.symm)
      · exact e49 (c14.trans c17.symm)
    · exact e20 (c5.trans c17.symm)
