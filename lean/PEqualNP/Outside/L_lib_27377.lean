import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27377_aux

theorem f3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

end PEqualNP.Outside.L_lib_27377_aux

open PEqualNP.Outside.L_lib_27377_aux in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27377 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 10), (0, 17), (1, 2), (1, 3), (1, 13), (2, 21), (2, 29), (3, 12), (3, 13), (4, 9), (4, 11), (4, 13), (4, 19), (4, 30), (5, 17), (5, 18), (5, 26), (5, 28), (6, 7), (6, 10), (6, 17), (6, 18), (6, 22), (6, 24), (7, 15), (7, 22), (7, 29), (8, 16), (8, 18), (8, 28), (8, 31), (9, 24), (9, 27), (10, 26), (10, 28), (11, 15), (11, 22), (11, 23), (12, 21), (12, 25), (13, 14), (13, 19), (13, 25), (14, 21), (14, 25), (15, 22), (15, 29), (16, 17), (16, 26), (19, 25), (20, 23), (20, 24), (20, 27), (21, 25), (23, 30), (23, 31), (24, 29), (26, 31), (27, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have e0 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have e1 : col 0 ≠ col 10 := h (0, 10) (by simp)
  have e2 : col 0 ≠ col 17 := h (0, 17) (by simp)
  have e3 : col 1 ≠ col 2 := h (1, 2) (by simp)
  have e4 : col 1 ≠ col 3 := h (1, 3) (by simp)
  have e5 : col 1 ≠ col 13 := h (1, 13) (by simp)
  have e6 : col 2 ≠ col 21 := h (2, 21) (by simp)
  have e7 : col 2 ≠ col 29 := h (2, 29) (by simp)
  have e8 : col 3 ≠ col 12 := h (3, 12) (by simp)
  have e9 : col 3 ≠ col 13 := h (3, 13) (by simp)
  have e10 : col 4 ≠ col 9 := h (4, 9) (by simp)
  have e11 : col 4 ≠ col 11 := h (4, 11) (by simp)
  have e12 : col 4 ≠ col 13 := h (4, 13) (by simp)
  have e13 : col 4 ≠ col 19 := h (4, 19) (by simp)
  have e14 : col 4 ≠ col 30 := h (4, 30) (by simp)
  have e15 : col 5 ≠ col 17 := h (5, 17) (by simp)
  have e16 : col 5 ≠ col 18 := h (5, 18) (by simp)
  have e17 : col 5 ≠ col 26 := h (5, 26) (by simp)
  have e18 : col 5 ≠ col 28 := h (5, 28) (by simp)
  have e19 : col 6 ≠ col 7 := h (6, 7) (by simp)
  have e20 : col 6 ≠ col 10 := h (6, 10) (by simp)
  have e21 : col 6 ≠ col 17 := h (6, 17) (by simp)
  have e22 : col 6 ≠ col 18 := h (6, 18) (by simp)
  have e23 : col 6 ≠ col 22 := h (6, 22) (by simp)
  have e24 : col 6 ≠ col 24 := h (6, 24) (by simp)
  have e25 : col 7 ≠ col 15 := h (7, 15) (by simp)
  have e26 : col 7 ≠ col 22 := h (7, 22) (by simp)
  have e27 : col 7 ≠ col 29 := h (7, 29) (by simp)
  have e28 : col 8 ≠ col 16 := h (8, 16) (by simp)
  have e29 : col 8 ≠ col 18 := h (8, 18) (by simp)
  have e30 : col 8 ≠ col 28 := h (8, 28) (by simp)
  have e31 : col 8 ≠ col 31 := h (8, 31) (by simp)
  have e32 : col 9 ≠ col 24 := h (9, 24) (by simp)
  have e33 : col 9 ≠ col 27 := h (9, 27) (by simp)
  have e34 : col 10 ≠ col 26 := h (10, 26) (by simp)
  have e35 : col 10 ≠ col 28 := h (10, 28) (by simp)
  have e36 : col 11 ≠ col 15 := h (11, 15) (by simp)
  have e37 : col 11 ≠ col 22 := h (11, 22) (by simp)
  have e38 : col 11 ≠ col 23 := h (11, 23) (by simp)
  have e39 : col 12 ≠ col 21 := h (12, 21) (by simp)
  have e40 : col 12 ≠ col 25 := h (12, 25) (by simp)
  have e41 : col 13 ≠ col 14 := h (13, 14) (by simp)
  have e42 : col 13 ≠ col 19 := h (13, 19) (by simp)
  have e43 : col 13 ≠ col 25 := h (13, 25) (by simp)
  have e44 : col 14 ≠ col 21 := h (14, 21) (by simp)
  have e45 : col 14 ≠ col 25 := h (14, 25) (by simp)
  have e46 : col 15 ≠ col 22 := h (15, 22) (by simp)
  have e47 : col 15 ≠ col 29 := h (15, 29) (by simp)
  have e48 : col 16 ≠ col 17 := h (16, 17) (by simp)
  have e49 : col 16 ≠ col 26 := h (16, 26) (by simp)
  have e50 : col 19 ≠ col 25 := h (19, 25) (by simp)
  have e51 : col 20 ≠ col 23 := h (20, 23) (by simp)
  have e52 : col 20 ≠ col 24 := h (20, 24) (by simp)
  have e53 : col 20 ≠ col 27 := h (20, 27) (by simp)
  have e54 : col 21 ≠ col 25 := h (21, 25) (by simp)
  have e55 : col 23 ≠ col 30 := h (23, 30) (by simp)
  have e56 : col 23 ≠ col 31 := h (23, 31) (by simp)
  have e57 : col 24 ≠ col 29 := h (24, 29) (by simp)
  have e58 : col 26 ≠ col 31 := h (26, 31) (by simp)
  have e59 : col 27 ≠ col 30 := h (27, 30) (by simp)
  rcases f3 (col 6) with c6 | c6 | c6
  · rcases f3 (col 7) with c7 | c7 | c7
    · exact e19 (c6.trans c7.symm)
    · rcases f3 (col 22) with c22 | c22 | c22
      · exact e23 (c6.trans c22.symm)
      · exact e26 (c7.trans c22.symm)
      · rcases f3 (col 15) with c15 | c15 | c15
        · rcases f3 (col 11) with c11 | c11 | c11
          · exact e36 (c11.trans c15.symm)
          · rcases f3 (col 29) with c29 | c29 | c29
            · exact e47 (c15.trans c29.symm)
            · exact e27 (c7.trans c29.symm)
            · rcases f3 (col 24) with c24 | c24 | c24
              · exact e24 (c6.trans c24.symm)
              · rcases f3 (col 4) with c4 | c4 | c4
                · rcases f3 (col 9) with c9 | c9 | c9
                  · exact e10 (c4.trans c9.symm)
                  · exact e32 (c9.trans c24.symm)
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · exact e12 (c4.trans c13.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e13 (c4.trans c19.symm)
                      · exact e42 (c13.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e45 (c14.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e54 (c21.trans c25.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e3 (c1.trans c2.symm)
                                · exact e5 (c1.trans c13.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e8 (c3.trans c12.symm)
                                    · exact e39 (c12.trans c21.symm)
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · exact e20 (c6.trans c10.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e22 (c6.trans c18.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e56 (c23.trans c31.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e53 (c20.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · exact e2 (c0.trans c17.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e22 (c6.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e56 (c23.trans c31.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e53 (c20.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e2 (c0.trans c17.symm)
                                          · exact e1 (c0.trans c10.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                  · exact e9 (c3.trans c13.symm)
                                  · exact e4 (c1.trans c3.symm)
                              · exact e6 (c2.trans c21.symm)
                              · exact e7 (c2.trans c29.symm)
                            · exact e44 (c14.trans c21.symm)
                        · exact e43 (c13.trans c25.symm)
                        · exact e50 (c19.trans c25.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e13 (c4.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e45 (c14.trans c25.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e54 (c21.trans c25.symm)
                            · exact e44 (c14.trans c21.symm)
                            · rcases f3 (col 12) with c12 | c12 | c12
                              · exact e40 (c12.trans c25.symm)
                              · rcases f3 (col 3) with c3 | c3 | c3
                                · rcases f3 (col 1) with c1 | c1 | c1
                                  · exact e4 (c1.trans c3.symm)
                                  · rcases f3 (col 2) with c2 | c2 | c2
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · exact e20 (c6.trans c10.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e22 (c6.trans c18.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e56 (c23.trans c31.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e53 (c20.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · exact e2 (c0.trans c17.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e22 (c6.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e56 (c23.trans c31.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e53 (c20.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e2 (c0.trans c17.symm)
                                          · exact e1 (c0.trans c10.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                    · exact e3 (c1.trans c2.symm)
                                    · exact e6 (c2.trans c21.symm)
                                  · exact e5 (c1.trans c13.symm)
                                · exact e8 (c3.trans c12.symm)
                                · exact e9 (c3.trans c13.symm)
                              · exact e39 (c12.trans c21.symm)
                          · exact e41 (c13.trans c14.symm)
                        · exact e50 (c19.trans c25.symm)
                        · exact e43 (c13.trans c25.symm)
                      · exact e42 (c13.trans c19.symm)
                · exact e11 (c4.trans c11.symm)
                · rcases f3 (col 9) with c9 | c9 | c9
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e42 (c13.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e43 (c13.trans c25.symm)
                        · exact e50 (c19.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e41 (c13.trans c14.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e6 (c2.trans c21.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e5 (c1.trans c13.symm)
                                · exact e3 (c1.trans c2.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e9 (c3.trans c13.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e39 (c12.trans c21.symm)
                                    · exact e8 (c3.trans c12.symm)
                                    · exact e40 (c12.trans c25.symm)
                                  · exact e4 (c1.trans c3.symm)
                              · exact e7 (c2.trans c29.symm)
                            · exact e44 (c14.trans c21.symm)
                            · exact e54 (c21.trans c25.symm)
                          · exact e45 (c14.trans c25.symm)
                      · exact e13 (c4.trans c19.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e50 (c19.trans c25.symm)
                        · exact e43 (c13.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e44 (c14.trans c21.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e3 (c1.trans c2.symm)
                                · exact e5 (c1.trans c13.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e8 (c3.trans c12.symm)
                                    · exact e39 (c12.trans c21.symm)
                                    · exact e40 (c12.trans c25.symm)
                                  · exact e9 (c3.trans c13.symm)
                                  · exact e4 (c1.trans c3.symm)
                              · exact e6 (c2.trans c21.symm)
                              · exact e7 (c2.trans c29.symm)
                            · exact e54 (c21.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                          · exact e45 (c14.trans c25.symm)
                      · exact e42 (c13.trans c19.symm)
                      · exact e13 (c4.trans c19.symm)
                    · exact e12 (c4.trans c13.symm)
                  · exact e32 (c9.trans c24.symm)
                  · exact e10 (c4.trans c9.symm)
              · exact e57 (c24.trans c29.symm)
          · exact e37 (c11.trans c22.symm)
        · exact e25 (c7.trans c15.symm)
        · exact e46 (c15.trans c22.symm)
    · rcases f3 (col 22) with c22 | c22 | c22
      · exact e23 (c6.trans c22.symm)
      · rcases f3 (col 15) with c15 | c15 | c15
        · rcases f3 (col 11) with c11 | c11 | c11
          · exact e36 (c11.trans c15.symm)
          · exact e37 (c11.trans c22.symm)
          · rcases f3 (col 29) with c29 | c29 | c29
            · exact e47 (c15.trans c29.symm)
            · rcases f3 (col 24) with c24 | c24 | c24
              · exact e24 (c6.trans c24.symm)
              · exact e57 (c24.trans c29.symm)
              · rcases f3 (col 4) with c4 | c4 | c4
                · rcases f3 (col 9) with c9 | c9 | c9
                  · exact e10 (c4.trans c9.symm)
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · exact e12 (c4.trans c13.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e13 (c4.trans c19.symm)
                      · exact e42 (c13.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e45 (c14.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e54 (c21.trans c25.symm)
                            · rcases f3 (col 12) with c12 | c12 | c12
                              · exact e40 (c12.trans c25.symm)
                              · exact e39 (c12.trans c21.symm)
                              · rcases f3 (col 3) with c3 | c3 | c3
                                · rcases f3 (col 1) with c1 | c1 | c1
                                  · exact e4 (c1.trans c3.symm)
                                  · exact e5 (c1.trans c13.symm)
                                  · rcases f3 (col 2) with c2 | c2 | c2
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · exact e20 (c6.trans c10.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e22 (c6.trans c18.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e56 (c23.trans c31.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e53 (c20.trans c27.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · exact e2 (c0.trans c17.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e22 (c6.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e56 (c23.trans c31.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e53 (c20.trans c27.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e2 (c0.trans c17.symm)
                                          · exact e1 (c0.trans c10.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                    · exact e6 (c2.trans c21.symm)
                                    · exact e3 (c1.trans c2.symm)
                                · exact e9 (c3.trans c13.symm)
                                · exact e8 (c3.trans c12.symm)
                            · exact e44 (c14.trans c21.symm)
                        · exact e43 (c13.trans c25.symm)
                        · exact e50 (c19.trans c25.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e13 (c4.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e45 (c14.trans c25.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e54 (c21.trans c25.symm)
                            · exact e44 (c14.trans c21.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e3 (c1.trans c2.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e8 (c3.trans c12.symm)
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · exact e20 (c6.trans c10.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e22 (c6.trans c18.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e56 (c23.trans c31.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e53 (c20.trans c27.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · exact e2 (c0.trans c17.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e22 (c6.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e56 (c23.trans c31.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e53 (c20.trans c27.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e2 (c0.trans c17.symm)
                                          · exact e1 (c0.trans c10.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                    · exact e39 (c12.trans c21.symm)
                                  · exact e4 (c1.trans c3.symm)
                                  · exact e9 (c3.trans c13.symm)
                                · exact e5 (c1.trans c13.symm)
                              · exact e7 (c2.trans c29.symm)
                              · exact e6 (c2.trans c21.symm)
                          · exact e41 (c13.trans c14.symm)
                        · exact e50 (c19.trans c25.symm)
                        · exact e43 (c13.trans c25.symm)
                      · exact e42 (c13.trans c19.symm)
                  · exact e32 (c9.trans c24.symm)
                · rcases f3 (col 9) with c9 | c9 | c9
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e42 (c13.trans c19.symm)
                      · exact e13 (c4.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e43 (c13.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e41 (c13.trans c14.symm)
                          · exact e45 (c14.trans c25.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e6 (c2.trans c21.symm)
                              · exact e7 (c2.trans c29.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e5 (c1.trans c13.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e9 (c3.trans c13.symm)
                                  · exact e4 (c1.trans c3.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e39 (c12.trans c21.symm)
                                    · exact e40 (c12.trans c25.symm)
                                    · exact e8 (c3.trans c12.symm)
                                · exact e3 (c1.trans c2.symm)
                            · exact e54 (c21.trans c25.symm)
                            · exact e44 (c14.trans c21.symm)
                        · exact e50 (c19.trans c25.symm)
                    · exact e12 (c4.trans c13.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e50 (c19.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e44 (c14.trans c21.symm)
                            · exact e54 (c21.trans c25.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e3 (c1.trans c2.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e8 (c3.trans c12.symm)
                                    · exact e40 (c12.trans c25.symm)
                                    · exact e39 (c12.trans c21.symm)
                                  · exact e4 (c1.trans c3.symm)
                                  · exact e9 (c3.trans c13.symm)
                                · exact e5 (c1.trans c13.symm)
                              · exact e7 (c2.trans c29.symm)
                              · exact e6 (c2.trans c21.symm)
                          · exact e45 (c14.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                        · exact e43 (c13.trans c25.symm)
                      · exact e13 (c4.trans c19.symm)
                      · exact e42 (c13.trans c19.symm)
                  · exact e10 (c4.trans c9.symm)
                  · exact e32 (c9.trans c24.symm)
                · exact e11 (c4.trans c11.symm)
            · exact e27 (c7.trans c29.symm)
        · exact e46 (c15.trans c22.symm)
        · exact e25 (c7.trans c15.symm)
      · exact e26 (c7.trans c22.symm)
  · rcases f3 (col 7) with c7 | c7 | c7
    · rcases f3 (col 22) with c22 | c22 | c22
      · exact e26 (c7.trans c22.symm)
      · exact e23 (c6.trans c22.symm)
      · rcases f3 (col 15) with c15 | c15 | c15
        · exact e25 (c7.trans c15.symm)
        · rcases f3 (col 11) with c11 | c11 | c11
          · rcases f3 (col 29) with c29 | c29 | c29
            · exact e27 (c7.trans c29.symm)
            · exact e47 (c15.trans c29.symm)
            · rcases f3 (col 24) with c24 | c24 | c24
              · rcases f3 (col 4) with c4 | c4 | c4
                · exact e11 (c4.trans c11.symm)
                · rcases f3 (col 9) with c9 | c9 | c9
                  · exact e32 (c9.trans c24.symm)
                  · exact e10 (c4.trans c9.symm)
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e42 (c13.trans c19.symm)
                      · exact e13 (c4.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e43 (c13.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e41 (c13.trans c14.symm)
                          · exact e45 (c14.trans c25.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e6 (c2.trans c21.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e5 (c1.trans c13.symm)
                                · exact e3 (c1.trans c2.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e9 (c3.trans c13.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e39 (c12.trans c21.symm)
                                    · exact e8 (c3.trans c12.symm)
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e29 (c8.trans c18.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e31 (c8.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e38 (c11.trans c23.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e52 (c20.trans c24.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e2 (c0.trans c17.symm)
                                      · exact e20 (c6.trans c10.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e2 (c0.trans c17.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e58 (c26.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e38 (c11.trans c23.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e52 (c20.trans c24.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                  · exact e4 (c1.trans c3.symm)
                              · exact e7 (c2.trans c29.symm)
                            · exact e54 (c21.trans c25.symm)
                            · exact e44 (c14.trans c21.symm)
                        · exact e50 (c19.trans c25.symm)
                    · exact e12 (c4.trans c13.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e50 (c19.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e44 (c14.trans c21.symm)
                            · exact e54 (c21.trans c25.symm)
                            · rcases f3 (col 12) with c12 | c12 | c12
                              · rcases f3 (col 3) with c3 | c3 | c3
                                · exact e8 (c3.trans c12.symm)
                                · rcases f3 (col 1) with c1 | c1 | c1
                                  · rcases f3 (col 2) with c2 | c2 | c2
                                    · exact e3 (c1.trans c2.symm)
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e29 (c8.trans c18.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e31 (c8.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e38 (c11.trans c23.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e52 (c20.trans c24.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e2 (c0.trans c17.symm)
                                      · exact e20 (c6.trans c10.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e2 (c0.trans c17.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e58 (c26.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e38 (c11.trans c23.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e52 (c20.trans c24.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                    · exact e6 (c2.trans c21.symm)
                                  · exact e4 (c1.trans c3.symm)
                                  · exact e5 (c1.trans c13.symm)
                                · exact e9 (c3.trans c13.symm)
                              · exact e40 (c12.trans c25.symm)
                              · exact e39 (c12.trans c21.symm)
                          · exact e45 (c14.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                        · exact e43 (c13.trans c25.symm)
                      · exact e13 (c4.trans c19.symm)
                      · exact e42 (c13.trans c19.symm)
                · rcases f3 (col 9) with c9 | c9 | c9
                  · exact e32 (c9.trans c24.symm)
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e42 (c13.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e43 (c13.trans c25.symm)
                        · exact e50 (c19.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e41 (c13.trans c14.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e6 (c2.trans c21.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e5 (c1.trans c13.symm)
                                · exact e3 (c1.trans c2.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e9 (c3.trans c13.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e39 (c12.trans c21.symm)
                                    · exact e8 (c3.trans c12.symm)
                                    · exact e40 (c12.trans c25.symm)
                                  · exact e4 (c1.trans c3.symm)
                              · exact e7 (c2.trans c29.symm)
                            · exact e44 (c14.trans c21.symm)
                            · exact e54 (c21.trans c25.symm)
                          · exact e45 (c14.trans c25.symm)
                      · exact e13 (c4.trans c19.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e50 (c19.trans c25.symm)
                        · exact e43 (c13.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e44 (c14.trans c21.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e3 (c1.trans c2.symm)
                                · exact e5 (c1.trans c13.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e8 (c3.trans c12.symm)
                                    · exact e39 (c12.trans c21.symm)
                                    · exact e40 (c12.trans c25.symm)
                                  · exact e9 (c3.trans c13.symm)
                                  · exact e4 (c1.trans c3.symm)
                              · exact e6 (c2.trans c21.symm)
                              · exact e7 (c2.trans c29.symm)
                            · exact e54 (c21.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                          · exact e45 (c14.trans c25.symm)
                      · exact e42 (c13.trans c19.symm)
                      · exact e13 (c4.trans c19.symm)
                    · exact e12 (c4.trans c13.symm)
                  · exact e10 (c4.trans c9.symm)
              · exact e24 (c6.trans c24.symm)
              · exact e57 (c24.trans c29.symm)
          · exact e36 (c11.trans c15.symm)
          · exact e37 (c11.trans c22.symm)
        · exact e46 (c15.trans c22.symm)
    · exact e19 (c6.trans c7.symm)
    · rcases f3 (col 22) with c22 | c22 | c22
      · rcases f3 (col 15) with c15 | c15 | c15
        · exact e46 (c15.trans c22.symm)
        · rcases f3 (col 11) with c11 | c11 | c11
          · exact e37 (c11.trans c22.symm)
          · exact e36 (c11.trans c15.symm)
          · rcases f3 (col 29) with c29 | c29 | c29
            · rcases f3 (col 24) with c24 | c24 | c24
              · exact e57 (c24.trans c29.symm)
              · exact e24 (c6.trans c24.symm)
              · rcases f3 (col 4) with c4 | c4 | c4
                · rcases f3 (col 9) with c9 | c9 | c9
                  · exact e10 (c4.trans c9.symm)
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · exact e12 (c4.trans c13.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e13 (c4.trans c19.symm)
                      · exact e42 (c13.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e45 (c14.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e54 (c21.trans c25.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e7 (c2.trans c29.symm)
                              · exact e6 (c2.trans c21.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e4 (c1.trans c3.symm)
                                  · exact e9 (c3.trans c13.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e40 (c12.trans c25.symm)
                                    · exact e39 (c12.trans c21.symm)
                                    · exact e8 (c3.trans c12.symm)
                                · exact e5 (c1.trans c13.symm)
                                · exact e3 (c1.trans c2.symm)
                            · exact e44 (c14.trans c21.symm)
                        · exact e43 (c13.trans c25.symm)
                        · exact e50 (c19.trans c25.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e13 (c4.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e45 (c14.trans c25.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e54 (c21.trans c25.symm)
                            · exact e44 (c14.trans c21.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e7 (c2.trans c29.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e4 (c1.trans c3.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e40 (c12.trans c25.symm)
                                    · exact e8 (c3.trans c12.symm)
                                    · exact e39 (c12.trans c21.symm)
                                  · exact e9 (c3.trans c13.symm)
                                · exact e3 (c1.trans c2.symm)
                                · exact e5 (c1.trans c13.symm)
                              · exact e6 (c2.trans c21.symm)
                          · exact e41 (c13.trans c14.symm)
                        · exact e50 (c19.trans c25.symm)
                        · exact e43 (c13.trans c25.symm)
                      · exact e42 (c13.trans c19.symm)
                  · exact e32 (c9.trans c24.symm)
                · rcases f3 (col 9) with c9 | c9 | c9
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e42 (c13.trans c19.symm)
                      · exact e13 (c4.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e43 (c13.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e41 (c13.trans c14.symm)
                          · exact e45 (c14.trans c25.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · rcases f3 (col 12) with c12 | c12 | c12
                              · exact e39 (c12.trans c21.symm)
                              · exact e40 (c12.trans c25.symm)
                              · rcases f3 (col 3) with c3 | c3 | c3
                                · exact e9 (c3.trans c13.symm)
                                · rcases f3 (col 1) with c1 | c1 | c1
                                  · exact e5 (c1.trans c13.symm)
                                  · exact e4 (c1.trans c3.symm)
                                  · rcases f3 (col 2) with c2 | c2 | c2
                                    · exact e6 (c2.trans c21.symm)
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e29 (c8.trans c18.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e31 (c8.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e51 (c20.trans c23.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e33 (c9.trans c27.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e2 (c0.trans c17.symm)
                                      · exact e20 (c6.trans c10.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e2 (c0.trans c17.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e58 (c26.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e51 (c20.trans c23.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e33 (c9.trans c27.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                    · exact e3 (c1.trans c2.symm)
                                · exact e8 (c3.trans c12.symm)
                            · exact e54 (c21.trans c25.symm)
                            · exact e44 (c14.trans c21.symm)
                        · exact e50 (c19.trans c25.symm)
                    · exact e12 (c4.trans c13.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e50 (c19.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e44 (c14.trans c21.symm)
                            · exact e54 (c21.trans c25.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e7 (c2.trans c29.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e4 (c1.trans c3.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e29 (c8.trans c18.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e31 (c8.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e51 (c20.trans c23.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e33 (c9.trans c27.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e2 (c0.trans c17.symm)
                                      · exact e20 (c6.trans c10.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e2 (c0.trans c17.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                · exact e16 (c5.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e58 (c26.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e51 (c20.trans c23.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e33 (c9.trans c27.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                        · exact e21 (c6.trans c17.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                · exact e15 (c5.trans c17.symm)
                                              · exact e22 (c6.trans c18.symm)
                                              · exact e29 (c8.trans c18.symm)
                                          · exact e1 (c0.trans c10.symm)
                                    · exact e8 (c3.trans c12.symm)
                                    · exact e39 (c12.trans c21.symm)
                                  · exact e9 (c3.trans c13.symm)
                                · exact e3 (c1.trans c2.symm)
                                · exact e5 (c1.trans c13.symm)
                              · exact e6 (c2.trans c21.symm)
                          · exact e45 (c14.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                        · exact e43 (c13.trans c25.symm)
                      · exact e13 (c4.trans c19.symm)
                      · exact e42 (c13.trans c19.symm)
                  · exact e10 (c4.trans c9.symm)
                  · exact e32 (c9.trans c24.symm)
                · exact e11 (c4.trans c11.symm)
            · exact e47 (c15.trans c29.symm)
            · exact e27 (c7.trans c29.symm)
        · exact e25 (c7.trans c15.symm)
      · exact e23 (c6.trans c22.symm)
      · exact e26 (c7.trans c22.symm)
  · rcases f3 (col 7) with c7 | c7 | c7
    · rcases f3 (col 22) with c22 | c22 | c22
      · exact e26 (c7.trans c22.symm)
      · rcases f3 (col 15) with c15 | c15 | c15
        · exact e25 (c7.trans c15.symm)
        · exact e46 (c15.trans c22.symm)
        · rcases f3 (col 11) with c11 | c11 | c11
          · rcases f3 (col 29) with c29 | c29 | c29
            · exact e27 (c7.trans c29.symm)
            · rcases f3 (col 24) with c24 | c24 | c24
              · rcases f3 (col 4) with c4 | c4 | c4
                · exact e11 (c4.trans c11.symm)
                · rcases f3 (col 9) with c9 | c9 | c9
                  · exact e32 (c9.trans c24.symm)
                  · exact e10 (c4.trans c9.symm)
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e42 (c13.trans c19.symm)
                      · exact e13 (c4.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e43 (c13.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e41 (c13.trans c14.symm)
                          · exact e45 (c14.trans c25.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e6 (c2.trans c21.symm)
                              · exact e7 (c2.trans c29.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e5 (c1.trans c13.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e9 (c3.trans c13.symm)
                                  · exact e4 (c1.trans c3.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e39 (c12.trans c21.symm)
                                    · exact e40 (c12.trans c25.symm)
                                    · exact e8 (c3.trans c12.symm)
                                · exact e3 (c1.trans c2.symm)
                            · exact e54 (c21.trans c25.symm)
                            · exact e44 (c14.trans c21.symm)
                        · exact e50 (c19.trans c25.symm)
                    · exact e12 (c4.trans c13.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e50 (c19.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e44 (c14.trans c21.symm)
                            · exact e54 (c21.trans c25.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e3 (c1.trans c2.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e8 (c3.trans c12.symm)
                                    · exact e40 (c12.trans c25.symm)
                                    · exact e39 (c12.trans c21.symm)
                                  · exact e4 (c1.trans c3.symm)
                                  · exact e9 (c3.trans c13.symm)
                                · exact e5 (c1.trans c13.symm)
                              · exact e7 (c2.trans c29.symm)
                              · exact e6 (c2.trans c21.symm)
                          · exact e45 (c14.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                        · exact e43 (c13.trans c25.symm)
                      · exact e13 (c4.trans c19.symm)
                      · exact e42 (c13.trans c19.symm)
                · rcases f3 (col 9) with c9 | c9 | c9
                  · exact e32 (c9.trans c24.symm)
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e42 (c13.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e43 (c13.trans c25.symm)
                        · exact e50 (c19.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e41 (c13.trans c14.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e6 (c2.trans c21.symm)
                              · exact e7 (c2.trans c29.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · exact e5 (c1.trans c13.symm)
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e9 (c3.trans c13.symm)
                                  · exact e4 (c1.trans c3.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e39 (c12.trans c21.symm)
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · exact e2 (c0.trans c17.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e29 (c8.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e31 (c8.trans c31.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e38 (c11.trans c23.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e52 (c20.trans c24.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e2 (c0.trans c17.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e58 (c26.trans c31.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e38 (c11.trans c23.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e52 (c20.trans c24.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                      · exact e20 (c6.trans c10.symm)
                                    · exact e8 (c3.trans c12.symm)
                                · exact e3 (c1.trans c2.symm)
                            · exact e44 (c14.trans c21.symm)
                            · exact e54 (c21.trans c25.symm)
                          · exact e45 (c14.trans c25.symm)
                      · exact e13 (c4.trans c19.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e50 (c19.trans c25.symm)
                        · exact e43 (c13.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e44 (c14.trans c21.symm)
                            · rcases f3 (col 12) with c12 | c12 | c12
                              · rcases f3 (col 3) with c3 | c3 | c3
                                · exact e8 (c3.trans c12.symm)
                                · exact e9 (c3.trans c13.symm)
                                · rcases f3 (col 1) with c1 | c1 | c1
                                  · rcases f3 (col 2) with c2 | c2 | c2
                                    · exact e3 (c1.trans c2.symm)
                                    · exact e6 (c2.trans c21.symm)
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · exact e2 (c0.trans c17.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e29 (c8.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e31 (c8.trans c31.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e38 (c11.trans c23.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e52 (c20.trans c24.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e2 (c0.trans c17.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e58 (c26.trans c31.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · exact e38 (c11.trans c23.symm)
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e52 (c20.trans c24.symm)
                                                        · exact e51 (c20.trans c23.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                          · exact e33 (c9.trans c27.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · exact e38 (c11.trans c23.symm)
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e52 (c20.trans c24.symm)
                                                            · exact e51 (c20.trans c23.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e33 (c9.trans c27.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                      · exact e20 (c6.trans c10.symm)
                                  · exact e5 (c1.trans c13.symm)
                                  · exact e4 (c1.trans c3.symm)
                              · exact e39 (c12.trans c21.symm)
                              · exact e40 (c12.trans c25.symm)
                            · exact e54 (c21.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                          · exact e45 (c14.trans c25.symm)
                      · exact e42 (c13.trans c19.symm)
                      · exact e13 (c4.trans c19.symm)
                    · exact e12 (c4.trans c13.symm)
                  · exact e10 (c4.trans c9.symm)
              · exact e57 (c24.trans c29.symm)
              · exact e24 (c6.trans c24.symm)
            · exact e47 (c15.trans c29.symm)
          · exact e37 (c11.trans c22.symm)
          · exact e36 (c11.trans c15.symm)
      · exact e23 (c6.trans c22.symm)
    · rcases f3 (col 22) with c22 | c22 | c22
      · rcases f3 (col 15) with c15 | c15 | c15
        · exact e46 (c15.trans c22.symm)
        · exact e25 (c7.trans c15.symm)
        · rcases f3 (col 11) with c11 | c11 | c11
          · exact e37 (c11.trans c22.symm)
          · rcases f3 (col 29) with c29 | c29 | c29
            · rcases f3 (col 24) with c24 | c24 | c24
              · exact e57 (c24.trans c29.symm)
              · rcases f3 (col 4) with c4 | c4 | c4
                · rcases f3 (col 9) with c9 | c9 | c9
                  · exact e10 (c4.trans c9.symm)
                  · exact e32 (c9.trans c24.symm)
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · exact e12 (c4.trans c13.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e13 (c4.trans c19.symm)
                      · exact e42 (c13.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e45 (c14.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e54 (c21.trans c25.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e7 (c2.trans c29.symm)
                              · exact e6 (c2.trans c21.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e4 (c1.trans c3.symm)
                                  · exact e9 (c3.trans c13.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e40 (c12.trans c25.symm)
                                    · exact e39 (c12.trans c21.symm)
                                    · exact e8 (c3.trans c12.symm)
                                · exact e5 (c1.trans c13.symm)
                                · exact e3 (c1.trans c2.symm)
                            · exact e44 (c14.trans c21.symm)
                        · exact e43 (c13.trans c25.symm)
                        · exact e50 (c19.trans c25.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e13 (c4.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e45 (c14.trans c25.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e54 (c21.trans c25.symm)
                            · exact e44 (c14.trans c21.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e7 (c2.trans c29.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e4 (c1.trans c3.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · exact e40 (c12.trans c25.symm)
                                    · exact e8 (c3.trans c12.symm)
                                    · exact e39 (c12.trans c21.symm)
                                  · exact e9 (c3.trans c13.symm)
                                · exact e3 (c1.trans c2.symm)
                                · exact e5 (c1.trans c13.symm)
                              · exact e6 (c2.trans c21.symm)
                          · exact e41 (c13.trans c14.symm)
                        · exact e50 (c19.trans c25.symm)
                        · exact e43 (c13.trans c25.symm)
                      · exact e42 (c13.trans c19.symm)
                · exact e11 (c4.trans c11.symm)
                · rcases f3 (col 9) with c9 | c9 | c9
                  · rcases f3 (col 13) with c13 | c13 | c13
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · exact e42 (c13.trans c19.symm)
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e43 (c13.trans c25.symm)
                        · exact e50 (c19.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · exact e41 (c13.trans c14.symm)
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · rcases f3 (col 12) with c12 | c12 | c12
                              · exact e39 (c12.trans c21.symm)
                              · rcases f3 (col 3) with c3 | c3 | c3
                                · exact e9 (c3.trans c13.symm)
                                · exact e8 (c3.trans c12.symm)
                                · rcases f3 (col 1) with c1 | c1 | c1
                                  · exact e5 (c1.trans c13.symm)
                                  · rcases f3 (col 2) with c2 | c2 | c2
                                    · exact e6 (c2.trans c21.symm)
                                    · exact e3 (c1.trans c2.symm)
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · exact e2 (c0.trans c17.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e29 (c8.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e31 (c8.trans c31.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e51 (c20.trans c23.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e33 (c9.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e2 (c0.trans c17.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e58 (c26.trans c31.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e51 (c20.trans c23.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e33 (c9.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                      · exact e20 (c6.trans c10.symm)
                                  · exact e4 (c1.trans c3.symm)
                              · exact e40 (c12.trans c25.symm)
                            · exact e44 (c14.trans c21.symm)
                            · exact e54 (c21.trans c25.symm)
                          · exact e45 (c14.trans c25.symm)
                      · exact e13 (c4.trans c19.symm)
                    · rcases f3 (col 19) with c19 | c19 | c19
                      · rcases f3 (col 25) with c25 | c25 | c25
                        · exact e50 (c19.trans c25.symm)
                        · exact e43 (c13.trans c25.symm)
                        · rcases f3 (col 14) with c14 | c14 | c14
                          · rcases f3 (col 21) with c21 | c21 | c21
                            · exact e44 (c14.trans c21.symm)
                            · rcases f3 (col 2) with c2 | c2 | c2
                              · exact e7 (c2.trans c29.symm)
                              · exact e6 (c2.trans c21.symm)
                              · rcases f3 (col 1) with c1 | c1 | c1
                                · rcases f3 (col 3) with c3 | c3 | c3
                                  · exact e4 (c1.trans c3.symm)
                                  · exact e9 (c3.trans c13.symm)
                                  · rcases f3 (col 12) with c12 | c12 | c12
                                    · rcases f3 (col 10) with c10 | c10 | c10
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · exact e34 (c10.trans c26.symm)
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e28 (c8.trans c16.symm)
                                                      · exact e49 (c16.trans c26.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e31 (c8.trans c31.symm)
                                                        · exact e58 (c26.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e1 (c0.trans c10.symm)
                                          · exact e2 (c0.trans c17.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · exact e29 (c8.trans c18.symm)
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e31 (c8.trans c31.symm)
                                                    · exact e58 (c26.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e51 (c20.trans c23.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e33 (c9.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                      · rcases f3 (col 17) with c17 | c17 | c17
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · exact e2 (c0.trans c17.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · exact e29 (c8.trans c18.symm)
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e15 (c5.trans c17.symm)
                                                · exact e16 (c5.trans c18.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e35 (c10.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 18) with c18 | c18 | c18
                                                  · rcases f3 (col 31) with c31 | c31 | c31
                                                    · exact e58 (c26.trans c31.symm)
                                                    · exact e31 (c8.trans c31.symm)
                                                    · rcases f3 (col 23) with c23 | c23 | c23
                                                      · rcases f3 (col 20) with c20 | c20 | c20
                                                        · exact e51 (c20.trans c23.symm)
                                                        · exact e52 (c20.trans c24.symm)
                                                        · rcases f3 (col 27) with c27 | c27 | c27
                                                          · exact e33 (c9.trans c27.symm)
                                                          · rcases f3 (col 30) with c30 | c30 | c30
                                                            · exact e55 (c23.trans c30.symm)
                                                            · exact e59 (c27.trans c30.symm)
                                                            · exact e14 (c4.trans c30.symm)
                                                          · exact e53 (c20.trans c27.symm)
                                                      · exact e38 (c11.trans c23.symm)
                                                      · exact e56 (c23.trans c31.symm)
                                                  · exact e29 (c8.trans c18.symm)
                                                  · exact e22 (c6.trans c18.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · rcases f3 (col 0) with c0 | c0 | c0
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · exact e0 (c0.trans c8.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · exact e49 (c16.trans c26.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e18 (c5.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e30 (c8.trans c28.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · exact e17 (c5.trans c26.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · exact e28 (c8.trans c16.symm)
                                          · exact e1 (c0.trans c10.symm)
                                          · rcases f3 (col 8) with c8 | c8 | c8
                                            · rcases f3 (col 16) with c16 | c16 | c16
                                              · exact e28 (c8.trans c16.symm)
                                              · exact e48 (c16.trans c17.symm)
                                              · rcases f3 (col 26) with c26 | c26 | c26
                                                · rcases f3 (col 5) with c5 | c5 | c5
                                                  · exact e17 (c5.trans c26.symm)
                                                  · exact e15 (c5.trans c17.symm)
                                                  · rcases f3 (col 28) with c28 | c28 | c28
                                                    · exact e30 (c8.trans c28.symm)
                                                    · exact e35 (c10.trans c28.symm)
                                                    · exact e18 (c5.trans c28.symm)
                                                · exact e34 (c10.trans c26.symm)
                                                · exact e49 (c16.trans c26.symm)
                                            · rcases f3 (col 18) with c18 | c18 | c18
                                              · rcases f3 (col 5) with c5 | c5 | c5
                                                · exact e16 (c5.trans c18.symm)
                                                · exact e15 (c5.trans c17.symm)
                                                · rcases f3 (col 28) with c28 | c28 | c28
                                                  · rcases f3 (col 26) with c26 | c26 | c26
                                                    · rcases f3 (col 16) with c16 | c16 | c16
                                                      · exact e49 (c16.trans c26.symm)
                                                      · exact e28 (c8.trans c16.symm)
                                                      · rcases f3 (col 31) with c31 | c31 | c31
                                                        · exact e58 (c26.trans c31.symm)
                                                        · exact e31 (c8.trans c31.symm)
                                                        · rcases f3 (col 23) with c23 | c23 | c23
                                                          · rcases f3 (col 20) with c20 | c20 | c20
                                                            · exact e51 (c20.trans c23.symm)
                                                            · exact e52 (c20.trans c24.symm)
                                                            · rcases f3 (col 27) with c27 | c27 | c27
                                                              · exact e33 (c9.trans c27.symm)
                                                              · rcases f3 (col 30) with c30 | c30 | c30
                                                                · exact e55 (c23.trans c30.symm)
                                                                · exact e59 (c27.trans c30.symm)
                                                                · exact e14 (c4.trans c30.symm)
                                                              · exact e53 (c20.trans c27.symm)
                                                          · exact e38 (c11.trans c23.symm)
                                                          · exact e56 (c23.trans c31.symm)
                                                    · exact e34 (c10.trans c26.symm)
                                                    · exact e17 (c5.trans c26.symm)
                                                  · exact e30 (c8.trans c28.symm)
                                                  · exact e18 (c5.trans c28.symm)
                                              · exact e29 (c8.trans c18.symm)
                                              · exact e22 (c6.trans c18.symm)
                                            · exact e0 (c0.trans c8.symm)
                                        · exact e21 (c6.trans c17.symm)
                                      · exact e20 (c6.trans c10.symm)
                                    · exact e39 (c12.trans c21.symm)
                                    · exact e8 (c3.trans c12.symm)
                                · exact e5 (c1.trans c13.symm)
                                · exact e3 (c1.trans c2.symm)
                            · exact e54 (c21.trans c25.symm)
                          · exact e41 (c13.trans c14.symm)
                          · exact e45 (c14.trans c25.symm)
                      · exact e42 (c13.trans c19.symm)
                      · exact e13 (c4.trans c19.symm)
                    · exact e12 (c4.trans c13.symm)
                  · exact e32 (c9.trans c24.symm)
                  · exact e10 (c4.trans c9.symm)
              · exact e24 (c6.trans c24.symm)
            · exact e27 (c7.trans c29.symm)
            · exact e47 (c15.trans c29.symm)
          · exact e36 (c11.trans c15.symm)
      · exact e26 (c7.trans c22.symm)
      · exact e23 (c6.trans c22.symm)
    · exact e19 (c6.trans c7.symm)
