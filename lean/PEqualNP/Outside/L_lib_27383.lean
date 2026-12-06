import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27383_aux

theorem f3 (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

theorem perm3 : ∀ a b : Fin 3, a ≠ b → ∃ σ : Equiv.Perm (Fin 3), σ a = 0 ∧ σ b = 1 := by
  decide

set_option maxHeartbeats 0 in
theorem core (col : ℕ → Fin 3) (h : ∀ e ∈ ([(0, 5), (0, 9), (0, 26), (1, 12), (1, 15), (1, 21), (1, 29), (2, 16), (2, 17), (2, 18), (2, 23), (3, 11), (3, 14), (3, 26), (4, 14), (4, 26), (4, 29), (5, 17), (5, 18), (5, 30), (6, 17), (6, 26), (6, 30), (7, 11), (7, 12), (7, 31), (8, 14), (8, 15), (8, 28), (8, 29), (9, 13), (9, 30), (9, 31), (10, 21), (10, 26), (10, 31), (11, 16), (11, 23), (11, 24), (12, 19), (12, 26), (13, 19), (13, 26), (14, 24), (15, 26), (16, 26), (17, 20), (18, 26), (19, 21), (19, 31), (20, 23), (20, 26), (21, 27), (22, 23), (22, 24), (22, 26), (24, 28), (25, 26), (25, 30), (25, 31), (26, 27), (26, 28), (27, 29)] : List (ℕ × ℕ)), col e.1 ≠ col e.2)
    (h0 : col 26 = 0) (h1 : col 12 = 1) : False := by
  have e0 : col 0 ≠ col 5 := h (0, 5) (by simp)
  have e1 : col 0 ≠ col 9 := h (0, 9) (by simp)
  have e2 : col 0 ≠ col 26 := h (0, 26) (by simp)
  have e3 : col 1 ≠ col 12 := h (1, 12) (by simp)
  have e4 : col 1 ≠ col 15 := h (1, 15) (by simp)
  have e5 : col 1 ≠ col 21 := h (1, 21) (by simp)
  have e6 : col 1 ≠ col 29 := h (1, 29) (by simp)
  have e7 : col 2 ≠ col 16 := h (2, 16) (by simp)
  have e8 : col 2 ≠ col 17 := h (2, 17) (by simp)
  have e9 : col 2 ≠ col 18 := h (2, 18) (by simp)
  have e10 : col 2 ≠ col 23 := h (2, 23) (by simp)
  have e11 : col 3 ≠ col 11 := h (3, 11) (by simp)
  have e12 : col 3 ≠ col 14 := h (3, 14) (by simp)
  have e13 : col 3 ≠ col 26 := h (3, 26) (by simp)
  have e14 : col 4 ≠ col 14 := h (4, 14) (by simp)
  have e15 : col 4 ≠ col 26 := h (4, 26) (by simp)
  have e16 : col 4 ≠ col 29 := h (4, 29) (by simp)
  have e17 : col 5 ≠ col 17 := h (5, 17) (by simp)
  have e18 : col 5 ≠ col 18 := h (5, 18) (by simp)
  have e19 : col 5 ≠ col 30 := h (5, 30) (by simp)
  have e20 : col 6 ≠ col 17 := h (6, 17) (by simp)
  have e21 : col 6 ≠ col 26 := h (6, 26) (by simp)
  have e22 : col 6 ≠ col 30 := h (6, 30) (by simp)
  have e23 : col 7 ≠ col 11 := h (7, 11) (by simp)
  have e24 : col 7 ≠ col 12 := h (7, 12) (by simp)
  have e25 : col 7 ≠ col 31 := h (7, 31) (by simp)
  have e26 : col 8 ≠ col 14 := h (8, 14) (by simp)
  have e27 : col 8 ≠ col 15 := h (8, 15) (by simp)
  have e28 : col 8 ≠ col 28 := h (8, 28) (by simp)
  have e29 : col 8 ≠ col 29 := h (8, 29) (by simp)
  have e30 : col 9 ≠ col 13 := h (9, 13) (by simp)
  have e31 : col 9 ≠ col 30 := h (9, 30) (by simp)
  have e32 : col 9 ≠ col 31 := h (9, 31) (by simp)
  have e33 : col 10 ≠ col 21 := h (10, 21) (by simp)
  have e34 : col 10 ≠ col 26 := h (10, 26) (by simp)
  have e35 : col 10 ≠ col 31 := h (10, 31) (by simp)
  have e36 : col 11 ≠ col 16 := h (11, 16) (by simp)
  have e37 : col 11 ≠ col 23 := h (11, 23) (by simp)
  have e38 : col 11 ≠ col 24 := h (11, 24) (by simp)
  have e39 : col 12 ≠ col 19 := h (12, 19) (by simp)
  have e40 : col 12 ≠ col 26 := h (12, 26) (by simp)
  have e41 : col 13 ≠ col 19 := h (13, 19) (by simp)
  have e42 : col 13 ≠ col 26 := h (13, 26) (by simp)
  have e43 : col 14 ≠ col 24 := h (14, 24) (by simp)
  have e44 : col 15 ≠ col 26 := h (15, 26) (by simp)
  have e45 : col 16 ≠ col 26 := h (16, 26) (by simp)
  have e46 : col 17 ≠ col 20 := h (17, 20) (by simp)
  have e47 : col 18 ≠ col 26 := h (18, 26) (by simp)
  have e48 : col 19 ≠ col 21 := h (19, 21) (by simp)
  have e49 : col 19 ≠ col 31 := h (19, 31) (by simp)
  have e50 : col 20 ≠ col 23 := h (20, 23) (by simp)
  have e51 : col 20 ≠ col 26 := h (20, 26) (by simp)
  have e52 : col 21 ≠ col 27 := h (21, 27) (by simp)
  have e53 : col 22 ≠ col 23 := h (22, 23) (by simp)
  have e54 : col 22 ≠ col 24 := h (22, 24) (by simp)
  have e55 : col 22 ≠ col 26 := h (22, 26) (by simp)
  have e56 : col 24 ≠ col 28 := h (24, 28) (by simp)
  have e57 : col 25 ≠ col 26 := h (25, 26) (by simp)
  have e58 : col 25 ≠ col 30 := h (25, 30) (by simp)
  have e59 : col 25 ≠ col 31 := h (25, 31) (by simp)
  have e60 : col 26 ≠ col 27 := h (26, 27) (by simp)
  have e61 : col 26 ≠ col 28 := h (26, 28) (by simp)
  have e62 : col 27 ≠ col 29 := h (27, 29) (by simp)
  clear h
  generalize col 0 = c0 at *
  generalize col 1 = c1 at *
  generalize col 2 = c2 at *
  generalize col 3 = c3 at *
  generalize col 4 = c4 at *
  generalize col 5 = c5 at *
  generalize col 6 = c6 at *
  generalize col 7 = c7 at *
  generalize col 8 = c8 at *
  generalize col 9 = c9 at *
  generalize col 10 = c10 at *
  generalize col 11 = c11 at *
  generalize col 12 = c12 at *
  generalize col 13 = c13 at *
  generalize col 14 = c14 at *
  generalize col 15 = c15 at *
  generalize col 16 = c16 at *
  generalize col 17 = c17 at *
  generalize col 18 = c18 at *
  generalize col 19 = c19 at *
  generalize col 20 = c20 at *
  generalize col 21 = c21 at *
  generalize col 22 = c22 at *
  generalize col 23 = c23 at *
  generalize col 24 = c24 at *
  generalize col 25 = c25 at *
  generalize col 26 = c26 at *
  generalize col 27 = c27 at *
  generalize col 28 = c28 at *
  generalize col 29 = c29 at *
  generalize col 30 = c30 at *
  generalize col 31 = c31 at *
  subst h0 h1
  rcases f3 c1 with rfl | rfl | rfl
  · rcases f3 c19 with rfl | rfl | rfl
    · rcases f3 c31 with rfl | rfl | rfl
      · exact e49 rfl
      · rcases f3 c10 with rfl | rfl | rfl
        · exact e34 rfl
        · exact e35 rfl
        · rcases f3 c21 with rfl | rfl | rfl
          · exact e5 rfl
          · rcases f3 c25 with rfl | rfl | rfl
            · exact e57 rfl
            · exact e59 rfl
            · rcases f3 c27 with rfl | rfl | rfl
              · exact e60 rfl
              · exact e52 rfl
              · rcases f3 c29 with rfl | rfl | rfl
                · exact e6 rfl
                · rcases f3 c4 with rfl | rfl | rfl
                  · exact e15 rfl
                  · exact e16 rfl
                  · rcases f3 c8 with rfl | rfl | rfl
                    · rcases f3 c14 with rfl | rfl | rfl
                      · exact e26 rfl
                      · rcases f3 c3 with rfl | rfl | rfl
                        · exact e13 rfl
                        · exact e12 rfl
                        · rcases f3 c11 with rfl | rfl | rfl
                          · rcases f3 c24 with rfl | rfl | rfl
                            · exact e38 rfl
                            · exact e43 rfl
                            · rcases f3 c7 with rfl | rfl | rfl
                              · exact e23 rfl
                              · exact e24 rfl
                              · rcases f3 c22 with rfl | rfl | rfl
                                · exact e55 rfl
                                · rcases f3 c23 with rfl | rfl | rfl
                                  · exact e37 rfl
                                  · exact e53 rfl
                                  · rcases f3 c20 with rfl | rfl | rfl
                                    · exact e51 rfl
                                    · rcases f3 c28 with rfl | rfl | rfl
                                      · exact e28 rfl
                                      · rcases f3 c2 with rfl | rfl | rfl
                                        · rcases f3 c17 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · exact e46 rfl
                                          · rcases f3 c6 with rfl | rfl | rfl
                                            · exact e21 rfl
                                            · rcases f3 c30 with rfl | rfl | rfl
                                              · rcases f3 c5 with rfl | rfl | rfl
                                                · exact e19 rfl
                                                · rcases f3 c9 with rfl | rfl | rfl
                                                  · exact e31 rfl
                                                  · exact e32 rfl
                                                  · rcases f3 c0 with rfl | rfl | rfl
                                                    · exact e2 rfl
                                                    · exact e0 rfl
                                                    · exact e1 rfl
                                                · exact e17 rfl
                                              · exact e22 rfl
                                              · exact e58 rfl
                                            · exact e20 rfl
                                        · rcases f3 c16 with rfl | rfl | rfl
                                          · exact e36 rfl
                                          · exact e7 rfl
                                          · rcases f3 c18 with rfl | rfl | rfl
                                            · exact e47 rfl
                                            · exact e9 rfl
                                            · rcases f3 c5 with rfl | rfl | rfl
                                              · rcases f3 c17 with rfl | rfl | rfl
                                                · exact e17 rfl
                                                · exact e8 rfl
                                                · rcases f3 c30 with rfl | rfl | rfl
                                                  · exact e19 rfl
                                                  · rcases f3 c6 with rfl | rfl | rfl
                                                    · exact e21 rfl
                                                    · exact e22 rfl
                                                    · exact e20 rfl
                                                  · exact e58 rfl
                                              · rcases f3 c30 with rfl | rfl | rfl
                                                · rcases f3 c9 with rfl | rfl | rfl
                                                  · exact e31 rfl
                                                  · exact e32 rfl
                                                  · rcases f3 c0 with rfl | rfl | rfl
                                                    · exact e2 rfl
                                                    · exact e0 rfl
                                                    · exact e1 rfl
                                                · exact e19 rfl
                                                · exact e58 rfl
                                              · exact e18 rfl
                                        · exact e10 rfl
                                      · exact e56 rfl
                                    · exact e50 rfl
                                · exact e54 rfl
                          · rcases f3 c16 with rfl | rfl | rfl
                            · exact e45 rfl
                            · exact e36 rfl
                            · rcases f3 c2 with rfl | rfl | rfl
                              · rcases f3 c23 with rfl | rfl | rfl
                                · exact e10 rfl
                                · exact e37 rfl
                                · rcases f3 c20 with rfl | rfl | rfl
                                  · exact e51 rfl
                                  · rcases f3 c17 with rfl | rfl | rfl
                                    · exact e8 rfl
                                    · exact e46 rfl
                                    · rcases f3 c6 with rfl | rfl | rfl
                                      · exact e21 rfl
                                      · rcases f3 c30 with rfl | rfl | rfl
                                        · rcases f3 c5 with rfl | rfl | rfl
                                          · exact e19 rfl
                                          · rcases f3 c9 with rfl | rfl | rfl
                                            · exact e31 rfl
                                            · exact e32 rfl
                                            · rcases f3 c0 with rfl | rfl | rfl
                                              · exact e2 rfl
                                              · exact e0 rfl
                                              · exact e1 rfl
                                          · exact e17 rfl
                                        · exact e22 rfl
                                        · exact e58 rfl
                                      · exact e20 rfl
                                  · exact e50 rfl
                              · rcases f3 c18 with rfl | rfl | rfl
                                · exact e47 rfl
                                · exact e9 rfl
                                · rcases f3 c5 with rfl | rfl | rfl
                                  · rcases f3 c17 with rfl | rfl | rfl
                                    · exact e17 rfl
                                    · exact e8 rfl
                                    · rcases f3 c30 with rfl | rfl | rfl
                                      · exact e19 rfl
                                      · rcases f3 c6 with rfl | rfl | rfl
                                        · exact e21 rfl
                                        · exact e22 rfl
                                        · exact e20 rfl
                                      · exact e58 rfl
                                  · rcases f3 c30 with rfl | rfl | rfl
                                    · rcases f3 c9 with rfl | rfl | rfl
                                      · exact e31 rfl
                                      · exact e32 rfl
                                      · rcases f3 c0 with rfl | rfl | rfl
                                        · exact e2 rfl
                                        · exact e0 rfl
                                        · exact e1 rfl
                                    · exact e19 rfl
                                    · exact e58 rfl
                                  · exact e18 rfl
                              · exact e7 rfl
                          · exact e11 rfl
                      · exact e14 rfl
                    · exact e29 rfl
                    · rcases f3 c15 with rfl | rfl | rfl
                      · exact e4 rfl
                      · rcases f3 c28 with rfl | rfl | rfl
                        · exact e61 rfl
                        · rcases f3 c9 with rfl | rfl | rfl
                          · rcases f3 c30 with rfl | rfl | rfl
                            · exact e31 rfl
                            · rcases f3 c6 with rfl | rfl | rfl
                              · exact e21 rfl
                              · exact e22 rfl
                              · rcases f3 c5 with rfl | rfl | rfl
                                · rcases f3 c17 with rfl | rfl | rfl
                                  · exact e17 rfl
                                  · rcases f3 c20 with rfl | rfl | rfl
                                    · exact e51 rfl
                                    · exact e46 rfl
                                    · rcases f3 c2 with rfl | rfl | rfl
                                      · rcases f3 c23 with rfl | rfl | rfl
                                        · exact e10 rfl
                                        · rcases f3 c22 with rfl | rfl | rfl
                                          · exact e55 rfl
                                          · exact e53 rfl
                                          · rcases f3 c24 with rfl | rfl | rfl
                                            · rcases f3 c11 with rfl | rfl | rfl
                                              · exact e38 rfl
                                              · exact e37 rfl
                                              · rcases f3 c14 with rfl | rfl | rfl
                                                · exact e43 rfl
                                                · rcases f3 c3 with rfl | rfl | rfl
                                                  · exact e13 rfl
                                                  · exact e12 rfl
                                                  · exact e11 rfl
                                                · exact e14 rfl
                                            · exact e56 rfl
                                            · exact e54 rfl
                                        · exact e50 rfl
                                      · exact e8 rfl
                                      · rcases f3 c16 with rfl | rfl | rfl
                                        · exact e45 rfl
                                        · rcases f3 c18 with rfl | rfl | rfl
                                          · exact e18 rfl
                                          · rcases f3 c11 with rfl | rfl | rfl
                                            · rcases f3 c23 with rfl | rfl | rfl
                                              · exact e37 rfl
                                              · rcases f3 c24 with rfl | rfl | rfl
                                                · exact e38 rfl
                                                · exact e56 rfl
                                                · rcases f3 c22 with rfl | rfl | rfl
                                                  · exact e55 rfl
                                                  · exact e53 rfl
                                                  · exact e54 rfl
                                              · exact e10 rfl
                                            · exact e36 rfl
                                            · rcases f3 c24 with rfl | rfl | rfl
                                              · rcases f3 c14 with rfl | rfl | rfl
                                                · exact e43 rfl
                                                · rcases f3 c3 with rfl | rfl | rfl
                                                  · exact e13 rfl
                                                  · exact e12 rfl
                                                  · exact e11 rfl
                                                · exact e14 rfl
                                              · exact e56 rfl
                                              · exact e38 rfl
                                          · exact e9 rfl
                                        · exact e7 rfl
                                  · exact e20 rfl
                                · exact e19 rfl
                                · rcases f3 c0 with rfl | rfl | rfl
                                  · exact e1 rfl
                                  · rcases f3 c18 with rfl | rfl | rfl
                                    · exact e47 rfl
                                    · rcases f3 c2 with rfl | rfl | rfl
                                      · rcases f3 c17 with rfl | rfl | rfl
                                        · exact e8 rfl
                                        · rcases f3 c20 with rfl | rfl | rfl
                                          · exact e51 rfl
                                          · exact e46 rfl
                                          · rcases f3 c23 with rfl | rfl | rfl
                                            · exact e10 rfl
                                            · rcases f3 c22 with rfl | rfl | rfl
                                              · exact e55 rfl
                                              · exact e53 rfl
                                              · rcases f3 c24 with rfl | rfl | rfl
                                                · rcases f3 c11 with rfl | rfl | rfl
                                                  · exact e38 rfl
                                                  · exact e37 rfl
                                                  · rcases f3 c14 with rfl | rfl | rfl
                                                    · exact e43 rfl
                                                    · rcases f3 c3 with rfl | rfl | rfl
                                                      · exact e13 rfl
                                                      · exact e12 rfl
                                                      · exact e11 rfl
                                                    · exact e14 rfl
                                                · exact e56 rfl
                                                · exact e54 rfl
                                            · exact e50 rfl
                                        · exact e17 rfl
                                      · exact e9 rfl
                                      · rcases f3 c16 with rfl | rfl | rfl
                                        · exact e45 rfl
                                        · rcases f3 c11 with rfl | rfl | rfl
                                          · rcases f3 c23 with rfl | rfl | rfl
                                            · exact e37 rfl
                                            · rcases f3 c24 with rfl | rfl | rfl
                                              · exact e38 rfl
                                              · exact e56 rfl
                                              · rcases f3 c22 with rfl | rfl | rfl
                                                · exact e55 rfl
                                                · exact e53 rfl
                                                · exact e54 rfl
                                            · exact e10 rfl
                                          · exact e36 rfl
                                          · rcases f3 c24 with rfl | rfl | rfl
                                            · rcases f3 c14 with rfl | rfl | rfl
                                              · exact e43 rfl
                                              · rcases f3 c3 with rfl | rfl | rfl
                                                · exact e13 rfl
                                                · exact e12 rfl
                                                · exact e11 rfl
                                              · exact e14 rfl
                                            · exact e56 rfl
                                            · exact e38 rfl
                                        · exact e7 rfl
                                    · exact e18 rfl
                                  · exact e0 rfl
                            · exact e58 rfl
                          · exact e32 rfl
                          · rcases f3 c0 with rfl | rfl | rfl
                            · exact e2 rfl
                            · rcases f3 c13 with rfl | rfl | rfl
                              · exact e41 rfl
                              · rcases f3 c5 with rfl | rfl | rfl
                                · rcases f3 c30 with rfl | rfl | rfl
                                  · exact e19 rfl
                                  · rcases f3 c6 with rfl | rfl | rfl
                                    · exact e21 rfl
                                    · exact e22 rfl
                                    · rcases f3 c17 with rfl | rfl | rfl
                                      · exact e17 rfl
                                      · rcases f3 c20 with rfl | rfl | rfl
                                        · exact e51 rfl
                                        · exact e46 rfl
                                        · rcases f3 c2 with rfl | rfl | rfl
                                          · rcases f3 c23 with rfl | rfl | rfl
                                            · exact e10 rfl
                                            · rcases f3 c22 with rfl | rfl | rfl
                                              · exact e55 rfl
                                              · exact e53 rfl
                                              · rcases f3 c24 with rfl | rfl | rfl
                                                · rcases f3 c11 with rfl | rfl | rfl
                                                  · exact e38 rfl
                                                  · exact e37 rfl
                                                  · rcases f3 c14 with rfl | rfl | rfl
                                                    · exact e43 rfl
                                                    · rcases f3 c3 with rfl | rfl | rfl
                                                      · exact e13 rfl
                                                      · exact e12 rfl
                                                      · exact e11 rfl
                                                    · exact e14 rfl
                                                · exact e56 rfl
                                                · exact e54 rfl
                                            · exact e50 rfl
                                          · exact e8 rfl
                                          · rcases f3 c16 with rfl | rfl | rfl
                                            · exact e45 rfl
                                            · rcases f3 c18 with rfl | rfl | rfl
                                              · exact e18 rfl
                                              · rcases f3 c11 with rfl | rfl | rfl
                                                · rcases f3 c23 with rfl | rfl | rfl
                                                  · exact e37 rfl
                                                  · rcases f3 c24 with rfl | rfl | rfl
                                                    · exact e38 rfl
                                                    · exact e56 rfl
                                                    · rcases f3 c22 with rfl | rfl | rfl
                                                      · exact e55 rfl
                                                      · exact e53 rfl
                                                      · exact e54 rfl
                                                  · exact e10 rfl
                                                · exact e36 rfl
                                                · rcases f3 c24 with rfl | rfl | rfl
                                                  · rcases f3 c14 with rfl | rfl | rfl
                                                    · exact e43 rfl
                                                    · rcases f3 c3 with rfl | rfl | rfl
                                                      · exact e13 rfl
                                                      · exact e12 rfl
                                                      · exact e11 rfl
                                                    · exact e14 rfl
                                                  · exact e56 rfl
                                                  · exact e38 rfl
                                              · exact e9 rfl
                                            · exact e7 rfl
                                      · exact e20 rfl
                                  · exact e31 rfl
                                · exact e0 rfl
                                · rcases f3 c18 with rfl | rfl | rfl
                                  · exact e47 rfl
                                  · rcases f3 c2 with rfl | rfl | rfl
                                    · rcases f3 c17 with rfl | rfl | rfl
                                      · exact e8 rfl
                                      · rcases f3 c6 with rfl | rfl | rfl
                                        · exact e21 rfl
                                        · exact e20 rfl
                                        · rcases f3 c20 with rfl | rfl | rfl
                                          · exact e51 rfl
                                          · exact e46 rfl
                                          · rcases f3 c23 with rfl | rfl | rfl
                                            · exact e10 rfl
                                            · rcases f3 c22 with rfl | rfl | rfl
                                              · exact e55 rfl
                                              · exact e53 rfl
                                              · rcases f3 c24 with rfl | rfl | rfl
                                                · rcases f3 c11 with rfl | rfl | rfl
                                                  · exact e38 rfl
                                                  · exact e37 rfl
                                                  · rcases f3 c14 with rfl | rfl | rfl
                                                    · exact e43 rfl
                                                    · rcases f3 c3 with rfl | rfl | rfl
                                                      · exact e13 rfl
                                                      · exact e12 rfl
                                                      · exact e11 rfl
                                                    · exact e14 rfl
                                                · exact e56 rfl
                                                · exact e54 rfl
                                            · exact e50 rfl
                                      · exact e17 rfl
                                    · exact e9 rfl
                                    · rcases f3 c16 with rfl | rfl | rfl
                                      · exact e45 rfl
                                      · rcases f3 c11 with rfl | rfl | rfl
                                        · rcases f3 c23 with rfl | rfl | rfl
                                          · exact e37 rfl
                                          · rcases f3 c24 with rfl | rfl | rfl
                                            · exact e38 rfl
                                            · exact e56 rfl
                                            · rcases f3 c22 with rfl | rfl | rfl
                                              · exact e55 rfl
                                              · exact e53 rfl
                                              · exact e54 rfl
                                          · exact e10 rfl
                                        · exact e36 rfl
                                        · rcases f3 c24 with rfl | rfl | rfl
                                          · rcases f3 c14 with rfl | rfl | rfl
                                            · exact e43 rfl
                                            · rcases f3 c3 with rfl | rfl | rfl
                                              · exact e13 rfl
                                              · exact e12 rfl
                                              · exact e11 rfl
                                            · exact e14 rfl
                                          · exact e56 rfl
                                          · exact e38 rfl
                                      · exact e7 rfl
                                  · exact e18 rfl
                              · exact e30 rfl
                            · exact e1 rfl
                        · exact e28 rfl
                      · exact e27 rfl
                · exact e62 rfl
          · exact e33 rfl
      · rcases f3 c7 with rfl | rfl | rfl
        · rcases f3 c10 with rfl | rfl | rfl
          · exact e34 rfl
          · rcases f3 c21 with rfl | rfl | rfl
            · exact e5 rfl
            · exact e33 rfl
            · rcases f3 c25 with rfl | rfl | rfl
              · exact e57 rfl
              · rcases f3 c27 with rfl | rfl | rfl
                · exact e60 rfl
                · rcases f3 c29 with rfl | rfl | rfl
                  · exact e6 rfl
                  · exact e62 rfl
                  · rcases f3 c4 with rfl | rfl | rfl
                    · exact e15 rfl
                    · rcases f3 c11 with rfl | rfl | rfl
                      · exact e23 rfl
                      · rcases f3 c3 with rfl | rfl | rfl
                        · exact e13 rfl
                        · exact e11 rfl
                        · rcases f3 c14 with rfl | rfl | rfl
                          · rcases f3 c8 with rfl | rfl | rfl
                            · exact e26 rfl
                            · rcases f3 c24 with rfl | rfl | rfl
                              · exact e43 rfl
                              · exact e38 rfl
                              · rcases f3 c28 with rfl | rfl | rfl
                                · exact e61 rfl
                                · exact e28 rfl
                                · exact e56 rfl
                            · exact e29 rfl
                          · exact e14 rfl
                          · exact e12 rfl
                      · rcases f3 c3 with rfl | rfl | rfl
                        · exact e13 rfl
                        · rcases f3 c16 with rfl | rfl | rfl
                          · exact e45 rfl
                          · rcases f3 c2 with rfl | rfl | rfl
                            · rcases f3 c23 with rfl | rfl | rfl
                              · exact e10 rfl
                              · rcases f3 c20 with rfl | rfl | rfl
                                · exact e51 rfl
                                · exact e50 rfl
                                · rcases f3 c17 with rfl | rfl | rfl
                                  · exact e8 rfl
                                  · rcases f3 c6 with rfl | rfl | rfl
                                    · exact e21 rfl
                                    · exact e20 rfl
                                    · rcases f3 c30 with rfl | rfl | rfl
                                      · rcases f3 c5 with rfl | rfl | rfl
                                        · exact e19 rfl
                                        · exact e17 rfl
                                        · rcases f3 c9 with rfl | rfl | rfl
                                          · exact e31 rfl
                                          · rcases f3 c0 with rfl | rfl | rfl
                                            · exact e2 rfl
                                            · exact e1 rfl
                                            · exact e0 rfl
                                          · exact e32 rfl
                                      · exact e58 rfl
                                      · exact e22 rfl
                                  · exact e46 rfl
                              · exact e37 rfl
                            · exact e7 rfl
                            · rcases f3 c18 with rfl | rfl | rfl
                              · exact e47 rfl
                              · rcases f3 c5 with rfl | rfl | rfl
                                · rcases f3 c17 with rfl | rfl | rfl
                                  · exact e17 rfl
                                  · rcases f3 c30 with rfl | rfl | rfl
                                    · exact e19 rfl
                                    · exact e58 rfl
                                    · rcases f3 c6 with rfl | rfl | rfl
                                      · exact e21 rfl
                                      · exact e20 rfl
                                      · exact e22 rfl
                                  · exact e8 rfl
                                · exact e18 rfl
                                · rcases f3 c30 with rfl | rfl | rfl
                                  · rcases f3 c9 with rfl | rfl | rfl
                                    · exact e31 rfl
                                    · rcases f3 c0 with rfl | rfl | rfl
                                      · exact e2 rfl
                                      · exact e1 rfl
                                      · exact e0 rfl
                                    · exact e32 rfl
                                  · exact e58 rfl
                                  · exact e19 rfl
                              · exact e9 rfl
                          · exact e36 rfl
                        · exact e11 rfl
                    · exact e16 rfl
                · exact e52 rfl
              · exact e59 rfl
          · exact e35 rfl
        · exact e24 rfl
        · exact e25 rfl
    · exact e39 rfl
    · rcases f3 c21 with rfl | rfl | rfl
      · exact e5 rfl
      · rcases f3 c10 with rfl | rfl | rfl
        · exact e34 rfl
        · exact e33 rfl
        · rcases f3 c13 with rfl | rfl | rfl
          · exact e42 rfl
          · rcases f3 c27 with rfl | rfl | rfl
            · exact e60 rfl
            · exact e52 rfl
            · rcases f3 c29 with rfl | rfl | rfl
              · exact e6 rfl
              · rcases f3 c4 with rfl | rfl | rfl
                · exact e15 rfl
                · exact e16 rfl
                · rcases f3 c31 with rfl | rfl | rfl
                  · rcases f3 c9 with rfl | rfl | rfl
                    · exact e32 rfl
                    · exact e30 rfl
                    · rcases f3 c0 with rfl | rfl | rfl
                      · exact e2 rfl
                      · rcases f3 c7 with rfl | rfl | rfl
                        · exact e25 rfl
                        · exact e24 rfl
                        · rcases f3 c11 with rfl | rfl | rfl
                          · rcases f3 c5 with rfl | rfl | rfl
                            · rcases f3 c30 with rfl | rfl | rfl
                              · exact e19 rfl
                              · rcases f3 c6 with rfl | rfl | rfl
                                · exact e21 rfl
                                · exact e22 rfl
                                · rcases f3 c17 with rfl | rfl | rfl
                                  · exact e17 rfl
                                  · rcases f3 c20 with rfl | rfl | rfl
                                    · exact e51 rfl
                                    · exact e46 rfl
                                    · rcases f3 c23 with rfl | rfl | rfl
                                      · exact e37 rfl
                                      · rcases f3 c22 with rfl | rfl | rfl
                                        · exact e55 rfl
                                        · exact e53 rfl
                                        · rcases f3 c24 with rfl | rfl | rfl
                                          · exact e38 rfl
                                          · rcases f3 c14 with rfl | rfl | rfl
                                            · rcases f3 c8 with rfl | rfl | rfl
                                              · exact e26 rfl
                                              · exact e29 rfl
                                              · rcases f3 c28 with rfl | rfl | rfl
                                                · exact e61 rfl
                                                · exact e56 rfl
                                                · exact e28 rfl
                                            · exact e43 rfl
                                            · exact e14 rfl
                                          · exact e54 rfl
                                      · exact e50 rfl
                                  · exact e20 rfl
                              · exact e31 rfl
                            · exact e0 rfl
                            · rcases f3 c18 with rfl | rfl | rfl
                              · exact e47 rfl
                              · rcases f3 c2 with rfl | rfl | rfl
                                · rcases f3 c17 with rfl | rfl | rfl
                                  · exact e8 rfl
                                  · rcases f3 c6 with rfl | rfl | rfl
                                    · exact e21 rfl
                                    · exact e20 rfl
                                    · rcases f3 c20 with rfl | rfl | rfl
                                      · exact e51 rfl
                                      · exact e46 rfl
                                      · rcases f3 c23 with rfl | rfl | rfl
                                        · exact e10 rfl
                                        · rcases f3 c22 with rfl | rfl | rfl
                                          · exact e55 rfl
                                          · exact e53 rfl
                                          · rcases f3 c24 with rfl | rfl | rfl
                                            · exact e38 rfl
                                            · rcases f3 c14 with rfl | rfl | rfl
                                              · rcases f3 c8 with rfl | rfl | rfl
                                                · exact e26 rfl
                                                · exact e29 rfl
                                                · rcases f3 c28 with rfl | rfl | rfl
                                                  · exact e61 rfl
                                                  · exact e56 rfl
                                                  · exact e28 rfl
                                              · exact e43 rfl
                                              · exact e14 rfl
                                            · exact e54 rfl
                                        · exact e50 rfl
                                  · exact e17 rfl
                                · exact e9 rfl
                                · rcases f3 c23 with rfl | rfl | rfl
                                  · exact e37 rfl
                                  · rcases f3 c16 with rfl | rfl | rfl
                                    · exact e36 rfl
                                    · rcases f3 c20 with rfl | rfl | rfl
                                      · exact e51 rfl
                                      · exact e50 rfl
                                      · rcases f3 c22 with rfl | rfl | rfl
                                        · exact e55 rfl
                                        · exact e53 rfl
                                        · rcases f3 c24 with rfl | rfl | rfl
                                          · exact e38 rfl
                                          · rcases f3 c14 with rfl | rfl | rfl
                                            · rcases f3 c8 with rfl | rfl | rfl
                                              · exact e26 rfl
                                              · exact e29 rfl
                                              · rcases f3 c28 with rfl | rfl | rfl
                                                · exact e61 rfl
                                                · exact e56 rfl
                                                · exact e28 rfl
                                            · exact e43 rfl
                                            · exact e14 rfl
                                          · exact e54 rfl
                                    · exact e7 rfl
                                  · exact e10 rfl
                              · exact e18 rfl
                          · rcases f3 c3 with rfl | rfl | rfl
                            · exact e13 rfl
                            · exact e11 rfl
                            · rcases f3 c16 with rfl | rfl | rfl
                              · exact e45 rfl
                              · exact e36 rfl
                              · rcases f3 c2 with rfl | rfl | rfl
                                · rcases f3 c23 with rfl | rfl | rfl
                                  · exact e10 rfl
                                  · exact e37 rfl
                                  · rcases f3 c20 with rfl | rfl | rfl
                                    · exact e51 rfl
                                    · rcases f3 c17 with rfl | rfl | rfl
                                      · exact e8 rfl
                                      · exact e46 rfl
                                      · rcases f3 c5 with rfl | rfl | rfl
                                        · rcases f3 c30 with rfl | rfl | rfl
                                          · exact e19 rfl
                                          · rcases f3 c6 with rfl | rfl | rfl
                                            · exact e21 rfl
                                            · exact e22 rfl
                                            · exact e20 rfl
                                          · exact e31 rfl
                                        · exact e0 rfl
                                        · exact e17 rfl
                                    · exact e50 rfl
                                · rcases f3 c18 with rfl | rfl | rfl
                                  · exact e47 rfl
                                  · exact e9 rfl
                                  · rcases f3 c5 with rfl | rfl | rfl
                                    · rcases f3 c17 with rfl | rfl | rfl
                                      · exact e17 rfl
                                      · exact e8 rfl
                                      · rcases f3 c30 with rfl | rfl | rfl
                                        · exact e19 rfl
                                        · rcases f3 c6 with rfl | rfl | rfl
                                          · exact e21 rfl
                                          · exact e22 rfl
                                          · exact e20 rfl
                                        · exact e31 rfl
                                    · exact e0 rfl
                                    · exact e18 rfl
                                · exact e7 rfl
                          · exact e23 rfl
                      · exact e1 rfl
                  · rcases f3 c25 with rfl | rfl | rfl
                    · exact e57 rfl
                    · exact e59 rfl
                    · rcases f3 c8 with rfl | rfl | rfl
                      · rcases f3 c14 with rfl | rfl | rfl
                        · exact e26 rfl
                        · rcases f3 c3 with rfl | rfl | rfl
                          · exact e13 rfl
                          · exact e12 rfl
                          · rcases f3 c11 with rfl | rfl | rfl
                            · rcases f3 c24 with rfl | rfl | rfl
                              · exact e38 rfl
                              · exact e43 rfl
                              · rcases f3 c7 with rfl | rfl | rfl
                                · exact e23 rfl
                                · exact e24 rfl
                                · rcases f3 c22 with rfl | rfl | rfl
                                  · exact e55 rfl
                                  · rcases f3 c23 with rfl | rfl | rfl
                                    · exact e37 rfl
                                    · exact e53 rfl
                                    · rcases f3 c20 with rfl | rfl | rfl
                                      · exact e51 rfl
                                      · rcases f3 c28 with rfl | rfl | rfl
                                        · exact e28 rfl
                                        · rcases f3 c2 with rfl | rfl | rfl
                                          · rcases f3 c17 with rfl | rfl | rfl
                                            · exact e8 rfl
                                            · exact e46 rfl
                                            · rcases f3 c6 with rfl | rfl | rfl
                                              · exact e21 rfl
                                              · rcases f3 c30 with rfl | rfl | rfl
                                                · rcases f3 c5 with rfl | rfl | rfl
                                                  · exact e19 rfl
                                                  · rcases f3 c9 with rfl | rfl | rfl
                                                    · exact e31 rfl
                                                    · exact e30 rfl
                                                    · rcases f3 c0 with rfl | rfl | rfl
                                                      · exact e2 rfl
                                                      · exact e0 rfl
                                                      · exact e1 rfl
                                                  · exact e17 rfl
                                                · exact e22 rfl
                                                · exact e58 rfl
                                              · exact e20 rfl
                                          · rcases f3 c16 with rfl | rfl | rfl
                                            · exact e36 rfl
                                            · exact e7 rfl
                                            · rcases f3 c18 with rfl | rfl | rfl
                                              · exact e47 rfl
                                              · exact e9 rfl
                                              · rcases f3 c5 with rfl | rfl | rfl
                                                · rcases f3 c17 with rfl | rfl | rfl
                                                  · exact e17 rfl
                                                  · exact e8 rfl
                                                  · rcases f3 c30 with rfl | rfl | rfl
                                                    · exact e19 rfl
                                                    · rcases f3 c6 with rfl | rfl | rfl
                                                      · exact e21 rfl
                                                      · exact e22 rfl
                                                      · exact e20 rfl
                                                    · exact e58 rfl
                                                · rcases f3 c30 with rfl | rfl | rfl
                                                  · rcases f3 c9 with rfl | rfl | rfl
                                                    · exact e31 rfl
                                                    · exact e30 rfl
                                                    · rcases f3 c0 with rfl | rfl | rfl
                                                      · exact e2 rfl
                                                      · exact e0 rfl
                                                      · exact e1 rfl
                                                  · exact e19 rfl
                                                  · exact e58 rfl
                                                · exact e18 rfl
                                          · exact e10 rfl
                                        · exact e56 rfl
                                      · exact e50 rfl
                                  · exact e54 rfl
                            · rcases f3 c16 with rfl | rfl | rfl
                              · exact e45 rfl
                              · exact e36 rfl
                              · rcases f3 c2 with rfl | rfl | rfl
                                · rcases f3 c23 with rfl | rfl | rfl
                                  · exact e10 rfl
                                  · exact e37 rfl
                                  · rcases f3 c20 with rfl | rfl | rfl
                                    · exact e51 rfl
                                    · rcases f3 c17 with rfl | rfl | rfl
                                      · exact e8 rfl
                                      · exact e46 rfl
                                      · rcases f3 c6 with rfl | rfl | rfl
                                        · exact e21 rfl
                                        · rcases f3 c30 with rfl | rfl | rfl
                                          · rcases f3 c5 with rfl | rfl | rfl
                                            · exact e19 rfl
                                            · rcases f3 c9 with rfl | rfl | rfl
                                              · exact e31 rfl
                                              · exact e30 rfl
                                              · rcases f3 c0 with rfl | rfl | rfl
                                                · exact e2 rfl
                                                · exact e0 rfl
                                                · exact e1 rfl
                                            · exact e17 rfl
                                          · exact e22 rfl
                                          · exact e58 rfl
                                        · exact e20 rfl
                                    · exact e50 rfl
                                · rcases f3 c18 with rfl | rfl | rfl
                                  · exact e47 rfl
                                  · exact e9 rfl
                                  · rcases f3 c5 with rfl | rfl | rfl
                                    · rcases f3 c17 with rfl | rfl | rfl
                                      · exact e17 rfl
                                      · exact e8 rfl
                                      · rcases f3 c30 with rfl | rfl | rfl
                                        · exact e19 rfl
                                        · rcases f3 c6 with rfl | rfl | rfl
                                          · exact e21 rfl
                                          · exact e22 rfl
                                          · exact e20 rfl
                                        · exact e58 rfl
                                    · rcases f3 c30 with rfl | rfl | rfl
                                      · rcases f3 c9 with rfl | rfl | rfl
                                        · exact e31 rfl
                                        · exact e30 rfl
                                        · rcases f3 c0 with rfl | rfl | rfl
                                          · exact e2 rfl
                                          · exact e0 rfl
                                          · exact e1 rfl
                                      · exact e19 rfl
                                      · exact e58 rfl
                                    · exact e18 rfl
                                · exact e7 rfl
                            · exact e11 rfl
                        · exact e14 rfl
                      · exact e29 rfl
                      · rcases f3 c15 with rfl | rfl | rfl
                        · exact e4 rfl
                        · rcases f3 c28 with rfl | rfl | rfl
                          · exact e61 rfl
                          · rcases f3 c9 with rfl | rfl | rfl
                            · rcases f3 c30 with rfl | rfl | rfl
                              · exact e31 rfl
                              · rcases f3 c6 with rfl | rfl | rfl
                                · exact e21 rfl
                                · exact e22 rfl
                                · rcases f3 c5 with rfl | rfl | rfl
                                  · rcases f3 c17 with rfl | rfl | rfl
                                    · exact e17 rfl
                                    · rcases f3 c20 with rfl | rfl | rfl
                                      · exact e51 rfl
                                      · exact e46 rfl
                                      · rcases f3 c2 with rfl | rfl | rfl
                                        · rcases f3 c23 with rfl | rfl | rfl
                                          · exact e10 rfl
                                          · rcases f3 c22 with rfl | rfl | rfl
                                            · exact e55 rfl
                                            · exact e53 rfl
                                            · rcases f3 c24 with rfl | rfl | rfl
                                              · rcases f3 c11 with rfl | rfl | rfl
                                                · exact e38 rfl
                                                · exact e37 rfl
                                                · rcases f3 c14 with rfl | rfl | rfl
                                                  · exact e43 rfl
                                                  · rcases f3 c3 with rfl | rfl | rfl
                                                    · exact e13 rfl
                                                    · exact e12 rfl
                                                    · exact e11 rfl
                                                  · exact e14 rfl
                                              · exact e56 rfl
                                              · exact e54 rfl
                                          · exact e50 rfl
                                        · exact e8 rfl
                                        · rcases f3 c16 with rfl | rfl | rfl
                                          · exact e45 rfl
                                          · rcases f3 c18 with rfl | rfl | rfl
                                            · exact e18 rfl
                                            · rcases f3 c11 with rfl | rfl | rfl
                                              · rcases f3 c23 with rfl | rfl | rfl
                                                · exact e37 rfl
                                                · rcases f3 c24 with rfl | rfl | rfl
                                                  · exact e38 rfl
                                                  · exact e56 rfl
                                                  · rcases f3 c22 with rfl | rfl | rfl
                                                    · exact e55 rfl
                                                    · exact e53 rfl
                                                    · exact e54 rfl
                                                · exact e10 rfl
                                              · exact e36 rfl
                                              · rcases f3 c24 with rfl | rfl | rfl
                                                · rcases f3 c14 with rfl | rfl | rfl
                                                  · exact e43 rfl
                                                  · rcases f3 c3 with rfl | rfl | rfl
                                                    · exact e13 rfl
                                                    · exact e12 rfl
                                                    · exact e11 rfl
                                                  · exact e14 rfl
                                                · exact e56 rfl
                                                · exact e38 rfl
                                            · exact e9 rfl
                                          · exact e7 rfl
                                    · exact e20 rfl
                                  · exact e19 rfl
                                  · rcases f3 c0 with rfl | rfl | rfl
                                    · exact e1 rfl
                                    · rcases f3 c18 with rfl | rfl | rfl
                                      · exact e47 rfl
                                      · rcases f3 c2 with rfl | rfl | rfl
                                        · rcases f3 c17 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · rcases f3 c20 with rfl | rfl | rfl
                                            · exact e51 rfl
                                            · exact e46 rfl
                                            · rcases f3 c23 with rfl | rfl | rfl
                                              · exact e10 rfl
                                              · rcases f3 c22 with rfl | rfl | rfl
                                                · exact e55 rfl
                                                · exact e53 rfl
                                                · rcases f3 c24 with rfl | rfl | rfl
                                                  · rcases f3 c11 with rfl | rfl | rfl
                                                    · exact e38 rfl
                                                    · exact e37 rfl
                                                    · rcases f3 c14 with rfl | rfl | rfl
                                                      · exact e43 rfl
                                                      · rcases f3 c3 with rfl | rfl | rfl
                                                        · exact e13 rfl
                                                        · exact e12 rfl
                                                        · exact e11 rfl
                                                      · exact e14 rfl
                                                  · exact e56 rfl
                                                  · exact e54 rfl
                                              · exact e50 rfl
                                          · exact e17 rfl
                                        · exact e9 rfl
                                        · rcases f3 c16 with rfl | rfl | rfl
                                          · exact e45 rfl
                                          · rcases f3 c11 with rfl | rfl | rfl
                                            · rcases f3 c23 with rfl | rfl | rfl
                                              · exact e37 rfl
                                              · rcases f3 c24 with rfl | rfl | rfl
                                                · exact e38 rfl
                                                · exact e56 rfl
                                                · rcases f3 c22 with rfl | rfl | rfl
                                                  · exact e55 rfl
                                                  · exact e53 rfl
                                                  · exact e54 rfl
                                              · exact e10 rfl
                                            · exact e36 rfl
                                            · rcases f3 c24 with rfl | rfl | rfl
                                              · rcases f3 c14 with rfl | rfl | rfl
                                                · exact e43 rfl
                                                · rcases f3 c3 with rfl | rfl | rfl
                                                  · exact e13 rfl
                                                  · exact e12 rfl
                                                  · exact e11 rfl
                                                · exact e14 rfl
                                              · exact e56 rfl
                                              · exact e38 rfl
                                          · exact e7 rfl
                                      · exact e18 rfl
                                    · exact e0 rfl
                              · exact e58 rfl
                            · exact e30 rfl
                            · rcases f3 c0 with rfl | rfl | rfl
                              · exact e2 rfl
                              · rcases f3 c5 with rfl | rfl | rfl
                                · rcases f3 c30 with rfl | rfl | rfl
                                  · exact e19 rfl
                                  · rcases f3 c6 with rfl | rfl | rfl
                                    · exact e21 rfl
                                    · exact e22 rfl
                                    · rcases f3 c17 with rfl | rfl | rfl
                                      · exact e17 rfl
                                      · rcases f3 c20 with rfl | rfl | rfl
                                        · exact e51 rfl
                                        · exact e46 rfl
                                        · rcases f3 c2 with rfl | rfl | rfl
                                          · rcases f3 c23 with rfl | rfl | rfl
                                            · exact e10 rfl
                                            · rcases f3 c22 with rfl | rfl | rfl
                                              · exact e55 rfl
                                              · exact e53 rfl
                                              · rcases f3 c24 with rfl | rfl | rfl
                                                · rcases f3 c11 with rfl | rfl | rfl
                                                  · exact e38 rfl
                                                  · exact e37 rfl
                                                  · rcases f3 c14 with rfl | rfl | rfl
                                                    · exact e43 rfl
                                                    · rcases f3 c3 with rfl | rfl | rfl
                                                      · exact e13 rfl
                                                      · exact e12 rfl
                                                      · exact e11 rfl
                                                    · exact e14 rfl
                                                · exact e56 rfl
                                                · exact e54 rfl
                                            · exact e50 rfl
                                          · exact e8 rfl
                                          · rcases f3 c16 with rfl | rfl | rfl
                                            · exact e45 rfl
                                            · rcases f3 c18 with rfl | rfl | rfl
                                              · exact e18 rfl
                                              · rcases f3 c11 with rfl | rfl | rfl
                                                · rcases f3 c23 with rfl | rfl | rfl
                                                  · exact e37 rfl
                                                  · rcases f3 c24 with rfl | rfl | rfl
                                                    · exact e38 rfl
                                                    · exact e56 rfl
                                                    · rcases f3 c22 with rfl | rfl | rfl
                                                      · exact e55 rfl
                                                      · exact e53 rfl
                                                      · exact e54 rfl
                                                  · exact e10 rfl
                                                · exact e36 rfl
                                                · rcases f3 c24 with rfl | rfl | rfl
                                                  · rcases f3 c14 with rfl | rfl | rfl
                                                    · exact e43 rfl
                                                    · rcases f3 c3 with rfl | rfl | rfl
                                                      · exact e13 rfl
                                                      · exact e12 rfl
                                                      · exact e11 rfl
                                                    · exact e14 rfl
                                                  · exact e56 rfl
                                                  · exact e38 rfl
                                              · exact e9 rfl
                                            · exact e7 rfl
                                      · exact e20 rfl
                                  · exact e31 rfl
                                · exact e0 rfl
                                · rcases f3 c18 with rfl | rfl | rfl
                                  · exact e47 rfl
                                  · rcases f3 c2 with rfl | rfl | rfl
                                    · rcases f3 c17 with rfl | rfl | rfl
                                      · exact e8 rfl
                                      · rcases f3 c6 with rfl | rfl | rfl
                                        · exact e21 rfl
                                        · exact e20 rfl
                                        · rcases f3 c20 with rfl | rfl | rfl
                                          · exact e51 rfl
                                          · exact e46 rfl
                                          · rcases f3 c23 with rfl | rfl | rfl
                                            · exact e10 rfl
                                            · rcases f3 c22 with rfl | rfl | rfl
                                              · exact e55 rfl
                                              · exact e53 rfl
                                              · rcases f3 c24 with rfl | rfl | rfl
                                                · rcases f3 c11 with rfl | rfl | rfl
                                                  · exact e38 rfl
                                                  · exact e37 rfl
                                                  · rcases f3 c14 with rfl | rfl | rfl
                                                    · exact e43 rfl
                                                    · rcases f3 c3 with rfl | rfl | rfl
                                                      · exact e13 rfl
                                                      · exact e12 rfl
                                                      · exact e11 rfl
                                                    · exact e14 rfl
                                                · exact e56 rfl
                                                · exact e54 rfl
                                            · exact e50 rfl
                                      · exact e17 rfl
                                    · exact e9 rfl
                                    · rcases f3 c16 with rfl | rfl | rfl
                                      · exact e45 rfl
                                      · rcases f3 c11 with rfl | rfl | rfl
                                        · rcases f3 c23 with rfl | rfl | rfl
                                          · exact e37 rfl
                                          · rcases f3 c24 with rfl | rfl | rfl
                                            · exact e38 rfl
                                            · exact e56 rfl
                                            · rcases f3 c22 with rfl | rfl | rfl
                                              · exact e55 rfl
                                              · exact e53 rfl
                                              · exact e54 rfl
                                          · exact e10 rfl
                                        · exact e36 rfl
                                        · rcases f3 c24 with rfl | rfl | rfl
                                          · rcases f3 c14 with rfl | rfl | rfl
                                            · exact e43 rfl
                                            · rcases f3 c3 with rfl | rfl | rfl
                                              · exact e13 rfl
                                              · exact e12 rfl
                                              · exact e11 rfl
                                            · exact e14 rfl
                                          · exact e56 rfl
                                          · exact e38 rfl
                                      · exact e7 rfl
                                  · exact e18 rfl
                              · exact e1 rfl
                          · exact e28 rfl
                        · exact e27 rfl
                  · exact e35 rfl
              · exact e62 rfl
          · exact e41 rfl
      · exact e48 rfl
  · exact e3 rfl
  · rcases f3 c15 with rfl | rfl | rfl
    · exact e44 rfl
    · rcases f3 c8 with rfl | rfl | rfl
      · rcases f3 c29 with rfl | rfl | rfl
        · exact e29 rfl
        · rcases f3 c4 with rfl | rfl | rfl
          · exact e15 rfl
          · exact e16 rfl
          · rcases f3 c14 with rfl | rfl | rfl
            · exact e26 rfl
            · rcases f3 c3 with rfl | rfl | rfl
              · exact e13 rfl
              · exact e12 rfl
              · rcases f3 c27 with rfl | rfl | rfl
                · exact e60 rfl
                · exact e62 rfl
                · rcases f3 c11 with rfl | rfl | rfl
                  · rcases f3 c24 with rfl | rfl | rfl
                    · exact e38 rfl
                    · exact e43 rfl
                    · rcases f3 c7 with rfl | rfl | rfl
                      · exact e23 rfl
                      · exact e24 rfl
                      · rcases f3 c22 with rfl | rfl | rfl
                        · exact e55 rfl
                        · rcases f3 c23 with rfl | rfl | rfl
                          · exact e37 rfl
                          · exact e53 rfl
                          · rcases f3 c20 with rfl | rfl | rfl
                            · exact e51 rfl
                            · rcases f3 c28 with rfl | rfl | rfl
                              · exact e28 rfl
                              · rcases f3 c31 with rfl | rfl | rfl
                                · rcases f3 c19 with rfl | rfl | rfl
                                  · exact e49 rfl
                                  · exact e39 rfl
                                  · rcases f3 c13 with rfl | rfl | rfl
                                    · exact e42 rfl
                                    · rcases f3 c9 with rfl | rfl | rfl
                                      · exact e32 rfl
                                      · exact e30 rfl
                                      · rcases f3 c0 with rfl | rfl | rfl
                                        · exact e2 rfl
                                        · rcases f3 c2 with rfl | rfl | rfl
                                          · rcases f3 c17 with rfl | rfl | rfl
                                            · exact e8 rfl
                                            · exact e46 rfl
                                            · rcases f3 c5 with rfl | rfl | rfl
                                              · rcases f3 c30 with rfl | rfl | rfl
                                                · exact e19 rfl
                                                · rcases f3 c6 with rfl | rfl | rfl
                                                  · exact e21 rfl
                                                  · exact e22 rfl
                                                  · exact e20 rfl
                                                · exact e31 rfl
                                              · exact e0 rfl
                                              · exact e17 rfl
                                          · rcases f3 c16 with rfl | rfl | rfl
                                            · exact e36 rfl
                                            · exact e7 rfl
                                            · rcases f3 c18 with rfl | rfl | rfl
                                              · exact e47 rfl
                                              · exact e9 rfl
                                              · rcases f3 c5 with rfl | rfl | rfl
                                                · rcases f3 c17 with rfl | rfl | rfl
                                                  · exact e17 rfl
                                                  · exact e8 rfl
                                                  · rcases f3 c30 with rfl | rfl | rfl
                                                    · exact e19 rfl
                                                    · rcases f3 c6 with rfl | rfl | rfl
                                                      · exact e21 rfl
                                                      · exact e22 rfl
                                                      · exact e20 rfl
                                                    · exact e31 rfl
                                                · exact e0 rfl
                                                · exact e18 rfl
                                          · exact e10 rfl
                                        · exact e1 rfl
                                    · exact e41 rfl
                                · rcases f3 c10 with rfl | rfl | rfl
                                  · exact e34 rfl
                                  · exact e35 rfl
                                  · rcases f3 c25 with rfl | rfl | rfl
                                    · exact e57 rfl
                                    · exact e59 rfl
                                    · rcases f3 c2 with rfl | rfl | rfl
                                      · rcases f3 c17 with rfl | rfl | rfl
                                        · exact e8 rfl
                                        · exact e46 rfl
                                        · rcases f3 c6 with rfl | rfl | rfl
                                          · exact e21 rfl
                                          · rcases f3 c30 with rfl | rfl | rfl
                                            · rcases f3 c5 with rfl | rfl | rfl
                                              · exact e19 rfl
                                              · rcases f3 c9 with rfl | rfl | rfl
                                                · exact e31 rfl
                                                · exact e32 rfl
                                                · rcases f3 c0 with rfl | rfl | rfl
                                                  · exact e2 rfl
                                                  · exact e0 rfl
                                                  · exact e1 rfl
                                              · exact e17 rfl
                                            · exact e22 rfl
                                            · exact e58 rfl
                                          · exact e20 rfl
                                      · rcases f3 c16 with rfl | rfl | rfl
                                        · exact e36 rfl
                                        · exact e7 rfl
                                        · rcases f3 c18 with rfl | rfl | rfl
                                          · exact e47 rfl
                                          · exact e9 rfl
                                          · rcases f3 c5 with rfl | rfl | rfl
                                            · rcases f3 c17 with rfl | rfl | rfl
                                              · exact e17 rfl
                                              · exact e8 rfl
                                              · rcases f3 c30 with rfl | rfl | rfl
                                                · exact e19 rfl
                                                · rcases f3 c6 with rfl | rfl | rfl
                                                  · exact e21 rfl
                                                  · exact e22 rfl
                                                  · exact e20 rfl
                                                · exact e58 rfl
                                            · rcases f3 c30 with rfl | rfl | rfl
                                              · rcases f3 c9 with rfl | rfl | rfl
                                                · exact e31 rfl
                                                · exact e32 rfl
                                                · rcases f3 c0 with rfl | rfl | rfl
                                                  · exact e2 rfl
                                                  · exact e0 rfl
                                                  · exact e1 rfl
                                              · exact e19 rfl
                                              · exact e58 rfl
                                            · exact e18 rfl
                                      · exact e10 rfl
                                · exact e25 rfl
                              · exact e56 rfl
                            · exact e50 rfl
                        · exact e54 rfl
                  · rcases f3 c16 with rfl | rfl | rfl
                    · exact e45 rfl
                    · exact e36 rfl
                    · rcases f3 c2 with rfl | rfl | rfl
                      · rcases f3 c23 with rfl | rfl | rfl
                        · exact e10 rfl
                        · exact e37 rfl
                        · rcases f3 c20 with rfl | rfl | rfl
                          · exact e51 rfl
                          · rcases f3 c17 with rfl | rfl | rfl
                            · exact e8 rfl
                            · exact e46 rfl
                            · rcases f3 c6 with rfl | rfl | rfl
                              · exact e21 rfl
                              · rcases f3 c22 with rfl | rfl | rfl
                                · exact e55 rfl
                                · rcases f3 c5 with rfl | rfl | rfl
                                  · rcases f3 c30 with rfl | rfl | rfl
                                    · exact e19 rfl
                                    · exact e22 rfl
                                    · rcases f3 c25 with rfl | rfl | rfl
                                      · exact e57 rfl
                                      · rcases f3 c31 with rfl | rfl | rfl
                                        · rcases f3 c9 with rfl | rfl | rfl
                                          · exact e32 rfl
                                          · rcases f3 c19 with rfl | rfl | rfl
                                            · exact e49 rfl
                                            · exact e39 rfl
                                            · rcases f3 c13 with rfl | rfl | rfl
                                              · exact e42 rfl
                                              · exact e30 rfl
                                              · exact e41 rfl
                                          · exact e31 rfl
                                        · exact e59 rfl
                                        · rcases f3 c19 with rfl | rfl | rfl
                                          · rcases f3 c21 with rfl | rfl | rfl
                                            · exact e48 rfl
                                            · rcases f3 c10 with rfl | rfl | rfl
                                              · exact e34 rfl
                                              · exact e33 rfl
                                              · exact e35 rfl
                                            · exact e5 rfl
                                          · exact e39 rfl
                                          · exact e49 rfl
                                      · exact e58 rfl
                                  · rcases f3 c0 with rfl | rfl | rfl
                                    · exact e2 rfl
                                    · exact e0 rfl
                                    · rcases f3 c18 with rfl | rfl | rfl
                                      · exact e9 rfl
                                      · exact e18 rfl
                                      · rcases f3 c9 with rfl | rfl | rfl
                                        · rcases f3 c30 with rfl | rfl | rfl
                                          · exact e31 rfl
                                          · exact e19 rfl
                                          · rcases f3 c25 with rfl | rfl | rfl
                                            · exact e57 rfl
                                            · rcases f3 c31 with rfl | rfl | rfl
                                              · exact e32 rfl
                                              · exact e59 rfl
                                              · rcases f3 c19 with rfl | rfl | rfl
                                                · rcases f3 c21 with rfl | rfl | rfl
                                                  · exact e48 rfl
                                                  · rcases f3 c10 with rfl | rfl | rfl
                                                    · exact e34 rfl
                                                    · exact e33 rfl
                                                    · exact e35 rfl
                                                  · exact e5 rfl
                                                · exact e39 rfl
                                                · exact e49 rfl
                                            · exact e58 rfl
                                        · rcases f3 c13 with rfl | rfl | rfl
                                          · exact e42 rfl
                                          · exact e30 rfl
                                          · rcases f3 c19 with rfl | rfl | rfl
                                            · rcases f3 c31 with rfl | rfl | rfl
                                              · exact e49 rfl
                                              · exact e32 rfl
                                              · rcases f3 c21 with rfl | rfl | rfl
                                                · exact e48 rfl
                                                · rcases f3 c10 with rfl | rfl | rfl
                                                  · exact e34 rfl
                                                  · exact e33 rfl
                                                  · exact e35 rfl
                                                · exact e5 rfl
                                            · exact e39 rfl
                                            · exact e41 rfl
                                        · exact e1 rfl
                                  · exact e17 rfl
                                · exact e53 rfl
                              · exact e20 rfl
                          · exact e50 rfl
                      · rcases f3 c18 with rfl | rfl | rfl
                        · exact e47 rfl
                        · exact e9 rfl
                        · rcases f3 c5 with rfl | rfl | rfl
                          · rcases f3 c17 with rfl | rfl | rfl
                            · exact e17 rfl
                            · exact e8 rfl
                            · rcases f3 c6 with rfl | rfl | rfl
                              · exact e21 rfl
                              · rcases f3 c30 with rfl | rfl | rfl
                                · exact e19 rfl
                                · exact e22 rfl
                                · rcases f3 c20 with rfl | rfl | rfl
                                  · exact e51 rfl
                                  · rcases f3 c25 with rfl | rfl | rfl
                                    · exact e57 rfl
                                    · rcases f3 c31 with rfl | rfl | rfl
                                      · rcases f3 c9 with rfl | rfl | rfl
                                        · exact e32 rfl
                                        · rcases f3 c19 with rfl | rfl | rfl
                                          · exact e49 rfl
                                          · exact e39 rfl
                                          · rcases f3 c13 with rfl | rfl | rfl
                                            · exact e42 rfl
                                            · exact e30 rfl
                                            · exact e41 rfl
                                        · exact e31 rfl
                                      · exact e59 rfl
                                      · rcases f3 c19 with rfl | rfl | rfl
                                        · rcases f3 c21 with rfl | rfl | rfl
                                          · exact e48 rfl
                                          · rcases f3 c10 with rfl | rfl | rfl
                                            · exact e34 rfl
                                            · exact e33 rfl
                                            · exact e35 rfl
                                          · exact e5 rfl
                                        · exact e39 rfl
                                        · exact e49 rfl
                                    · exact e58 rfl
                                  · exact e46 rfl
                              · exact e20 rfl
                          · rcases f3 c0 with rfl | rfl | rfl
                            · exact e2 rfl
                            · exact e0 rfl
                            · rcases f3 c9 with rfl | rfl | rfl
                              · rcases f3 c30 with rfl | rfl | rfl
                                · exact e31 rfl
                                · exact e19 rfl
                                · rcases f3 c6 with rfl | rfl | rfl
                                  · exact e21 rfl
                                  · rcases f3 c25 with rfl | rfl | rfl
                                    · exact e57 rfl
                                    · rcases f3 c31 with rfl | rfl | rfl
                                      · exact e32 rfl
                                      · exact e59 rfl
                                      · rcases f3 c19 with rfl | rfl | rfl
                                        · rcases f3 c21 with rfl | rfl | rfl
                                          · exact e48 rfl
                                          · rcases f3 c10 with rfl | rfl | rfl
                                            · exact e34 rfl
                                            · exact e33 rfl
                                            · exact e35 rfl
                                          · exact e5 rfl
                                        · exact e39 rfl
                                        · exact e49 rfl
                                    · exact e58 rfl
                                  · exact e22 rfl
                              · rcases f3 c13 with rfl | rfl | rfl
                                · exact e42 rfl
                                · exact e30 rfl
                                · rcases f3 c19 with rfl | rfl | rfl
                                  · rcases f3 c31 with rfl | rfl | rfl
                                    · exact e49 rfl
                                    · exact e32 rfl
                                    · rcases f3 c21 with rfl | rfl | rfl
                                      · exact e48 rfl
                                      · rcases f3 c10 with rfl | rfl | rfl
                                        · exact e34 rfl
                                        · exact e33 rfl
                                        · exact e35 rfl
                                      · exact e5 rfl
                                  · exact e39 rfl
                                  · exact e41 rfl
                              · exact e1 rfl
                          · exact e18 rfl
                      · exact e7 rfl
                  · exact e11 rfl
            · exact e14 rfl
        · exact e6 rfl
      · exact e27 rfl
      · rcases f3 c28 with rfl | rfl | rfl
        · exact e61 rfl
        · rcases f3 c14 with rfl | rfl | rfl
          · rcases f3 c24 with rfl | rfl | rfl
            · exact e43 rfl
            · exact e56 rfl
            · rcases f3 c22 with rfl | rfl | rfl
              · exact e55 rfl
              · rcases f3 c11 with rfl | rfl | rfl
                · rcases f3 c23 with rfl | rfl | rfl
                  · exact e37 rfl
                  · exact e53 rfl
                  · rcases f3 c7 with rfl | rfl | rfl
                    · exact e23 rfl
                    · exact e24 rfl
                    · rcases f3 c20 with rfl | rfl | rfl
                      · exact e51 rfl
                      · rcases f3 c31 with rfl | rfl | rfl
                        · rcases f3 c19 with rfl | rfl | rfl
                          · exact e49 rfl
                          · exact e39 rfl
                          · rcases f3 c13 with rfl | rfl | rfl
                            · exact e42 rfl
                            · rcases f3 c9 with rfl | rfl | rfl
                              · exact e32 rfl
                              · exact e30 rfl
                              · rcases f3 c0 with rfl | rfl | rfl
                                · exact e2 rfl
                                · rcases f3 c2 with rfl | rfl | rfl
                                  · rcases f3 c17 with rfl | rfl | rfl
                                    · exact e8 rfl
                                    · exact e46 rfl
                                    · rcases f3 c5 with rfl | rfl | rfl
                                      · rcases f3 c30 with rfl | rfl | rfl
                                        · exact e19 rfl
                                        · rcases f3 c6 with rfl | rfl | rfl
                                          · exact e21 rfl
                                          · exact e22 rfl
                                          · exact e20 rfl
                                        · exact e31 rfl
                                      · exact e0 rfl
                                      · exact e17 rfl
                                  · rcases f3 c16 with rfl | rfl | rfl
                                    · exact e36 rfl
                                    · exact e7 rfl
                                    · rcases f3 c18 with rfl | rfl | rfl
                                      · exact e47 rfl
                                      · exact e9 rfl
                                      · rcases f3 c5 with rfl | rfl | rfl
                                        · rcases f3 c17 with rfl | rfl | rfl
                                          · exact e17 rfl
                                          · exact e8 rfl
                                          · rcases f3 c30 with rfl | rfl | rfl
                                            · exact e19 rfl
                                            · rcases f3 c6 with rfl | rfl | rfl
                                              · exact e21 rfl
                                              · exact e22 rfl
                                              · exact e20 rfl
                                            · exact e31 rfl
                                        · exact e0 rfl
                                        · exact e18 rfl
                                  · exact e10 rfl
                                · exact e1 rfl
                            · exact e41 rfl
                        · rcases f3 c10 with rfl | rfl | rfl
                          · exact e34 rfl
                          · exact e35 rfl
                          · rcases f3 c25 with rfl | rfl | rfl
                            · exact e57 rfl
                            · exact e59 rfl
                            · rcases f3 c2 with rfl | rfl | rfl
                              · rcases f3 c17 with rfl | rfl | rfl
                                · exact e8 rfl
                                · exact e46 rfl
                                · rcases f3 c6 with rfl | rfl | rfl
                                  · exact e21 rfl
                                  · rcases f3 c30 with rfl | rfl | rfl
                                    · rcases f3 c5 with rfl | rfl | rfl
                                      · exact e19 rfl
                                      · rcases f3 c9 with rfl | rfl | rfl
                                        · exact e31 rfl
                                        · exact e32 rfl
                                        · rcases f3 c0 with rfl | rfl | rfl
                                          · exact e2 rfl
                                          · exact e0 rfl
                                          · exact e1 rfl
                                      · exact e17 rfl
                                    · exact e22 rfl
                                    · exact e58 rfl
                                  · exact e20 rfl
                              · rcases f3 c16 with rfl | rfl | rfl
                                · exact e36 rfl
                                · exact e7 rfl
                                · rcases f3 c18 with rfl | rfl | rfl
                                  · exact e47 rfl
                                  · exact e9 rfl
                                  · rcases f3 c5 with rfl | rfl | rfl
                                    · rcases f3 c17 with rfl | rfl | rfl
                                      · exact e17 rfl
                                      · exact e8 rfl
                                      · rcases f3 c30 with rfl | rfl | rfl
                                        · exact e19 rfl
                                        · rcases f3 c6 with rfl | rfl | rfl
                                          · exact e21 rfl
                                          · exact e22 rfl
                                          · exact e20 rfl
                                        · exact e58 rfl
                                    · rcases f3 c30 with rfl | rfl | rfl
                                      · rcases f3 c9 with rfl | rfl | rfl
                                        · exact e31 rfl
                                        · exact e32 rfl
                                        · rcases f3 c0 with rfl | rfl | rfl
                                          · exact e2 rfl
                                          · exact e0 rfl
                                          · exact e1 rfl
                                      · exact e19 rfl
                                      · exact e58 rfl
                                    · exact e18 rfl
                              · exact e10 rfl
                        · exact e25 rfl
                      · exact e50 rfl
                · rcases f3 c3 with rfl | rfl | rfl
                  · exact e12 rfl
                  · exact e11 rfl
                  · rcases f3 c16 with rfl | rfl | rfl
                    · exact e45 rfl
                    · exact e36 rfl
                    · rcases f3 c2 with rfl | rfl | rfl
                      · rcases f3 c23 with rfl | rfl | rfl
                        · exact e10 rfl
                        · exact e37 rfl
                        · rcases f3 c20 with rfl | rfl | rfl
                          · exact e51 rfl
                          · rcases f3 c17 with rfl | rfl | rfl
                            · exact e8 rfl
                            · exact e46 rfl
                            · rcases f3 c6 with rfl | rfl | rfl
                              · exact e21 rfl
                              · rcases f3 c5 with rfl | rfl | rfl
                                · rcases f3 c30 with rfl | rfl | rfl
                                  · exact e19 rfl
                                  · exact e22 rfl
                                  · rcases f3 c25 with rfl | rfl | rfl
                                    · exact e57 rfl
                                    · rcases f3 c31 with rfl | rfl | rfl
                                      · rcases f3 c9 with rfl | rfl | rfl
                                        · exact e32 rfl
                                        · rcases f3 c19 with rfl | rfl | rfl
                                          · exact e49 rfl
                                          · exact e39 rfl
                                          · rcases f3 c13 with rfl | rfl | rfl
                                            · exact e42 rfl
                                            · exact e30 rfl
                                            · exact e41 rfl
                                        · exact e31 rfl
                                      · exact e59 rfl
                                      · rcases f3 c19 with rfl | rfl | rfl
                                        · rcases f3 c21 with rfl | rfl | rfl
                                          · exact e48 rfl
                                          · rcases f3 c10 with rfl | rfl | rfl
                                            · exact e34 rfl
                                            · exact e33 rfl
                                            · exact e35 rfl
                                          · exact e5 rfl
                                        · exact e39 rfl
                                        · exact e49 rfl
                                    · exact e58 rfl
                                · rcases f3 c0 with rfl | rfl | rfl
                                  · exact e2 rfl
                                  · exact e0 rfl
                                  · rcases f3 c18 with rfl | rfl | rfl
                                    · exact e9 rfl
                                    · exact e18 rfl
                                    · rcases f3 c9 with rfl | rfl | rfl
                                      · rcases f3 c30 with rfl | rfl | rfl
                                        · exact e31 rfl
                                        · exact e19 rfl
                                        · rcases f3 c25 with rfl | rfl | rfl
                                          · exact e57 rfl
                                          · rcases f3 c31 with rfl | rfl | rfl
                                            · exact e32 rfl
                                            · exact e59 rfl
                                            · rcases f3 c19 with rfl | rfl | rfl
                                              · rcases f3 c21 with rfl | rfl | rfl
                                                · exact e48 rfl
                                                · rcases f3 c10 with rfl | rfl | rfl
                                                  · exact e34 rfl
                                                  · exact e33 rfl
                                                  · exact e35 rfl
                                                · exact e5 rfl
                                              · exact e39 rfl
                                              · exact e49 rfl
                                          · exact e58 rfl
                                      · rcases f3 c13 with rfl | rfl | rfl
                                        · exact e42 rfl
                                        · exact e30 rfl
                                        · rcases f3 c19 with rfl | rfl | rfl
                                          · rcases f3 c31 with rfl | rfl | rfl
                                            · exact e49 rfl
                                            · exact e32 rfl
                                            · rcases f3 c21 with rfl | rfl | rfl
                                              · exact e48 rfl
                                              · rcases f3 c10 with rfl | rfl | rfl
                                                · exact e34 rfl
                                                · exact e33 rfl
                                                · exact e35 rfl
                                              · exact e5 rfl
                                          · exact e39 rfl
                                          · exact e41 rfl
                                      · exact e1 rfl
                                · exact e17 rfl
                              · exact e20 rfl
                          · exact e50 rfl
                      · rcases f3 c18 with rfl | rfl | rfl
                        · exact e47 rfl
                        · exact e9 rfl
                        · rcases f3 c5 with rfl | rfl | rfl
                          · rcases f3 c17 with rfl | rfl | rfl
                            · exact e17 rfl
                            · exact e8 rfl
                            · rcases f3 c6 with rfl | rfl | rfl
                              · exact e21 rfl
                              · rcases f3 c30 with rfl | rfl | rfl
                                · exact e19 rfl
                                · exact e22 rfl
                                · rcases f3 c20 with rfl | rfl | rfl
                                  · exact e51 rfl
                                  · rcases f3 c25 with rfl | rfl | rfl
                                    · exact e57 rfl
                                    · rcases f3 c31 with rfl | rfl | rfl
                                      · rcases f3 c9 with rfl | rfl | rfl
                                        · exact e32 rfl
                                        · rcases f3 c19 with rfl | rfl | rfl
                                          · exact e49 rfl
                                          · exact e39 rfl
                                          · rcases f3 c13 with rfl | rfl | rfl
                                            · exact e42 rfl
                                            · exact e30 rfl
                                            · exact e41 rfl
                                        · exact e31 rfl
                                      · exact e59 rfl
                                      · rcases f3 c19 with rfl | rfl | rfl
                                        · rcases f3 c21 with rfl | rfl | rfl
                                          · exact e48 rfl
                                          · rcases f3 c10 with rfl | rfl | rfl
                                            · exact e34 rfl
                                            · exact e33 rfl
                                            · exact e35 rfl
                                          · exact e5 rfl
                                        · exact e39 rfl
                                        · exact e49 rfl
                                    · exact e58 rfl
                                  · exact e46 rfl
                              · exact e20 rfl
                          · rcases f3 c0 with rfl | rfl | rfl
                            · exact e2 rfl
                            · exact e0 rfl
                            · rcases f3 c9 with rfl | rfl | rfl
                              · rcases f3 c30 with rfl | rfl | rfl
                                · exact e31 rfl
                                · exact e19 rfl
                                · rcases f3 c6 with rfl | rfl | rfl
                                  · exact e21 rfl
                                  · rcases f3 c25 with rfl | rfl | rfl
                                    · exact e57 rfl
                                    · rcases f3 c31 with rfl | rfl | rfl
                                      · exact e32 rfl
                                      · exact e59 rfl
                                      · rcases f3 c19 with rfl | rfl | rfl
                                        · rcases f3 c21 with rfl | rfl | rfl
                                          · exact e48 rfl
                                          · rcases f3 c10 with rfl | rfl | rfl
                                            · exact e34 rfl
                                            · exact e33 rfl
                                            · exact e35 rfl
                                          · exact e5 rfl
                                        · exact e39 rfl
                                        · exact e49 rfl
                                    · exact e58 rfl
                                  · exact e22 rfl
                              · rcases f3 c13 with rfl | rfl | rfl
                                · exact e42 rfl
                                · exact e30 rfl
                                · rcases f3 c19 with rfl | rfl | rfl
                                  · rcases f3 c31 with rfl | rfl | rfl
                                    · exact e49 rfl
                                    · exact e32 rfl
                                    · rcases f3 c21 with rfl | rfl | rfl
                                      · exact e48 rfl
                                      · rcases f3 c10 with rfl | rfl | rfl
                                        · exact e34 rfl
                                        · exact e33 rfl
                                        · exact e35 rfl
                                      · exact e5 rfl
                                  · exact e39 rfl
                                  · exact e41 rfl
                              · exact e1 rfl
                          · exact e18 rfl
                      · exact e7 rfl
                · exact e38 rfl
              · exact e54 rfl
          · rcases f3 c3 with rfl | rfl | rfl
            · exact e13 rfl
            · exact e12 rfl
            · rcases f3 c4 with rfl | rfl | rfl
              · exact e15 rfl
              · exact e14 rfl
              · rcases f3 c11 with rfl | rfl | rfl
                · rcases f3 c24 with rfl | rfl | rfl
                  · exact e38 rfl
                  · exact e43 rfl
                  · rcases f3 c7 with rfl | rfl | rfl
                    · exact e23 rfl
                    · exact e24 rfl
                    · rcases f3 c22 with rfl | rfl | rfl
                      · exact e55 rfl
                      · rcases f3 c23 with rfl | rfl | rfl
                        · exact e37 rfl
                        · exact e53 rfl
                        · rcases f3 c20 with rfl | rfl | rfl
                          · exact e51 rfl
                          · rcases f3 c31 with rfl | rfl | rfl
                            · rcases f3 c19 with rfl | rfl | rfl
                              · exact e49 rfl
                              · exact e39 rfl
                              · rcases f3 c13 with rfl | rfl | rfl
                                · exact e42 rfl
                                · rcases f3 c9 with rfl | rfl | rfl
                                  · exact e32 rfl
                                  · exact e30 rfl
                                  · rcases f3 c0 with rfl | rfl | rfl
                                    · exact e2 rfl
                                    · rcases f3 c2 with rfl | rfl | rfl
                                      · rcases f3 c17 with rfl | rfl | rfl
                                        · exact e8 rfl
                                        · exact e46 rfl
                                        · rcases f3 c5 with rfl | rfl | rfl
                                          · rcases f3 c30 with rfl | rfl | rfl
                                            · exact e19 rfl
                                            · rcases f3 c6 with rfl | rfl | rfl
                                              · exact e21 rfl
                                              · exact e22 rfl
                                              · exact e20 rfl
                                            · exact e31 rfl
                                          · exact e0 rfl
                                          · exact e17 rfl
                                      · rcases f3 c16 with rfl | rfl | rfl
                                        · exact e36 rfl
                                        · exact e7 rfl
                                        · rcases f3 c18 with rfl | rfl | rfl
                                          · exact e47 rfl
                                          · exact e9 rfl
                                          · rcases f3 c5 with rfl | rfl | rfl
                                            · rcases f3 c17 with rfl | rfl | rfl
                                              · exact e17 rfl
                                              · exact e8 rfl
                                              · rcases f3 c30 with rfl | rfl | rfl
                                                · exact e19 rfl
                                                · rcases f3 c6 with rfl | rfl | rfl
                                                  · exact e21 rfl
                                                  · exact e22 rfl
                                                  · exact e20 rfl
                                                · exact e31 rfl
                                            · exact e0 rfl
                                            · exact e18 rfl
                                      · exact e10 rfl
                                    · exact e1 rfl
                                · exact e41 rfl
                            · rcases f3 c10 with rfl | rfl | rfl
                              · exact e34 rfl
                              · exact e35 rfl
                              · rcases f3 c25 with rfl | rfl | rfl
                                · exact e57 rfl
                                · exact e59 rfl
                                · rcases f3 c2 with rfl | rfl | rfl
                                  · rcases f3 c17 with rfl | rfl | rfl
                                    · exact e8 rfl
                                    · exact e46 rfl
                                    · rcases f3 c6 with rfl | rfl | rfl
                                      · exact e21 rfl
                                      · rcases f3 c30 with rfl | rfl | rfl
                                        · rcases f3 c5 with rfl | rfl | rfl
                                          · exact e19 rfl
                                          · rcases f3 c9 with rfl | rfl | rfl
                                            · exact e31 rfl
                                            · exact e32 rfl
                                            · rcases f3 c0 with rfl | rfl | rfl
                                              · exact e2 rfl
                                              · exact e0 rfl
                                              · exact e1 rfl
                                          · exact e17 rfl
                                        · exact e22 rfl
                                        · exact e58 rfl
                                      · exact e20 rfl
                                  · rcases f3 c16 with rfl | rfl | rfl
                                    · exact e36 rfl
                                    · exact e7 rfl
                                    · rcases f3 c18 with rfl | rfl | rfl
                                      · exact e47 rfl
                                      · exact e9 rfl
                                      · rcases f3 c5 with rfl | rfl | rfl
                                        · rcases f3 c17 with rfl | rfl | rfl
                                          · exact e17 rfl
                                          · exact e8 rfl
                                          · rcases f3 c30 with rfl | rfl | rfl
                                            · exact e19 rfl
                                            · rcases f3 c6 with rfl | rfl | rfl
                                              · exact e21 rfl
                                              · exact e22 rfl
                                              · exact e20 rfl
                                            · exact e58 rfl
                                        · rcases f3 c30 with rfl | rfl | rfl
                                          · rcases f3 c9 with rfl | rfl | rfl
                                            · exact e31 rfl
                                            · exact e32 rfl
                                            · rcases f3 c0 with rfl | rfl | rfl
                                              · exact e2 rfl
                                              · exact e0 rfl
                                              · exact e1 rfl
                                          · exact e19 rfl
                                          · exact e58 rfl
                                        · exact e18 rfl
                                  · exact e10 rfl
                            · exact e25 rfl
                          · exact e50 rfl
                      · exact e54 rfl
                · rcases f3 c16 with rfl | rfl | rfl
                  · exact e45 rfl
                  · exact e36 rfl
                  · rcases f3 c2 with rfl | rfl | rfl
                    · rcases f3 c23 with rfl | rfl | rfl
                      · exact e10 rfl
                      · exact e37 rfl
                      · rcases f3 c20 with rfl | rfl | rfl
                        · exact e51 rfl
                        · rcases f3 c17 with rfl | rfl | rfl
                          · exact e8 rfl
                          · exact e46 rfl
                          · rcases f3 c6 with rfl | rfl | rfl
                            · exact e21 rfl
                            · rcases f3 c22 with rfl | rfl | rfl
                              · exact e55 rfl
                              · rcases f3 c5 with rfl | rfl | rfl
                                · rcases f3 c30 with rfl | rfl | rfl
                                  · exact e19 rfl
                                  · exact e22 rfl
                                  · rcases f3 c25 with rfl | rfl | rfl
                                    · exact e57 rfl
                                    · rcases f3 c31 with rfl | rfl | rfl
                                      · rcases f3 c9 with rfl | rfl | rfl
                                        · exact e32 rfl
                                        · rcases f3 c19 with rfl | rfl | rfl
                                          · exact e49 rfl
                                          · exact e39 rfl
                                          · rcases f3 c13 with rfl | rfl | rfl
                                            · exact e42 rfl
                                            · exact e30 rfl
                                            · exact e41 rfl
                                        · exact e31 rfl
                                      · exact e59 rfl
                                      · rcases f3 c19 with rfl | rfl | rfl
                                        · rcases f3 c21 with rfl | rfl | rfl
                                          · exact e48 rfl
                                          · rcases f3 c10 with rfl | rfl | rfl
                                            · exact e34 rfl
                                            · exact e33 rfl
                                            · exact e35 rfl
                                          · exact e5 rfl
                                        · exact e39 rfl
                                        · exact e49 rfl
                                    · exact e58 rfl
                                · rcases f3 c0 with rfl | rfl | rfl
                                  · exact e2 rfl
                                  · exact e0 rfl
                                  · rcases f3 c18 with rfl | rfl | rfl
                                    · exact e9 rfl
                                    · exact e18 rfl
                                    · rcases f3 c9 with rfl | rfl | rfl
                                      · rcases f3 c30 with rfl | rfl | rfl
                                        · exact e31 rfl
                                        · exact e19 rfl
                                        · rcases f3 c25 with rfl | rfl | rfl
                                          · exact e57 rfl
                                          · rcases f3 c31 with rfl | rfl | rfl
                                            · exact e32 rfl
                                            · exact e59 rfl
                                            · rcases f3 c19 with rfl | rfl | rfl
                                              · rcases f3 c21 with rfl | rfl | rfl
                                                · exact e48 rfl
                                                · rcases f3 c10 with rfl | rfl | rfl
                                                  · exact e34 rfl
                                                  · exact e33 rfl
                                                  · exact e35 rfl
                                                · exact e5 rfl
                                              · exact e39 rfl
                                              · exact e49 rfl
                                          · exact e58 rfl
                                      · rcases f3 c13 with rfl | rfl | rfl
                                        · exact e42 rfl
                                        · exact e30 rfl
                                        · rcases f3 c19 with rfl | rfl | rfl
                                          · rcases f3 c31 with rfl | rfl | rfl
                                            · exact e49 rfl
                                            · exact e32 rfl
                                            · rcases f3 c21 with rfl | rfl | rfl
                                              · exact e48 rfl
                                              · rcases f3 c10 with rfl | rfl | rfl
                                                · exact e34 rfl
                                                · exact e33 rfl
                                                · exact e35 rfl
                                              · exact e5 rfl
                                          · exact e39 rfl
                                          · exact e41 rfl
                                      · exact e1 rfl
                                · exact e17 rfl
                              · exact e53 rfl
                            · exact e20 rfl
                        · exact e50 rfl
                    · rcases f3 c18 with rfl | rfl | rfl
                      · exact e47 rfl
                      · exact e9 rfl
                      · rcases f3 c5 with rfl | rfl | rfl
                        · rcases f3 c17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · exact e8 rfl
                          · rcases f3 c6 with rfl | rfl | rfl
                            · exact e21 rfl
                            · rcases f3 c30 with rfl | rfl | rfl
                              · exact e19 rfl
                              · exact e22 rfl
                              · rcases f3 c20 with rfl | rfl | rfl
                                · exact e51 rfl
                                · rcases f3 c25 with rfl | rfl | rfl
                                  · exact e57 rfl
                                  · rcases f3 c31 with rfl | rfl | rfl
                                    · rcases f3 c9 with rfl | rfl | rfl
                                      · exact e32 rfl
                                      · rcases f3 c19 with rfl | rfl | rfl
                                        · exact e49 rfl
                                        · exact e39 rfl
                                        · rcases f3 c13 with rfl | rfl | rfl
                                          · exact e42 rfl
                                          · exact e30 rfl
                                          · exact e41 rfl
                                      · exact e31 rfl
                                    · exact e59 rfl
                                    · rcases f3 c19 with rfl | rfl | rfl
                                      · rcases f3 c21 with rfl | rfl | rfl
                                        · exact e48 rfl
                                        · rcases f3 c10 with rfl | rfl | rfl
                                          · exact e34 rfl
                                          · exact e33 rfl
                                          · exact e35 rfl
                                        · exact e5 rfl
                                      · exact e39 rfl
                                      · exact e49 rfl
                                  · exact e58 rfl
                                · exact e46 rfl
                            · exact e20 rfl
                        · rcases f3 c0 with rfl | rfl | rfl
                          · exact e2 rfl
                          · exact e0 rfl
                          · rcases f3 c9 with rfl | rfl | rfl
                            · rcases f3 c30 with rfl | rfl | rfl
                              · exact e31 rfl
                              · exact e19 rfl
                              · rcases f3 c6 with rfl | rfl | rfl
                                · exact e21 rfl
                                · rcases f3 c25 with rfl | rfl | rfl
                                  · exact e57 rfl
                                  · rcases f3 c31 with rfl | rfl | rfl
                                    · exact e32 rfl
                                    · exact e59 rfl
                                    · rcases f3 c19 with rfl | rfl | rfl
                                      · rcases f3 c21 with rfl | rfl | rfl
                                        · exact e48 rfl
                                        · rcases f3 c10 with rfl | rfl | rfl
                                          · exact e34 rfl
                                          · exact e33 rfl
                                          · exact e35 rfl
                                        · exact e5 rfl
                                      · exact e39 rfl
                                      · exact e49 rfl
                                  · exact e58 rfl
                                · exact e22 rfl
                            · rcases f3 c13 with rfl | rfl | rfl
                              · exact e42 rfl
                              · exact e30 rfl
                              · rcases f3 c19 with rfl | rfl | rfl
                                · rcases f3 c31 with rfl | rfl | rfl
                                  · exact e49 rfl
                                  · exact e32 rfl
                                  · rcases f3 c21 with rfl | rfl | rfl
                                    · exact e48 rfl
                                    · rcases f3 c10 with rfl | rfl | rfl
                                      · exact e34 rfl
                                      · exact e33 rfl
                                      · exact e35 rfl
                                    · exact e5 rfl
                                · exact e39 rfl
                                · exact e41 rfl
                            · exact e1 rfl
                        · exact e18 rfl
                    · exact e7 rfl
                · exact e11 rfl
          · exact e26 rfl
        · exact e28 rfl
    · exact e4 rfl

end PEqualNP.Outside.L_lib_27383_aux

theorem PEqualNP.Outside.L_lib_27383 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 9), (0, 26), (1, 12), (1, 15), (1, 21), (1, 29), (2, 16), (2, 17), (2, 18), (2, 23), (3, 11), (3, 14), (3, 26), (4, 14), (4, 26), (4, 29), (5, 17), (5, 18), (5, 30), (6, 17), (6, 26), (6, 30), (7, 11), (7, 12), (7, 31), (8, 14), (8, 15), (8, 28), (8, 29), (9, 13), (9, 30), (9, 31), (10, 21), (10, 26), (10, 31), (11, 16), (11, 23), (11, 24), (12, 19), (12, 26), (13, 19), (13, 26), (14, 24), (15, 26), (16, 26), (17, 20), (18, 26), (19, 21), (19, 31), (20, 23), (20, 26), (21, 27), (22, 23), (22, 24), (22, 26), (24, 28), (25, 26), (25, 30), (25, 31), (26, 27), (26, 28), (27, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  obtain ⟨σ, hσ0, hσ1⟩ := PEqualNP.Outside.L_lib_27383_aux.perm3 (col 26) (col 12) (h (12, 26) (by simp)).symm
  exact PEqualNP.Outside.L_lib_27383_aux.core (fun n => σ (col n))
    (fun e he heq => h e he (σ.injective heq)) hσ0 hσ1
