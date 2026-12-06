import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Generalize
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27374 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 10), (0, 24), (1, 21), (1, 23), (1, 24), (1, 26), (2, 13), (2, 14), (2, 22), (2, 27), (3, 10), (3, 12), (3, 15), (3, 30), (4, 7), (4, 24), (4, 27), (5, 7), (5, 13), (5, 27), (6, 7), (6, 13), (6, 15), (6, 27), (6, 30), (7, 25), (7, 29), (8, 23), (8, 24), (8, 27), (9, 11), (9, 13), (9, 14), (9, 15), (9, 18), (9, 22), (9, 28), (10, 18), (10, 27), (11, 14), (11, 16), (11, 22), (11, 27), (12, 17), (12, 27), (14, 25), (15, 18), (16, 20), (16, 21), (16, 24), (16, 26), (17, 20), (17, 26), (17, 30), (18, 19), (18, 28), (19, 23), (19, 25), (19, 27), (20, 27), (21, 22), (21, 28), (23, 28), (24, 27), (24, 29), (25, 30), (26, 29), (29, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have e0 : col 0 ≠ col 10 := h (0, 10) (by simp)
  have e1 : col 0 ≠ col 24 := h (0, 24) (by simp)
  have e2 : col 1 ≠ col 21 := h (1, 21) (by simp)
  have e3 : col 1 ≠ col 23 := h (1, 23) (by simp)
  have e4 : col 1 ≠ col 24 := h (1, 24) (by simp)
  have e5 : col 1 ≠ col 26 := h (1, 26) (by simp)
  have e6 : col 2 ≠ col 13 := h (2, 13) (by simp)
  have e7 : col 2 ≠ col 14 := h (2, 14) (by simp)
  have e8 : col 2 ≠ col 22 := h (2, 22) (by simp)
  have e9 : col 2 ≠ col 27 := h (2, 27) (by simp)
  have e10 : col 3 ≠ col 10 := h (3, 10) (by simp)
  have e11 : col 3 ≠ col 12 := h (3, 12) (by simp)
  have e12 : col 3 ≠ col 15 := h (3, 15) (by simp)
  have e13 : col 3 ≠ col 30 := h (3, 30) (by simp)
  have e14 : col 4 ≠ col 7 := h (4, 7) (by simp)
  have e15 : col 4 ≠ col 24 := h (4, 24) (by simp)
  have e16 : col 4 ≠ col 27 := h (4, 27) (by simp)
  have e17 : col 5 ≠ col 7 := h (5, 7) (by simp)
  have e18 : col 5 ≠ col 13 := h (5, 13) (by simp)
  have e19 : col 5 ≠ col 27 := h (5, 27) (by simp)
  have e20 : col 6 ≠ col 7 := h (6, 7) (by simp)
  have e21 : col 6 ≠ col 13 := h (6, 13) (by simp)
  have e22 : col 6 ≠ col 15 := h (6, 15) (by simp)
  have e23 : col 6 ≠ col 27 := h (6, 27) (by simp)
  have e24 : col 6 ≠ col 30 := h (6, 30) (by simp)
  have e25 : col 7 ≠ col 25 := h (7, 25) (by simp)
  have e26 : col 7 ≠ col 29 := h (7, 29) (by simp)
  have e27 : col 8 ≠ col 23 := h (8, 23) (by simp)
  have e28 : col 8 ≠ col 24 := h (8, 24) (by simp)
  have e29 : col 8 ≠ col 27 := h (8, 27) (by simp)
  have e30 : col 9 ≠ col 11 := h (9, 11) (by simp)
  have e31 : col 9 ≠ col 13 := h (9, 13) (by simp)
  have e32 : col 9 ≠ col 14 := h (9, 14) (by simp)
  have e33 : col 9 ≠ col 15 := h (9, 15) (by simp)
  have e34 : col 9 ≠ col 18 := h (9, 18) (by simp)
  have e35 : col 9 ≠ col 22 := h (9, 22) (by simp)
  have e36 : col 9 ≠ col 28 := h (9, 28) (by simp)
  have e37 : col 10 ≠ col 18 := h (10, 18) (by simp)
  have e38 : col 10 ≠ col 27 := h (10, 27) (by simp)
  have e39 : col 11 ≠ col 14 := h (11, 14) (by simp)
  have e40 : col 11 ≠ col 16 := h (11, 16) (by simp)
  have e41 : col 11 ≠ col 22 := h (11, 22) (by simp)
  have e42 : col 11 ≠ col 27 := h (11, 27) (by simp)
  have e43 : col 12 ≠ col 17 := h (12, 17) (by simp)
  have e44 : col 12 ≠ col 27 := h (12, 27) (by simp)
  have e45 : col 14 ≠ col 25 := h (14, 25) (by simp)
  have e46 : col 15 ≠ col 18 := h (15, 18) (by simp)
  have e47 : col 16 ≠ col 20 := h (16, 20) (by simp)
  have e48 : col 16 ≠ col 21 := h (16, 21) (by simp)
  have e49 : col 16 ≠ col 24 := h (16, 24) (by simp)
  have e50 : col 16 ≠ col 26 := h (16, 26) (by simp)
  have e51 : col 17 ≠ col 20 := h (17, 20) (by simp)
  have e52 : col 17 ≠ col 26 := h (17, 26) (by simp)
  have e53 : col 17 ≠ col 30 := h (17, 30) (by simp)
  have e54 : col 18 ≠ col 19 := h (18, 19) (by simp)
  have e55 : col 18 ≠ col 28 := h (18, 28) (by simp)
  have e56 : col 19 ≠ col 23 := h (19, 23) (by simp)
  have e57 : col 19 ≠ col 25 := h (19, 25) (by simp)
  have e58 : col 19 ≠ col 27 := h (19, 27) (by simp)
  have e59 : col 20 ≠ col 27 := h (20, 27) (by simp)
  have e60 : col 21 ≠ col 22 := h (21, 22) (by simp)
  have e61 : col 21 ≠ col 28 := h (21, 28) (by simp)
  have e62 : col 23 ≠ col 28 := h (23, 28) (by simp)
  have e63 : col 24 ≠ col 27 := h (24, 27) (by simp)
  have e64 : col 24 ≠ col 29 := h (24, 29) (by simp)
  have e65 : col 25 ≠ col 30 := h (25, 30) (by simp)
  have e66 : col 26 ≠ col 29 := h (26, 29) (by simp)
  have e67 : col 29 ≠ col 30 := h (29, 30) (by simp)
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
  rcases h3 c27 with rfl | rfl | rfl
  · rcases h3 c24 with rfl | rfl | rfl
    · exact absurd rfl e63
    · rcases h3 c4 with rfl | rfl | rfl
      · exact absurd rfl e16
      · exact absurd rfl e15
      · rcases h3 c8 with rfl | rfl | rfl
        · exact absurd rfl e29
        · exact absurd rfl e28
        · rcases h3 c6 with rfl | rfl | rfl
          · exact absurd rfl e23
          · rcases h3 c7 with rfl | rfl | rfl
            · rcases h3 c29 with rfl | rfl | rfl
              · exact absurd rfl e26
              · exact absurd rfl e64
              · rcases h3 c30 with rfl | rfl | rfl
                · rcases h3 c11 with rfl | rfl | rfl
                  · exact absurd rfl e42
                  · rcases h3 c9 with rfl | rfl | rfl
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e31
                      · exact absurd rfl e21
                      · rcases h3 c2 with rfl | rfl | rfl
                        · exact absurd rfl e9
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e32
                          · exact absurd rfl e7
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e33
                            · exact absurd rfl e22
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e34
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e13
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · exact absurd rfl e38
                                  · exact absurd rfl e10
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e58
                                    · exact absurd rfl e54
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e35
                                      · exact absurd rfl e8
                                      · rcases h3 c25 with rfl | rfl | rfl
                                        · exact absurd rfl e25
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · exact absurd rfl e36
                                          · exact absurd rfl e55
                                          · rcases h3 c5 with rfl | rfl | rfl
                                            · exact absurd rfl e17
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · exact absurd rfl e44
                                              · exact absurd rfl e11
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · exact absurd rfl e53
                                                · rcases h3 c26 with rfl | rfl | rfl
                                                  · rcases h3 c16 with rfl | rfl | rfl
                                                    · exact absurd rfl e50
                                                    · exact absurd rfl e40
                                                    · rcases h3 c20 with rfl | rfl | rfl
                                                      · exact absurd rfl e59
                                                      · exact absurd rfl e51
                                                      · exact absurd rfl e47
                                                  · exact absurd rfl e52
                                                  · exact absurd rfl e66
                                                · exact absurd rfl e43
                                            · exact absurd rfl e18
                                        · exact absurd rfl e45
                                · exact absurd rfl e12
                              · exact absurd rfl e46
                        · exact absurd rfl e6
                    · exact absurd rfl e30
                    · rcases h3 c13 with rfl | rfl | rfl
                      · rcases h3 c14 with rfl | rfl | rfl
                        · rcases h3 c15 with rfl | rfl | rfl
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e46
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e38
                              · exact absurd rfl e37
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e12
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e58
                                  · exact absurd rfl e54
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · rcases h3 c25 with rfl | rfl | rfl
                                      · exact absurd rfl e25
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e62
                                          · rcases h3 c12 with rfl | rfl | rfl
                                            · exact absurd rfl e44
                                            · exact absurd rfl e11
                                            · rcases h3 c17 with rfl | rfl | rfl
                                              · exact absurd rfl e53
                                              · rcases h3 c26 with rfl | rfl | rfl
                                                · rcases h3 c16 with rfl | rfl | rfl
                                                  · exact absurd rfl e50
                                                  · exact absurd rfl e40
                                                  · rcases h3 c20 with rfl | rfl | rfl
                                                    · exact absurd rfl e59
                                                    · exact absurd rfl e51
                                                    · exact absurd rfl e47
                                                · exact absurd rfl e52
                                                · exact absurd rfl e66
                                              · exact absurd rfl e43
                                          · exact absurd rfl e27
                                        · exact absurd rfl e55
                                        · exact absurd rfl e36
                                      · exact absurd rfl e57
                                    · exact absurd rfl e41
                                    · exact absurd rfl e35
                                · exact absurd rfl e10
                            · exact absurd rfl e34
                          · exact absurd rfl e22
                          · exact absurd rfl e33
                        · exact absurd rfl e39
                        · exact absurd rfl e32
                      · exact absurd rfl e21
                      · exact absurd rfl e31
                  · rcases h3 c16 with rfl | rfl | rfl
                    · rcases h3 c26 with rfl | rfl | rfl
                      · exact absurd rfl e50
                      · rcases h3 c17 with rfl | rfl | rfl
                        · exact absurd rfl e53
                        · exact absurd rfl e52
                        · rcases h3 c12 with rfl | rfl | rfl
                          · exact absurd rfl e44
                          · rcases h3 c3 with rfl | rfl | rfl
                            · exact absurd rfl e13
                            · exact absurd rfl e11
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e38
                              · rcases h3 c15 with rfl | rfl | rfl
                                · rcases h3 c9 with rfl | rfl | rfl
                                  · exact absurd rfl e33
                                  · rcases h3 c18 with rfl | rfl | rfl
                                    · exact absurd rfl e46
                                    · exact absurd rfl e34
                                    · rcases h3 c14 with rfl | rfl | rfl
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · exact absurd rfl e58
                                        · rcases h3 c22 with rfl | rfl | rfl
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · rcases h3 c28 with rfl | rfl | rfl
                                              · exact absurd rfl e62
                                              · exact absurd rfl e36
                                              · exact absurd rfl e55
                                            · exact absurd rfl e56
                                            · exact absurd rfl e27
                                          · exact absurd rfl e35
                                          · exact absurd rfl e41
                                        · exact absurd rfl e54
                                      · exact absurd rfl e32
                                      · exact absurd rfl e39
                                  · exact absurd rfl e30
                                · exact absurd rfl e22
                                · exact absurd rfl e12
                              · exact absurd rfl e10
                          · exact absurd rfl e43
                      · exact absurd rfl e66
                    · exact absurd rfl e49
                    · exact absurd rfl e40
                · exact absurd rfl e24
                · exact absurd rfl e67
            · exact absurd rfl e20
            · exact absurd rfl e14
          · rcases h3 c7 with rfl | rfl | rfl
            · rcases h3 c29 with rfl | rfl | rfl
              · exact absurd rfl e26
              · exact absurd rfl e64
              · rcases h3 c11 with rfl | rfl | rfl
                · exact absurd rfl e42
                · rcases h3 c9 with rfl | rfl | rfl
                  · rcases h3 c13 with rfl | rfl | rfl
                    · exact absurd rfl e31
                    · rcases h3 c2 with rfl | rfl | rfl
                      · exact absurd rfl e9
                      · exact absurd rfl e6
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e32
                        · exact absurd rfl e39
                        · exact absurd rfl e7
                    · exact absurd rfl e21
                  · exact absurd rfl e30
                  · rcases h3 c14 with rfl | rfl | rfl
                    · rcases h3 c22 with rfl | rfl | rfl
                      · rcases h3 c16 with rfl | rfl | rfl
                        · rcases h3 c26 with rfl | rfl | rfl
                          · exact absurd rfl e50
                          · rcases h3 c18 with rfl | rfl | rfl
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e46
                              · rcases h3 c28 with rfl | rfl | rfl
                                · exact absurd rfl e55
                                · rcases h3 c21 with rfl | rfl | rfl
                                  · exact absurd rfl e48
                                  · exact absurd rfl e61
                                  · rcases h3 c1 with rfl | rfl | rfl
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · exact absurd rfl e3
                                      · exact absurd rfl e62
                                      · exact absurd rfl e27
                                    · exact absurd rfl e4
                                    · exact absurd rfl e2
                                · exact absurd rfl e36
                              · exact absurd rfl e22
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e38
                              · exact absurd rfl e37
                              · rcases h3 c15 with rfl | rfl | rfl
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · exact absurd rfl e12
                                  · rcases h3 c30 with rfl | rfl | rfl
                                    · rcases h3 c17 with rfl | rfl | rfl
                                      · exact absurd rfl e53
                                      · exact absurd rfl e52
                                      · rcases h3 c12 with rfl | rfl | rfl
                                        · exact absurd rfl e44
                                        · exact absurd rfl e11
                                        · exact absurd rfl e43
                                    · exact absurd rfl e13
                                    · exact absurd rfl e24
                                  · exact absurd rfl e10
                                · exact absurd rfl e46
                                · exact absurd rfl e22
                            · exact absurd rfl e34
                          · exact absurd rfl e66
                        · exact absurd rfl e40
                        · rcases h3 c21 with rfl | rfl | rfl
                          · exact absurd rfl e60
                          · rcases h3 c28 with rfl | rfl | rfl
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e55
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e38
                                · exact absurd rfl e37
                                · rcases h3 c15 with rfl | rfl | rfl
                                  · rcases h3 c3 with rfl | rfl | rfl
                                    · exact absurd rfl e12
                                    · rcases h3 c30 with rfl | rfl | rfl
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · exact absurd rfl e58
                                        · exact absurd rfl e54
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e62
                                          · rcases h3 c25 with rfl | rfl | rfl
                                            · exact absurd rfl e25
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · exact absurd rfl e44
                                              · exact absurd rfl e11
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · exact absurd rfl e53
                                                · rcases h3 c20 with rfl | rfl | rfl
                                                  · exact absurd rfl e59
                                                  · exact absurd rfl e51
                                                  · exact absurd rfl e47
                                                · exact absurd rfl e43
                                            · exact absurd rfl e57
                                          · exact absurd rfl e27
                                      · exact absurd rfl e13
                                      · exact absurd rfl e24
                                    · exact absurd rfl e10
                                  · exact absurd rfl e46
                                  · exact absurd rfl e22
                              · exact absurd rfl e34
                            · exact absurd rfl e61
                            · exact absurd rfl e36
                          · exact absurd rfl e48
                      · exact absurd rfl e41
                      · exact absurd rfl e35
                    · exact absurd rfl e39
                    · exact absurd rfl e32
                · rcases h3 c16 with rfl | rfl | rfl
                  · rcases h3 c26 with rfl | rfl | rfl
                    · exact absurd rfl e50
                    · rcases h3 c9 with rfl | rfl | rfl
                      · rcases h3 c13 with rfl | rfl | rfl
                        · exact absurd rfl e31
                        · rcases h3 c2 with rfl | rfl | rfl
                          · exact absurd rfl e9
                          · exact absurd rfl e6
                          · rcases h3 c14 with rfl | rfl | rfl
                            · exact absurd rfl e32
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e33
                              · rcases h3 c18 with rfl | rfl | rfl
                                · exact absurd rfl e34
                                · exact absurd rfl e46
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · exact absurd rfl e38
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e58
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e35
                                      · rcases h3 c21 with rfl | rfl | rfl
                                        · exact absurd rfl e48
                                        · exact absurd rfl e60
                                        · rcases h3 c1 with rfl | rfl | rfl
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · exact absurd rfl e3
                                            · exact absurd rfl e56
                                            · exact absurd rfl e27
                                          · exact absurd rfl e4
                                          · exact absurd rfl e2
                                      · exact absurd rfl e8
                                    · exact absurd rfl e54
                                  · exact absurd rfl e37
                              · exact absurd rfl e22
                            · exact absurd rfl e7
                        · exact absurd rfl e21
                      · rcases h3 c13 with rfl | rfl | rfl
                        · rcases h3 c14 with rfl | rfl | rfl
                          · rcases h3 c15 with rfl | rfl | rfl
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e46
                              · exact absurd rfl e34
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e38
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · exact absurd rfl e12
                                  · exact absurd rfl e10
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e58
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · rcases h3 c23 with rfl | rfl | rfl
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · exact absurd rfl e62
                                          · exact absurd rfl e36
                                          · exact absurd rfl e55
                                        · exact absurd rfl e56
                                        · exact absurd rfl e27
                                      · exact absurd rfl e35
                                      · exact absurd rfl e41
                                    · exact absurd rfl e54
                                · exact absurd rfl e37
                            · exact absurd rfl e33
                            · exact absurd rfl e22
                          · exact absurd rfl e32
                          · exact absurd rfl e39
                        · exact absurd rfl e31
                        · exact absurd rfl e21
                      · exact absurd rfl e30
                    · exact absurd rfl e66
                  · exact absurd rfl e49
                  · exact absurd rfl e40
            · rcases h3 c5 with rfl | rfl | rfl
              · exact absurd rfl e19
              · exact absurd rfl e17
              · rcases h3 c11 with rfl | rfl | rfl
                · exact absurd rfl e42
                · rcases h3 c9 with rfl | rfl | rfl
                  · rcases h3 c13 with rfl | rfl | rfl
                    · exact absurd rfl e31
                    · rcases h3 c2 with rfl | rfl | rfl
                      · exact absurd rfl e9
                      · exact absurd rfl e6
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e32
                        · exact absurd rfl e39
                        · exact absurd rfl e7
                    · exact absurd rfl e18
                  · exact absurd rfl e30
                  · rcases h3 c14 with rfl | rfl | rfl
                    · rcases h3 c22 with rfl | rfl | rfl
                      · rcases h3 c25 with rfl | rfl | rfl
                        · exact absurd rfl e45
                        · exact absurd rfl e25
                        · rcases h3 c19 with rfl | rfl | rfl
                          · exact absurd rfl e58
                          · rcases h3 c18 with rfl | rfl | rfl
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e46
                              · rcases h3 c23 with rfl | rfl | rfl
                                · rcases h3 c1 with rfl | rfl | rfl
                                  · exact absurd rfl e3
                                  · exact absurd rfl e4
                                  · rcases h3 c21 with rfl | rfl | rfl
                                    · exact absurd rfl e60
                                    · rcases h3 c28 with rfl | rfl | rfl
                                      · exact absurd rfl e55
                                      · exact absurd rfl e61
                                      · exact absurd rfl e36
                                    · exact absurd rfl e2
                                · exact absurd rfl e56
                                · exact absurd rfl e27
                              · exact absurd rfl e22
                            · exact absurd rfl e54
                            · exact absurd rfl e34
                          · exact absurd rfl e57
                      · exact absurd rfl e41
                      · exact absurd rfl e35
                    · exact absurd rfl e39
                    · exact absurd rfl e32
                · rcases h3 c16 with rfl | rfl | rfl
                  · rcases h3 c9 with rfl | rfl | rfl
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e31
                      · rcases h3 c2 with rfl | rfl | rfl
                        · exact absurd rfl e9
                        · exact absurd rfl e6
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e32
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e33
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e34
                              · exact absurd rfl e46
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e38
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e58
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e35
                                    · rcases h3 c21 with rfl | rfl | rfl
                                      · exact absurd rfl e48
                                      · exact absurd rfl e60
                                      · rcases h3 c1 with rfl | rfl | rfl
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e3
                                          · exact absurd rfl e56
                                          · exact absurd rfl e27
                                        · exact absurd rfl e4
                                        · exact absurd rfl e2
                                    · exact absurd rfl e8
                                  · exact absurd rfl e54
                                · exact absurd rfl e37
                            · exact absurd rfl e22
                          · exact absurd rfl e7
                      · exact absurd rfl e18
                    · rcases h3 c13 with rfl | rfl | rfl
                      · rcases h3 c14 with rfl | rfl | rfl
                        · rcases h3 c15 with rfl | rfl | rfl
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e46
                            · exact absurd rfl e34
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e38
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e12
                                · exact absurd rfl e10
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e58
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · exact absurd rfl e62
                                        · exact absurd rfl e36
                                        · exact absurd rfl e55
                                      · exact absurd rfl e56
                                      · exact absurd rfl e27
                                    · exact absurd rfl e35
                                    · exact absurd rfl e41
                                  · exact absurd rfl e54
                              · exact absurd rfl e37
                          · exact absurd rfl e33
                          · exact absurd rfl e22
                        · exact absurd rfl e32
                        · exact absurd rfl e39
                      · exact absurd rfl e31
                      · exact absurd rfl e18
                    · exact absurd rfl e30
                  · exact absurd rfl e49
                  · exact absurd rfl e40
            · exact absurd rfl e14
    · rcases h3 c4 with rfl | rfl | rfl
      · exact absurd rfl e16
      · rcases h3 c8 with rfl | rfl | rfl
        · exact absurd rfl e29
        · rcases h3 c6 with rfl | rfl | rfl
          · exact absurd rfl e23
          · rcases h3 c7 with rfl | rfl | rfl
            · rcases h3 c29 with rfl | rfl | rfl
              · exact absurd rfl e26
              · rcases h3 c11 with rfl | rfl | rfl
                · exact absurd rfl e42
                · rcases h3 c16 with rfl | rfl | rfl
                  · rcases h3 c26 with rfl | rfl | rfl
                    · exact absurd rfl e50
                    · exact absurd rfl e66
                    · rcases h3 c9 with rfl | rfl | rfl
                      · rcases h3 c13 with rfl | rfl | rfl
                        · exact absurd rfl e31
                        · exact absurd rfl e21
                        · rcases h3 c2 with rfl | rfl | rfl
                          · exact absurd rfl e9
                          · rcases h3 c14 with rfl | rfl | rfl
                            · exact absurd rfl e32
                            · exact absurd rfl e7
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e33
                              · exact absurd rfl e22
                              · rcases h3 c18 with rfl | rfl | rfl
                                · exact absurd rfl e34
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · exact absurd rfl e38
                                  · exact absurd rfl e37
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e58
                                    · exact absurd rfl e54
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e35
                                      · exact absurd rfl e8
                                      · rcases h3 c21 with rfl | rfl | rfl
                                        · exact absurd rfl e48
                                        · rcases h3 c1 with rfl | rfl | rfl
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · exact absurd rfl e3
                                            · exact absurd rfl e27
                                            · exact absurd rfl e56
                                          · exact absurd rfl e2
                                          · exact absurd rfl e4
                                        · exact absurd rfl e60
                                · exact absurd rfl e46
                          · exact absurd rfl e6
                      · exact absurd rfl e30
                      · rcases h3 c13 with rfl | rfl | rfl
                        · rcases h3 c14 with rfl | rfl | rfl
                          · rcases h3 c15 with rfl | rfl | rfl
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e46
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e38
                                · exact absurd rfl e37
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · exact absurd rfl e12
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e58
                                    · exact absurd rfl e54
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · rcases h3 c23 with rfl | rfl | rfl
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · exact absurd rfl e62
                                          · exact absurd rfl e55
                                          · exact absurd rfl e36
                                        · exact absurd rfl e27
                                        · exact absurd rfl e56
                                      · exact absurd rfl e41
                                      · exact absurd rfl e35
                                  · exact absurd rfl e10
                              · exact absurd rfl e34
                            · exact absurd rfl e22
                            · exact absurd rfl e33
                          · exact absurd rfl e39
                          · exact absurd rfl e32
                        · exact absurd rfl e21
                        · exact absurd rfl e31
                  · exact absurd rfl e40
                  · exact absurd rfl e49
                · rcases h3 c9 with rfl | rfl | rfl
                  · rcases h3 c13 with rfl | rfl | rfl
                    · exact absurd rfl e31
                    · exact absurd rfl e21
                    · rcases h3 c2 with rfl | rfl | rfl
                      · exact absurd rfl e9
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e32
                        · exact absurd rfl e7
                        · exact absurd rfl e39
                      · exact absurd rfl e6
                  · rcases h3 c14 with rfl | rfl | rfl
                    · rcases h3 c22 with rfl | rfl | rfl
                      · rcases h3 c16 with rfl | rfl | rfl
                        · rcases h3 c26 with rfl | rfl | rfl
                          · exact absurd rfl e50
                          · exact absurd rfl e66
                          · rcases h3 c18 with rfl | rfl | rfl
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e46
                              · exact absurd rfl e22
                              · rcases h3 c28 with rfl | rfl | rfl
                                · exact absurd rfl e55
                                · exact absurd rfl e36
                                · rcases h3 c21 with rfl | rfl | rfl
                                  · exact absurd rfl e48
                                  · rcases h3 c1 with rfl | rfl | rfl
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · exact absurd rfl e3
                                      · exact absurd rfl e27
                                      · exact absurd rfl e62
                                    · exact absurd rfl e2
                                    · exact absurd rfl e4
                                  · exact absurd rfl e61
                            · exact absurd rfl e34
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e38
                              · rcases h3 c15 with rfl | rfl | rfl
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · exact absurd rfl e12
                                  · exact absurd rfl e10
                                  · rcases h3 c30 with rfl | rfl | rfl
                                    · rcases h3 c17 with rfl | rfl | rfl
                                      · exact absurd rfl e53
                                      · rcases h3 c12 with rfl | rfl | rfl
                                        · exact absurd rfl e44
                                        · exact absurd rfl e43
                                        · exact absurd rfl e11
                                      · exact absurd rfl e52
                                    · exact absurd rfl e24
                                    · exact absurd rfl e13
                                · exact absurd rfl e22
                                · exact absurd rfl e46
                              · exact absurd rfl e37
                        · rcases h3 c21 with rfl | rfl | rfl
                          · exact absurd rfl e60
                          · exact absurd rfl e48
                          · rcases h3 c28 with rfl | rfl | rfl
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e55
                              · exact absurd rfl e34
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e38
                                · rcases h3 c15 with rfl | rfl | rfl
                                  · rcases h3 c3 with rfl | rfl | rfl
                                    · exact absurd rfl e12
                                    · exact absurd rfl e10
                                    · rcases h3 c30 with rfl | rfl | rfl
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · exact absurd rfl e58
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e62
                                          · exact absurd rfl e27
                                          · rcases h3 c25 with rfl | rfl | rfl
                                            · exact absurd rfl e25
                                            · exact absurd rfl e57
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · exact absurd rfl e44
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · exact absurd rfl e53
                                                · exact absurd rfl e43
                                                · rcases h3 c20 with rfl | rfl | rfl
                                                  · exact absurd rfl e59
                                                  · exact absurd rfl e47
                                                  · exact absurd rfl e51
                                              · exact absurd rfl e11
                                        · exact absurd rfl e54
                                      · exact absurd rfl e24
                                      · exact absurd rfl e13
                                  · exact absurd rfl e22
                                  · exact absurd rfl e46
                                · exact absurd rfl e37
                            · exact absurd rfl e36
                            · exact absurd rfl e61
                        · exact absurd rfl e40
                      · exact absurd rfl e35
                      · exact absurd rfl e41
                    · exact absurd rfl e32
                    · exact absurd rfl e39
                  · exact absurd rfl e30
              · exact absurd rfl e64
            · exact absurd rfl e14
            · rcases h3 c5 with rfl | rfl | rfl
              · exact absurd rfl e19
              · rcases h3 c11 with rfl | rfl | rfl
                · exact absurd rfl e42
                · rcases h3 c16 with rfl | rfl | rfl
                  · rcases h3 c9 with rfl | rfl | rfl
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e31
                      · exact absurd rfl e18
                      · rcases h3 c2 with rfl | rfl | rfl
                        · exact absurd rfl e9
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e32
                          · exact absurd rfl e7
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e33
                            · exact absurd rfl e22
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e34
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e38
                                · exact absurd rfl e37
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e58
                                  · exact absurd rfl e54
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e35
                                    · exact absurd rfl e8
                                    · rcases h3 c21 with rfl | rfl | rfl
                                      · exact absurd rfl e48
                                      · rcases h3 c1 with rfl | rfl | rfl
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e3
                                          · exact absurd rfl e27
                                          · exact absurd rfl e56
                                        · exact absurd rfl e2
                                        · exact absurd rfl e4
                                      · exact absurd rfl e60
                              · exact absurd rfl e46
                        · exact absurd rfl e6
                    · exact absurd rfl e30
                    · rcases h3 c13 with rfl | rfl | rfl
                      · rcases h3 c14 with rfl | rfl | rfl
                        · rcases h3 c15 with rfl | rfl | rfl
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e46
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e38
                              · exact absurd rfl e37
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e12
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e58
                                  · exact absurd rfl e54
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · exact absurd rfl e62
                                        · exact absurd rfl e55
                                        · exact absurd rfl e36
                                      · exact absurd rfl e27
                                      · exact absurd rfl e56
                                    · exact absurd rfl e41
                                    · exact absurd rfl e35
                                · exact absurd rfl e10
                            · exact absurd rfl e34
                          · exact absurd rfl e22
                          · exact absurd rfl e33
                        · exact absurd rfl e39
                        · exact absurd rfl e32
                      · exact absurd rfl e18
                      · exact absurd rfl e31
                  · exact absurd rfl e40
                  · exact absurd rfl e49
                · rcases h3 c9 with rfl | rfl | rfl
                  · rcases h3 c13 with rfl | rfl | rfl
                    · exact absurd rfl e31
                    · exact absurd rfl e18
                    · rcases h3 c2 with rfl | rfl | rfl
                      · exact absurd rfl e9
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e32
                        · exact absurd rfl e7
                        · exact absurd rfl e39
                      · exact absurd rfl e6
                  · rcases h3 c14 with rfl | rfl | rfl
                    · rcases h3 c22 with rfl | rfl | rfl
                      · rcases h3 c25 with rfl | rfl | rfl
                        · exact absurd rfl e45
                        · rcases h3 c19 with rfl | rfl | rfl
                          · exact absurd rfl e58
                          · exact absurd rfl e57
                          · rcases h3 c18 with rfl | rfl | rfl
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e46
                              · exact absurd rfl e22
                              · rcases h3 c23 with rfl | rfl | rfl
                                · rcases h3 c1 with rfl | rfl | rfl
                                  · exact absurd rfl e3
                                  · rcases h3 c21 with rfl | rfl | rfl
                                    · exact absurd rfl e60
                                    · exact absurd rfl e2
                                    · rcases h3 c28 with rfl | rfl | rfl
                                      · exact absurd rfl e55
                                      · exact absurd rfl e36
                                      · exact absurd rfl e61
                                  · exact absurd rfl e4
                                · exact absurd rfl e27
                                · exact absurd rfl e56
                            · exact absurd rfl e34
                            · exact absurd rfl e54
                        · exact absurd rfl e25
                      · exact absurd rfl e35
                      · exact absurd rfl e41
                    · exact absurd rfl e32
                    · exact absurd rfl e39
                  · exact absurd rfl e30
              · exact absurd rfl e17
          · rcases h3 c7 with rfl | rfl | rfl
            · rcases h3 c29 with rfl | rfl | rfl
              · exact absurd rfl e26
              · rcases h3 c30 with rfl | rfl | rfl
                · rcases h3 c11 with rfl | rfl | rfl
                  · exact absurd rfl e42
                  · rcases h3 c16 with rfl | rfl | rfl
                    · rcases h3 c26 with rfl | rfl | rfl
                      · exact absurd rfl e50
                      · exact absurd rfl e66
                      · rcases h3 c17 with rfl | rfl | rfl
                        · exact absurd rfl e53
                        · rcases h3 c12 with rfl | rfl | rfl
                          · exact absurd rfl e44
                          · exact absurd rfl e43
                          · rcases h3 c3 with rfl | rfl | rfl
                            · exact absurd rfl e13
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e38
                              · exact absurd rfl e10
                              · rcases h3 c15 with rfl | rfl | rfl
                                · rcases h3 c9 with rfl | rfl | rfl
                                  · exact absurd rfl e33
                                  · exact absurd rfl e30
                                  · rcases h3 c18 with rfl | rfl | rfl
                                    · exact absurd rfl e46
                                    · rcases h3 c14 with rfl | rfl | rfl
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · exact absurd rfl e58
                                        · exact absurd rfl e54
                                        · rcases h3 c22 with rfl | rfl | rfl
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · rcases h3 c28 with rfl | rfl | rfl
                                              · exact absurd rfl e62
                                              · exact absurd rfl e55
                                              · exact absurd rfl e36
                                            · exact absurd rfl e27
                                            · exact absurd rfl e56
                                          · exact absurd rfl e41
                                          · exact absurd rfl e35
                                      · exact absurd rfl e39
                                      · exact absurd rfl e32
                                    · exact absurd rfl e34
                                · exact absurd rfl e12
                                · exact absurd rfl e22
                            · exact absurd rfl e11
                        · exact absurd rfl e52
                    · exact absurd rfl e40
                    · exact absurd rfl e49
                  · rcases h3 c9 with rfl | rfl | rfl
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e31
                      · rcases h3 c2 with rfl | rfl | rfl
                        · exact absurd rfl e9
                        · exact absurd rfl e6
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e32
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e33
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e34
                              · exact absurd rfl e46
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e13
                                · exact absurd rfl e12
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · exact absurd rfl e38
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e58
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e35
                                      · rcases h3 c25 with rfl | rfl | rfl
                                        · exact absurd rfl e25
                                        · exact absurd rfl e45
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · exact absurd rfl e36
                                          · rcases h3 c5 with rfl | rfl | rfl
                                            · exact absurd rfl e17
                                            · exact absurd rfl e18
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · exact absurd rfl e44
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · exact absurd rfl e53
                                                · exact absurd rfl e43
                                                · rcases h3 c26 with rfl | rfl | rfl
                                                  · rcases h3 c16 with rfl | rfl | rfl
                                                    · exact absurd rfl e50
                                                    · rcases h3 c20 with rfl | rfl | rfl
                                                      · exact absurd rfl e59
                                                      · exact absurd rfl e47
                                                      · exact absurd rfl e51
                                                    · exact absurd rfl e40
                                                  · exact absurd rfl e66
                                                  · exact absurd rfl e52
                                              · exact absurd rfl e11
                                          · exact absurd rfl e55
                                      · exact absurd rfl e8
                                    · exact absurd rfl e54
                                  · exact absurd rfl e10
                            · exact absurd rfl e22
                          · exact absurd rfl e7
                      · exact absurd rfl e21
                    · rcases h3 c13 with rfl | rfl | rfl
                      · rcases h3 c14 with rfl | rfl | rfl
                        · rcases h3 c15 with rfl | rfl | rfl
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e46
                            · exact absurd rfl e34
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e38
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e12
                                · exact absurd rfl e10
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e58
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · rcases h3 c25 with rfl | rfl | rfl
                                      · exact absurd rfl e25
                                      · exact absurd rfl e57
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e62
                                          · exact absurd rfl e27
                                          · rcases h3 c12 with rfl | rfl | rfl
                                            · exact absurd rfl e44
                                            · rcases h3 c17 with rfl | rfl | rfl
                                              · exact absurd rfl e53
                                              · exact absurd rfl e43
                                              · rcases h3 c26 with rfl | rfl | rfl
                                                · rcases h3 c16 with rfl | rfl | rfl
                                                  · exact absurd rfl e50
                                                  · rcases h3 c20 with rfl | rfl | rfl
                                                    · exact absurd rfl e59
                                                    · exact absurd rfl e47
                                                    · exact absurd rfl e51
                                                  · exact absurd rfl e40
                                                · exact absurd rfl e66
                                                · exact absurd rfl e52
                                            · exact absurd rfl e11
                                        · exact absurd rfl e36
                                        · exact absurd rfl e55
                                    · exact absurd rfl e35
                                    · exact absurd rfl e41
                                  · exact absurd rfl e54
                              · exact absurd rfl e37
                          · exact absurd rfl e33
                          · exact absurd rfl e22
                        · exact absurd rfl e32
                        · exact absurd rfl e39
                      · exact absurd rfl e31
                      · exact absurd rfl e21
                    · exact absurd rfl e30
                · exact absurd rfl e67
                · exact absurd rfl e24
              · exact absurd rfl e64
            · exact absurd rfl e14
            · exact absurd rfl e20
        · exact absurd rfl e28
      · exact absurd rfl e15
  · rcases h3 c24 with rfl | rfl | rfl
    · rcases h3 c4 with rfl | rfl | rfl
      · exact absurd rfl e15
      · exact absurd rfl e16
      · rcases h3 c8 with rfl | rfl | rfl
        · exact absurd rfl e28
        · exact absurd rfl e29
        · rcases h3 c6 with rfl | rfl | rfl
          · rcases h3 c7 with rfl | rfl | rfl
            · exact absurd rfl e20
            · rcases h3 c29 with rfl | rfl | rfl
              · exact absurd rfl e64
              · exact absurd rfl e26
              · rcases h3 c30 with rfl | rfl | rfl
                · exact absurd rfl e24
                · rcases h3 c11 with rfl | rfl | rfl
                  · rcases h3 c9 with rfl | rfl | rfl
                    · exact absurd rfl e30
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e21
                      · exact absurd rfl e31
                      · rcases h3 c2 with rfl | rfl | rfl
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e7
                          · exact absurd rfl e32
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e22
                            · exact absurd rfl e33
                            · rcases h3 c18 with rfl | rfl | rfl
                              · rcases h3 c3 with rfl | rfl | rfl
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · exact absurd rfl e10
                                  · exact absurd rfl e38
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e54
                                    · exact absurd rfl e58
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e8
                                      · exact absurd rfl e35
                                      · rcases h3 c25 with rfl | rfl | rfl
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · exact absurd rfl e55
                                          · exact absurd rfl e36
                                          · rcases h3 c5 with rfl | rfl | rfl
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · exact absurd rfl e11
                                              · exact absurd rfl e44
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · rcases h3 c26 with rfl | rfl | rfl
                                                  · exact absurd rfl e52
                                                  · rcases h3 c16 with rfl | rfl | rfl
                                                    · exact absurd rfl e40
                                                    · exact absurd rfl e50
                                                    · rcases h3 c20 with rfl | rfl | rfl
                                                      · exact absurd rfl e51
                                                      · exact absurd rfl e59
                                                      · exact absurd rfl e47
                                                  · exact absurd rfl e66
                                                · exact absurd rfl e53
                                                · exact absurd rfl e43
                                            · exact absurd rfl e17
                                            · exact absurd rfl e18
                                        · exact absurd rfl e25
                                        · exact absurd rfl e45
                                · exact absurd rfl e13
                                · exact absurd rfl e12
                              · exact absurd rfl e34
                              · exact absurd rfl e46
                        · exact absurd rfl e9
                        · exact absurd rfl e6
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e21
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e39
                        · rcases h3 c15 with rfl | rfl | rfl
                          · exact absurd rfl e22
                          · rcases h3 c18 with rfl | rfl | rfl
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e37
                              · exact absurd rfl e38
                              · rcases h3 c3 with rfl | rfl | rfl
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e54
                                  · exact absurd rfl e58
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e41
                                    · rcases h3 c25 with rfl | rfl | rfl
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · exact absurd rfl e55
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · rcases h3 c12 with rfl | rfl | rfl
                                            · exact absurd rfl e11
                                            · exact absurd rfl e44
                                            · rcases h3 c17 with rfl | rfl | rfl
                                              · rcases h3 c26 with rfl | rfl | rfl
                                                · exact absurd rfl e52
                                                · rcases h3 c16 with rfl | rfl | rfl
                                                  · exact absurd rfl e40
                                                  · exact absurd rfl e50
                                                  · rcases h3 c20 with rfl | rfl | rfl
                                                    · exact absurd rfl e51
                                                    · exact absurd rfl e59
                                                    · exact absurd rfl e47
                                                · exact absurd rfl e66
                                              · exact absurd rfl e53
                                              · exact absurd rfl e43
                                          · exact absurd rfl e62
                                          · exact absurd rfl e27
                                        · exact absurd rfl e36
                                      · exact absurd rfl e25
                                      · exact absurd rfl e57
                                    · exact absurd rfl e35
                                · exact absurd rfl e12
                                · exact absurd rfl e10
                            · exact absurd rfl e46
                            · exact absurd rfl e34
                          · exact absurd rfl e33
                        · exact absurd rfl e32
                      · exact absurd rfl e31
                  · exact absurd rfl e42
                  · rcases h3 c16 with rfl | rfl | rfl
                    · exact absurd rfl e49
                    · rcases h3 c26 with rfl | rfl | rfl
                      · rcases h3 c17 with rfl | rfl | rfl
                        · exact absurd rfl e52
                        · exact absurd rfl e53
                        · rcases h3 c12 with rfl | rfl | rfl
                          · rcases h3 c3 with rfl | rfl | rfl
                            · exact absurd rfl e11
                            · exact absurd rfl e13
                            · rcases h3 c10 with rfl | rfl | rfl
                              · rcases h3 c15 with rfl | rfl | rfl
                                · exact absurd rfl e22
                                · rcases h3 c9 with rfl | rfl | rfl
                                  · rcases h3 c18 with rfl | rfl | rfl
                                    · exact absurd rfl e34
                                    · exact absurd rfl e46
                                    · rcases h3 c14 with rfl | rfl | rfl
                                      · exact absurd rfl e32
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · rcases h3 c22 with rfl | rfl | rfl
                                          · exact absurd rfl e35
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · exact absurd rfl e56
                                            · rcases h3 c28 with rfl | rfl | rfl
                                              · exact absurd rfl e36
                                              · exact absurd rfl e62
                                              · exact absurd rfl e55
                                            · exact absurd rfl e27
                                          · exact absurd rfl e41
                                        · exact absurd rfl e58
                                        · exact absurd rfl e54
                                      · exact absurd rfl e39
                                  · exact absurd rfl e33
                                  · exact absurd rfl e30
                                · exact absurd rfl e12
                              · exact absurd rfl e38
                              · exact absurd rfl e10
                          · exact absurd rfl e44
                          · exact absurd rfl e43
                      · exact absurd rfl e50
                      · exact absurd rfl e66
                    · exact absurd rfl e40
                · exact absurd rfl e67
            · exact absurd rfl e14
          · exact absurd rfl e23
          · rcases h3 c7 with rfl | rfl | rfl
            · rcases h3 c5 with rfl | rfl | rfl
              · exact absurd rfl e17
              · exact absurd rfl e19
              · rcases h3 c11 with rfl | rfl | rfl
                · rcases h3 c9 with rfl | rfl | rfl
                  · exact absurd rfl e30
                  · rcases h3 c13 with rfl | rfl | rfl
                    · rcases h3 c2 with rfl | rfl | rfl
                      · exact absurd rfl e6
                      · exact absurd rfl e9
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e39
                        · exact absurd rfl e32
                        · exact absurd rfl e7
                    · exact absurd rfl e31
                    · exact absurd rfl e18
                  · rcases h3 c14 with rfl | rfl | rfl
                    · exact absurd rfl e39
                    · rcases h3 c22 with rfl | rfl | rfl
                      · exact absurd rfl e41
                      · rcases h3 c25 with rfl | rfl | rfl
                        · exact absurd rfl e25
                        · exact absurd rfl e45
                        · rcases h3 c19 with rfl | rfl | rfl
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e54
                            · rcases h3 c15 with rfl | rfl | rfl
                              · rcases h3 c23 with rfl | rfl | rfl
                                · exact absurd rfl e56
                                · rcases h3 c1 with rfl | rfl | rfl
                                  · exact absurd rfl e4
                                  · exact absurd rfl e3
                                  · rcases h3 c21 with rfl | rfl | rfl
                                    · rcases h3 c28 with rfl | rfl | rfl
                                      · exact absurd rfl e61
                                      · exact absurd rfl e55
                                      · exact absurd rfl e36
                                    · exact absurd rfl e60
                                    · exact absurd rfl e2
                                · exact absurd rfl e27
                              · exact absurd rfl e46
                              · exact absurd rfl e22
                            · exact absurd rfl e34
                          · exact absurd rfl e58
                          · exact absurd rfl e57
                      · exact absurd rfl e35
                    · exact absurd rfl e32
                · exact absurd rfl e42
                · rcases h3 c16 with rfl | rfl | rfl
                  · exact absurd rfl e49
                  · rcases h3 c9 with rfl | rfl | rfl
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e31
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e32
                        · rcases h3 c15 with rfl | rfl | rfl
                          · exact absurd rfl e33
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e34
                            · exact absurd rfl e46
                            · rcases h3 c10 with rfl | rfl | rfl
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e10
                                · exact absurd rfl e12
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e35
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · exact absurd rfl e56
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · exact absurd rfl e36
                                        · exact absurd rfl e62
                                        · exact absurd rfl e55
                                      · exact absurd rfl e27
                                    · exact absurd rfl e41
                                  · exact absurd rfl e58
                                  · exact absurd rfl e54
                              · exact absurd rfl e38
                              · exact absurd rfl e37
                          · exact absurd rfl e22
                        · exact absurd rfl e39
                      · exact absurd rfl e18
                    · rcases h3 c13 with rfl | rfl | rfl
                      · rcases h3 c2 with rfl | rfl | rfl
                        · exact absurd rfl e6
                        · exact absurd rfl e9
                        · rcases h3 c14 with rfl | rfl | rfl
                          · rcases h3 c15 with rfl | rfl | rfl
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e46
                              · exact absurd rfl e34
                              · rcases h3 c10 with rfl | rfl | rfl
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · rcases h3 c21 with rfl | rfl | rfl
                                      · exact absurd rfl e60
                                      · exact absurd rfl e48
                                      · rcases h3 c1 with rfl | rfl | rfl
                                        · exact absurd rfl e4
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e56
                                          · exact absurd rfl e3
                                          · exact absurd rfl e27
                                        · exact absurd rfl e2
                                    · exact absurd rfl e35
                                    · exact absurd rfl e8
                                  · exact absurd rfl e58
                                  · exact absurd rfl e54
                                · exact absurd rfl e38
                                · exact absurd rfl e37
                            · exact absurd rfl e33
                            · exact absurd rfl e22
                          · exact absurd rfl e32
                          · exact absurd rfl e7
                      · exact absurd rfl e31
                      · exact absurd rfl e18
                    · exact absurd rfl e30
                  · exact absurd rfl e40
            · rcases h3 c29 with rfl | rfl | rfl
              · exact absurd rfl e64
              · exact absurd rfl e26
              · rcases h3 c11 with rfl | rfl | rfl
                · rcases h3 c9 with rfl | rfl | rfl
                  · exact absurd rfl e30
                  · rcases h3 c13 with rfl | rfl | rfl
                    · rcases h3 c2 with rfl | rfl | rfl
                      · exact absurd rfl e6
                      · exact absurd rfl e9
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e39
                        · exact absurd rfl e32
                        · exact absurd rfl e7
                    · exact absurd rfl e31
                    · exact absurd rfl e21
                  · rcases h3 c14 with rfl | rfl | rfl
                    · exact absurd rfl e39
                    · rcases h3 c22 with rfl | rfl | rfl
                      · exact absurd rfl e41
                      · rcases h3 c16 with rfl | rfl | rfl
                        · exact absurd rfl e40
                        · rcases h3 c26 with rfl | rfl | rfl
                          · rcases h3 c18 with rfl | rfl | rfl
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e37
                              · exact absurd rfl e38
                              · rcases h3 c15 with rfl | rfl | rfl
                                · exact absurd rfl e46
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · rcases h3 c30 with rfl | rfl | rfl
                                    · exact absurd rfl e13
                                    · rcases h3 c17 with rfl | rfl | rfl
                                      · exact absurd rfl e52
                                      · exact absurd rfl e53
                                      · rcases h3 c12 with rfl | rfl | rfl
                                        · exact absurd rfl e11
                                        · exact absurd rfl e44
                                        · exact absurd rfl e43
                                    · exact absurd rfl e24
                                  · exact absurd rfl e12
                                  · exact absurd rfl e10
                                · exact absurd rfl e22
                            · rcases h3 c15 with rfl | rfl | rfl
                              · rcases h3 c28 with rfl | rfl | rfl
                                · rcases h3 c21 with rfl | rfl | rfl
                                  · exact absurd rfl e61
                                  · exact absurd rfl e48
                                  · rcases h3 c1 with rfl | rfl | rfl
                                    · exact absurd rfl e4
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · exact absurd rfl e62
                                      · exact absurd rfl e3
                                      · exact absurd rfl e27
                                    · exact absurd rfl e2
                                · exact absurd rfl e55
                                · exact absurd rfl e36
                              · exact absurd rfl e46
                              · exact absurd rfl e22
                            · exact absurd rfl e34
                          · exact absurd rfl e50
                          · exact absurd rfl e66
                        · rcases h3 c21 with rfl | rfl | rfl
                          · rcases h3 c28 with rfl | rfl | rfl
                            · exact absurd rfl e61
                            · rcases h3 c18 with rfl | rfl | rfl
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e37
                                · exact absurd rfl e38
                                · rcases h3 c15 with rfl | rfl | rfl
                                  · exact absurd rfl e46
                                  · rcases h3 c3 with rfl | rfl | rfl
                                    · rcases h3 c30 with rfl | rfl | rfl
                                      · exact absurd rfl e13
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · exact absurd rfl e54
                                        · exact absurd rfl e58
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · rcases h3 c25 with rfl | rfl | rfl
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · exact absurd rfl e11
                                              · exact absurd rfl e44
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · rcases h3 c20 with rfl | rfl | rfl
                                                  · exact absurd rfl e51
                                                  · exact absurd rfl e59
                                                  · exact absurd rfl e47
                                                · exact absurd rfl e53
                                                · exact absurd rfl e43
                                            · exact absurd rfl e25
                                            · exact absurd rfl e57
                                          · exact absurd rfl e62
                                          · exact absurd rfl e27
                                      · exact absurd rfl e24
                                    · exact absurd rfl e12
                                    · exact absurd rfl e10
                                  · exact absurd rfl e22
                              · exact absurd rfl e55
                              · exact absurd rfl e34
                            · exact absurd rfl e36
                          · exact absurd rfl e60
                          · exact absurd rfl e48
                      · exact absurd rfl e35
                    · exact absurd rfl e32
                · exact absurd rfl e42
                · rcases h3 c16 with rfl | rfl | rfl
                  · exact absurd rfl e49
                  · rcases h3 c26 with rfl | rfl | rfl
                    · rcases h3 c9 with rfl | rfl | rfl
                      · rcases h3 c13 with rfl | rfl | rfl
                        · exact absurd rfl e31
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e32
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e33
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e34
                              · exact absurd rfl e46
                              · rcases h3 c10 with rfl | rfl | rfl
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · exact absurd rfl e10
                                  · exact absurd rfl e12
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e35
                                      · rcases h3 c23 with rfl | rfl | rfl
                                        · exact absurd rfl e56
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · exact absurd rfl e36
                                          · exact absurd rfl e62
                                          · exact absurd rfl e55
                                        · exact absurd rfl e27
                                      · exact absurd rfl e41
                                    · exact absurd rfl e58
                                    · exact absurd rfl e54
                                · exact absurd rfl e38
                                · exact absurd rfl e37
                            · exact absurd rfl e22
                          · exact absurd rfl e39
                        · exact absurd rfl e21
                      · rcases h3 c13 with rfl | rfl | rfl
                        · rcases h3 c2 with rfl | rfl | rfl
                          · exact absurd rfl e6
                          · exact absurd rfl e9
                          · rcases h3 c14 with rfl | rfl | rfl
                            · rcases h3 c15 with rfl | rfl | rfl
                              · rcases h3 c18 with rfl | rfl | rfl
                                · exact absurd rfl e46
                                · exact absurd rfl e34
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · rcases h3 c21 with rfl | rfl | rfl
                                        · exact absurd rfl e60
                                        · exact absurd rfl e48
                                        · rcases h3 c1 with rfl | rfl | rfl
                                          · exact absurd rfl e4
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · exact absurd rfl e56
                                            · exact absurd rfl e3
                                            · exact absurd rfl e27
                                          · exact absurd rfl e2
                                      · exact absurd rfl e35
                                      · exact absurd rfl e8
                                    · exact absurd rfl e58
                                    · exact absurd rfl e54
                                  · exact absurd rfl e38
                                  · exact absurd rfl e37
                              · exact absurd rfl e33
                              · exact absurd rfl e22
                            · exact absurd rfl e32
                            · exact absurd rfl e7
                        · exact absurd rfl e31
                        · exact absurd rfl e21
                      · exact absurd rfl e30
                    · exact absurd rfl e50
                    · exact absurd rfl e66
                  · exact absurd rfl e40
            · exact absurd rfl e14
    · exact absurd rfl e63
    · rcases h3 c4 with rfl | rfl | rfl
      · rcases h3 c8 with rfl | rfl | rfl
        · rcases h3 c6 with rfl | rfl | rfl
          · rcases h3 c7 with rfl | rfl | rfl
            · exact absurd rfl e14
            · rcases h3 c29 with rfl | rfl | rfl
              · rcases h3 c11 with rfl | rfl | rfl
                · rcases h3 c16 with rfl | rfl | rfl
                  · exact absurd rfl e40
                  · rcases h3 c26 with rfl | rfl | rfl
                    · exact absurd rfl e66
                    · exact absurd rfl e50
                    · rcases h3 c9 with rfl | rfl | rfl
                      · exact absurd rfl e30
                      · rcases h3 c13 with rfl | rfl | rfl
                        · exact absurd rfl e21
                        · exact absurd rfl e31
                        · rcases h3 c2 with rfl | rfl | rfl
                          · rcases h3 c14 with rfl | rfl | rfl
                            · exact absurd rfl e7
                            · exact absurd rfl e32
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e22
                              · exact absurd rfl e33
                              · rcases h3 c18 with rfl | rfl | rfl
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · exact absurd rfl e37
                                  · exact absurd rfl e38
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e54
                                    · exact absurd rfl e58
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e8
                                      · exact absurd rfl e35
                                      · rcases h3 c21 with rfl | rfl | rfl
                                        · rcases h3 c1 with rfl | rfl | rfl
                                          · exact absurd rfl e2
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · exact absurd rfl e27
                                            · exact absurd rfl e3
                                            · exact absurd rfl e56
                                          · exact absurd rfl e4
                                        · exact absurd rfl e48
                                        · exact absurd rfl e60
                                · exact absurd rfl e34
                                · exact absurd rfl e46
                          · exact absurd rfl e9
                          · exact absurd rfl e6
                      · rcases h3 c13 with rfl | rfl | rfl
                        · exact absurd rfl e21
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e39
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e22
                            · rcases h3 c18 with rfl | rfl | rfl
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e37
                                · exact absurd rfl e38
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e54
                                    · exact absurd rfl e58
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e41
                                      · rcases h3 c23 with rfl | rfl | rfl
                                        · exact absurd rfl e27
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · exact absurd rfl e55
                                          · exact absurd rfl e62
                                          · exact absurd rfl e36
                                        · exact absurd rfl e56
                                      · exact absurd rfl e35
                                  · exact absurd rfl e12
                                  · exact absurd rfl e10
                              · exact absurd rfl e46
                              · exact absurd rfl e34
                            · exact absurd rfl e33
                          · exact absurd rfl e32
                        · exact absurd rfl e31
                  · exact absurd rfl e49
                · exact absurd rfl e42
                · rcases h3 c9 with rfl | rfl | rfl
                  · rcases h3 c14 with rfl | rfl | rfl
                    · exact absurd rfl e32
                    · rcases h3 c22 with rfl | rfl | rfl
                      · exact absurd rfl e35
                      · rcases h3 c16 with rfl | rfl | rfl
                        · rcases h3 c21 with rfl | rfl | rfl
                          · exact absurd rfl e48
                          · exact absurd rfl e60
                          · rcases h3 c28 with rfl | rfl | rfl
                            · exact absurd rfl e36
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e34
                              · exact absurd rfl e55
                              · rcases h3 c10 with rfl | rfl | rfl
                                · rcases h3 c15 with rfl | rfl | rfl
                                  · exact absurd rfl e22
                                  · rcases h3 c3 with rfl | rfl | rfl
                                    · exact absurd rfl e10
                                    · exact absurd rfl e12
                                    · rcases h3 c30 with rfl | rfl | rfl
                                      · exact absurd rfl e24
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e27
                                          · exact absurd rfl e62
                                          · rcases h3 c25 with rfl | rfl | rfl
                                            · exact absurd rfl e57
                                            · exact absurd rfl e25
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · exact absurd rfl e43
                                                · exact absurd rfl e53
                                                · rcases h3 c20 with rfl | rfl | rfl
                                                  · exact absurd rfl e47
                                                  · exact absurd rfl e59
                                                  · exact absurd rfl e51
                                              · exact absurd rfl e44
                                              · exact absurd rfl e11
                                        · exact absurd rfl e58
                                        · exact absurd rfl e54
                                      · exact absurd rfl e13
                                  · exact absurd rfl e46
                                · exact absurd rfl e38
                                · exact absurd rfl e37
                            · exact absurd rfl e61
                        · rcases h3 c26 with rfl | rfl | rfl
                          · exact absurd rfl e66
                          · exact absurd rfl e50
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e34
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e22
                              · exact absurd rfl e46
                              · rcases h3 c28 with rfl | rfl | rfl
                                · exact absurd rfl e36
                                · exact absurd rfl e55
                                · rcases h3 c21 with rfl | rfl | rfl
                                  · rcases h3 c1 with rfl | rfl | rfl
                                    · exact absurd rfl e2
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · exact absurd rfl e27
                                      · exact absurd rfl e3
                                      · exact absurd rfl e62
                                    · exact absurd rfl e4
                                  · exact absurd rfl e48
                                  · exact absurd rfl e61
                            · rcases h3 c10 with rfl | rfl | rfl
                              · rcases h3 c15 with rfl | rfl | rfl
                                · exact absurd rfl e22
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · exact absurd rfl e10
                                  · exact absurd rfl e12
                                  · rcases h3 c30 with rfl | rfl | rfl
                                    · exact absurd rfl e24
                                    · rcases h3 c17 with rfl | rfl | rfl
                                      · rcases h3 c12 with rfl | rfl | rfl
                                        · exact absurd rfl e43
                                        · exact absurd rfl e44
                                        · exact absurd rfl e11
                                      · exact absurd rfl e53
                                      · exact absurd rfl e52
                                    · exact absurd rfl e13
                                · exact absurd rfl e46
                              · exact absurd rfl e38
                              · exact absurd rfl e37
                        · exact absurd rfl e40
                      · exact absurd rfl e41
                    · exact absurd rfl e39
                  · rcases h3 c13 with rfl | rfl | rfl
                    · exact absurd rfl e21
                    · exact absurd rfl e31
                    · rcases h3 c2 with rfl | rfl | rfl
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e7
                        · exact absurd rfl e32
                        · exact absurd rfl e39
                      · exact absurd rfl e9
                      · exact absurd rfl e6
                  · exact absurd rfl e30
              · exact absurd rfl e26
              · exact absurd rfl e64
            · rcases h3 c5 with rfl | rfl | rfl
              · rcases h3 c11 with rfl | rfl | rfl
                · rcases h3 c16 with rfl | rfl | rfl
                  · exact absurd rfl e40
                  · rcases h3 c9 with rfl | rfl | rfl
                    · exact absurd rfl e30
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e18
                      · exact absurd rfl e31
                      · rcases h3 c2 with rfl | rfl | rfl
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e7
                          · exact absurd rfl e32
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e22
                            · exact absurd rfl e33
                            · rcases h3 c18 with rfl | rfl | rfl
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e37
                                · exact absurd rfl e38
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e54
                                  · exact absurd rfl e58
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e8
                                    · exact absurd rfl e35
                                    · rcases h3 c21 with rfl | rfl | rfl
                                      · rcases h3 c1 with rfl | rfl | rfl
                                        · exact absurd rfl e2
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e27
                                          · exact absurd rfl e3
                                          · exact absurd rfl e56
                                        · exact absurd rfl e4
                                      · exact absurd rfl e48
                                      · exact absurd rfl e60
                              · exact absurd rfl e34
                              · exact absurd rfl e46
                        · exact absurd rfl e9
                        · exact absurd rfl e6
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e18
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e39
                        · rcases h3 c15 with rfl | rfl | rfl
                          · exact absurd rfl e22
                          · rcases h3 c18 with rfl | rfl | rfl
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e37
                              · exact absurd rfl e38
                              · rcases h3 c3 with rfl | rfl | rfl
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e54
                                  · exact absurd rfl e58
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e41
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · exact absurd rfl e27
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · exact absurd rfl e55
                                        · exact absurd rfl e62
                                        · exact absurd rfl e36
                                      · exact absurd rfl e56
                                    · exact absurd rfl e35
                                · exact absurd rfl e12
                                · exact absurd rfl e10
                            · exact absurd rfl e46
                            · exact absurd rfl e34
                          · exact absurd rfl e33
                        · exact absurd rfl e32
                      · exact absurd rfl e31
                  · exact absurd rfl e49
                · exact absurd rfl e42
                · rcases h3 c9 with rfl | rfl | rfl
                  · rcases h3 c14 with rfl | rfl | rfl
                    · exact absurd rfl e32
                    · rcases h3 c22 with rfl | rfl | rfl
                      · exact absurd rfl e35
                      · rcases h3 c25 with rfl | rfl | rfl
                        · rcases h3 c19 with rfl | rfl | rfl
                          · exact absurd rfl e57
                          · exact absurd rfl e58
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e34
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e22
                              · exact absurd rfl e46
                              · rcases h3 c23 with rfl | rfl | rfl
                                · exact absurd rfl e27
                                · rcases h3 c1 with rfl | rfl | rfl
                                  · rcases h3 c21 with rfl | rfl | rfl
                                    · exact absurd rfl e2
                                    · exact absurd rfl e60
                                    · rcases h3 c28 with rfl | rfl | rfl
                                      · exact absurd rfl e36
                                      · exact absurd rfl e55
                                      · exact absurd rfl e61
                                  · exact absurd rfl e3
                                  · exact absurd rfl e4
                                · exact absurd rfl e56
                            · exact absurd rfl e54
                        · exact absurd rfl e45
                        · exact absurd rfl e25
                      · exact absurd rfl e41
                    · exact absurd rfl e39
                  · rcases h3 c13 with rfl | rfl | rfl
                    · exact absurd rfl e18
                    · exact absurd rfl e31
                    · rcases h3 c2 with rfl | rfl | rfl
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e7
                        · exact absurd rfl e32
                        · exact absurd rfl e39
                      · exact absurd rfl e9
                      · exact absurd rfl e6
                  · exact absurd rfl e30
              · exact absurd rfl e19
              · exact absurd rfl e17
          · exact absurd rfl e23
          · rcases h3 c7 with rfl | rfl | rfl
            · exact absurd rfl e14
            · rcases h3 c29 with rfl | rfl | rfl
              · rcases h3 c30 with rfl | rfl | rfl
                · exact absurd rfl e67
                · rcases h3 c11 with rfl | rfl | rfl
                  · rcases h3 c16 with rfl | rfl | rfl
                    · exact absurd rfl e40
                    · rcases h3 c26 with rfl | rfl | rfl
                      · exact absurd rfl e66
                      · exact absurd rfl e50
                      · rcases h3 c17 with rfl | rfl | rfl
                        · rcases h3 c12 with rfl | rfl | rfl
                          · exact absurd rfl e43
                          · exact absurd rfl e44
                          · rcases h3 c3 with rfl | rfl | rfl
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e10
                              · exact absurd rfl e38
                              · rcases h3 c15 with rfl | rfl | rfl
                                · exact absurd rfl e12
                                · rcases h3 c9 with rfl | rfl | rfl
                                  · exact absurd rfl e30
                                  · exact absurd rfl e33
                                  · rcases h3 c18 with rfl | rfl | rfl
                                    · rcases h3 c14 with rfl | rfl | rfl
                                      · exact absurd rfl e39
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · exact absurd rfl e54
                                        · exact absurd rfl e58
                                        · rcases h3 c22 with rfl | rfl | rfl
                                          · exact absurd rfl e41
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · exact absurd rfl e27
                                            · rcases h3 c28 with rfl | rfl | rfl
                                              · exact absurd rfl e55
                                              · exact absurd rfl e62
                                              · exact absurd rfl e36
                                            · exact absurd rfl e56
                                          · exact absurd rfl e35
                                      · exact absurd rfl e32
                                    · exact absurd rfl e46
                                    · exact absurd rfl e34
                                · exact absurd rfl e22
                            · exact absurd rfl e13
                            · exact absurd rfl e11
                        · exact absurd rfl e53
                        · exact absurd rfl e52
                    · exact absurd rfl e49
                  · exact absurd rfl e42
                  · rcases h3 c9 with rfl | rfl | rfl
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e31
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e32
                        · rcases h3 c15 with rfl | rfl | rfl
                          · exact absurd rfl e33
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e34
                            · exact absurd rfl e46
                            · rcases h3 c10 with rfl | rfl | rfl
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e10
                                · exact absurd rfl e12
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e35
                                    · rcases h3 c25 with rfl | rfl | rfl
                                      · exact absurd rfl e57
                                      · exact absurd rfl e25
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · exact absurd rfl e36
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e27
                                          · exact absurd rfl e62
                                          · rcases h3 c12 with rfl | rfl | rfl
                                            · rcases h3 c17 with rfl | rfl | rfl
                                              · exact absurd rfl e43
                                              · exact absurd rfl e53
                                              · rcases h3 c26 with rfl | rfl | rfl
                                                · exact absurd rfl e66
                                                · rcases h3 c16 with rfl | rfl | rfl
                                                  · rcases h3 c20 with rfl | rfl | rfl
                                                    · exact absurd rfl e47
                                                    · exact absurd rfl e59
                                                    · exact absurd rfl e51
                                                  · exact absurd rfl e50
                                                  · exact absurd rfl e40
                                                · exact absurd rfl e52
                                            · exact absurd rfl e44
                                            · exact absurd rfl e11
                                        · exact absurd rfl e55
                                    · exact absurd rfl e41
                                  · exact absurd rfl e58
                                  · exact absurd rfl e54
                              · exact absurd rfl e38
                              · exact absurd rfl e37
                          · exact absurd rfl e22
                        · exact absurd rfl e39
                      · exact absurd rfl e21
                    · rcases h3 c13 with rfl | rfl | rfl
                      · rcases h3 c2 with rfl | rfl | rfl
                        · exact absurd rfl e6
                        · exact absurd rfl e9
                        · rcases h3 c14 with rfl | rfl | rfl
                          · rcases h3 c15 with rfl | rfl | rfl
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e46
                              · exact absurd rfl e34
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e12
                                · exact absurd rfl e13
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · rcases h3 c25 with rfl | rfl | rfl
                                        · exact absurd rfl e45
                                        · exact absurd rfl e25
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · rcases h3 c5 with rfl | rfl | rfl
                                            · exact absurd rfl e18
                                            · exact absurd rfl e17
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · exact absurd rfl e43
                                                · exact absurd rfl e53
                                                · rcases h3 c26 with rfl | rfl | rfl
                                                  · exact absurd rfl e66
                                                  · rcases h3 c16 with rfl | rfl | rfl
                                                    · rcases h3 c20 with rfl | rfl | rfl
                                                      · exact absurd rfl e47
                                                      · exact absurd rfl e59
                                                      · exact absurd rfl e51
                                                    · exact absurd rfl e50
                                                    · exact absurd rfl e40
                                                  · exact absurd rfl e52
                                              · exact absurd rfl e44
                                              · exact absurd rfl e11
                                          · exact absurd rfl e36
                                          · exact absurd rfl e55
                                      · exact absurd rfl e35
                                      · exact absurd rfl e8
                                    · exact absurd rfl e58
                                    · exact absurd rfl e54
                                  · exact absurd rfl e38
                                  · exact absurd rfl e10
                            · exact absurd rfl e33
                            · exact absurd rfl e22
                          · exact absurd rfl e32
                          · exact absurd rfl e7
                      · exact absurd rfl e31
                      · exact absurd rfl e21
                    · exact absurd rfl e30
                · exact absurd rfl e24
              · exact absurd rfl e26
              · exact absurd rfl e64
            · exact absurd rfl e20
        · exact absurd rfl e29
        · exact absurd rfl e28
      · exact absurd rfl e16
      · exact absurd rfl e15
  · rcases h3 c24 with rfl | rfl | rfl
    · rcases h3 c4 with rfl | rfl | rfl
      · exact absurd rfl e15
      · rcases h3 c8 with rfl | rfl | rfl
        · exact absurd rfl e28
        · rcases h3 c6 with rfl | rfl | rfl
          · rcases h3 c7 with rfl | rfl | rfl
            · exact absurd rfl e20
            · exact absurd rfl e14
            · rcases h3 c29 with rfl | rfl | rfl
              · exact absurd rfl e64
              · rcases h3 c30 with rfl | rfl | rfl
                · exact absurd rfl e24
                · exact absurd rfl e67
                · rcases h3 c11 with rfl | rfl | rfl
                  · rcases h3 c9 with rfl | rfl | rfl
                    · exact absurd rfl e30
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e21
                      · exact absurd rfl e31
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e39
                        · exact absurd rfl e32
                        · rcases h3 c15 with rfl | rfl | rfl
                          · exact absurd rfl e22
                          · exact absurd rfl e33
                          · rcases h3 c18 with rfl | rfl | rfl
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e37
                              · rcases h3 c3 with rfl | rfl | rfl
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e54
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e41
                                    · exact absurd rfl e35
                                    · rcases h3 c25 with rfl | rfl | rfl
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · exact absurd rfl e55
                                        · exact absurd rfl e36
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · rcases h3 c12 with rfl | rfl | rfl
                                            · exact absurd rfl e11
                                            · rcases h3 c17 with rfl | rfl | rfl
                                              · rcases h3 c26 with rfl | rfl | rfl
                                                · exact absurd rfl e52
                                                · exact absurd rfl e66
                                                · rcases h3 c16 with rfl | rfl | rfl
                                                  · exact absurd rfl e40
                                                  · rcases h3 c20 with rfl | rfl | rfl
                                                    · exact absurd rfl e51
                                                    · exact absurd rfl e47
                                                    · exact absurd rfl e59
                                                  · exact absurd rfl e50
                                              · exact absurd rfl e43
                                              · exact absurd rfl e53
                                            · exact absurd rfl e44
                                          · exact absurd rfl e27
                                          · exact absurd rfl e62
                                      · exact absurd rfl e57
                                      · exact absurd rfl e25
                                  · exact absurd rfl e58
                                · exact absurd rfl e10
                                · exact absurd rfl e12
                              · exact absurd rfl e38
                            · exact absurd rfl e34
                            · exact absurd rfl e46
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e21
                      · rcases h3 c2 with rfl | rfl | rfl
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e7
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e22
                            · rcases h3 c18 with rfl | rfl | rfl
                              · rcases h3 c3 with rfl | rfl | rfl
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · exact absurd rfl e10
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e54
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e8
                                      · rcases h3 c25 with rfl | rfl | rfl
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · exact absurd rfl e55
                                          · rcases h3 c5 with rfl | rfl | rfl
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · exact absurd rfl e11
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · rcases h3 c26 with rfl | rfl | rfl
                                                  · exact absurd rfl e52
                                                  · exact absurd rfl e66
                                                  · rcases h3 c16 with rfl | rfl | rfl
                                                    · exact absurd rfl e40
                                                    · rcases h3 c20 with rfl | rfl | rfl
                                                      · exact absurd rfl e51
                                                      · exact absurd rfl e47
                                                      · exact absurd rfl e59
                                                    · exact absurd rfl e50
                                                · exact absurd rfl e43
                                                · exact absurd rfl e53
                                              · exact absurd rfl e44
                                            · exact absurd rfl e18
                                            · exact absurd rfl e17
                                          · exact absurd rfl e36
                                        · exact absurd rfl e45
                                        · exact absurd rfl e25
                                      · exact absurd rfl e35
                                    · exact absurd rfl e58
                                  · exact absurd rfl e38
                                · exact absurd rfl e12
                                · exact absurd rfl e13
                              · exact absurd rfl e46
                              · exact absurd rfl e34
                            · exact absurd rfl e33
                          · exact absurd rfl e32
                        · exact absurd rfl e6
                        · exact absurd rfl e9
                      · exact absurd rfl e31
                  · rcases h3 c16 with rfl | rfl | rfl
                    · exact absurd rfl e49
                    · exact absurd rfl e40
                    · rcases h3 c26 with rfl | rfl | rfl
                      · rcases h3 c17 with rfl | rfl | rfl
                        · exact absurd rfl e52
                        · rcases h3 c12 with rfl | rfl | rfl
                          · rcases h3 c3 with rfl | rfl | rfl
                            · exact absurd rfl e11
                            · rcases h3 c10 with rfl | rfl | rfl
                              · rcases h3 c15 with rfl | rfl | rfl
                                · exact absurd rfl e22
                                · exact absurd rfl e12
                                · rcases h3 c9 with rfl | rfl | rfl
                                  · rcases h3 c18 with rfl | rfl | rfl
                                    · exact absurd rfl e34
                                    · rcases h3 c14 with rfl | rfl | rfl
                                      · exact absurd rfl e32
                                      · exact absurd rfl e39
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · rcases h3 c22 with rfl | rfl | rfl
                                          · exact absurd rfl e35
                                          · exact absurd rfl e41
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · exact absurd rfl e56
                                            · exact absurd rfl e27
                                            · rcases h3 c28 with rfl | rfl | rfl
                                              · exact absurd rfl e36
                                              · exact absurd rfl e55
                                              · exact absurd rfl e62
                                        · exact absurd rfl e54
                                        · exact absurd rfl e58
                                    · exact absurd rfl e46
                                  · exact absurd rfl e30
                                  · exact absurd rfl e33
                              · exact absurd rfl e10
                              · exact absurd rfl e38
                            · exact absurd rfl e13
                          · exact absurd rfl e43
                          · exact absurd rfl e44
                        · exact absurd rfl e53
                      · exact absurd rfl e66
                      · exact absurd rfl e50
                  · exact absurd rfl e42
              · exact absurd rfl e26
          · rcases h3 c7 with rfl | rfl | rfl
            · rcases h3 c5 with rfl | rfl | rfl
              · exact absurd rfl e17
              · rcases h3 c11 with rfl | rfl | rfl
                · rcases h3 c9 with rfl | rfl | rfl
                  · exact absurd rfl e30
                  · rcases h3 c14 with rfl | rfl | rfl
                    · exact absurd rfl e39
                    · exact absurd rfl e32
                    · rcases h3 c22 with rfl | rfl | rfl
                      · exact absurd rfl e41
                      · exact absurd rfl e35
                      · rcases h3 c25 with rfl | rfl | rfl
                        · exact absurd rfl e25
                        · rcases h3 c19 with rfl | rfl | rfl
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e54
                            · exact absurd rfl e34
                            · rcases h3 c15 with rfl | rfl | rfl
                              · rcases h3 c23 with rfl | rfl | rfl
                                · exact absurd rfl e56
                                · exact absurd rfl e27
                                · rcases h3 c1 with rfl | rfl | rfl
                                  · exact absurd rfl e4
                                  · rcases h3 c21 with rfl | rfl | rfl
                                    · rcases h3 c28 with rfl | rfl | rfl
                                      · exact absurd rfl e61
                                      · exact absurd rfl e36
                                      · exact absurd rfl e55
                                    · exact absurd rfl e2
                                    · exact absurd rfl e60
                                  · exact absurd rfl e3
                              · exact absurd rfl e22
                              · exact absurd rfl e46
                          · exact absurd rfl e57
                          · exact absurd rfl e58
                        · exact absurd rfl e45
                  · rcases h3 c13 with rfl | rfl | rfl
                    · rcases h3 c2 with rfl | rfl | rfl
                      · exact absurd rfl e6
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e39
                        · exact absurd rfl e7
                        · exact absurd rfl e32
                      · exact absurd rfl e9
                    · exact absurd rfl e18
                    · exact absurd rfl e31
                · rcases h3 c16 with rfl | rfl | rfl
                  · exact absurd rfl e49
                  · exact absurd rfl e40
                  · rcases h3 c9 with rfl | rfl | rfl
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e31
                      · exact absurd rfl e18
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e32
                        · exact absurd rfl e39
                        · rcases h3 c15 with rfl | rfl | rfl
                          · exact absurd rfl e33
                          · exact absurd rfl e22
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e34
                            · rcases h3 c10 with rfl | rfl | rfl
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e10
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e35
                                    · exact absurd rfl e41
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · exact absurd rfl e56
                                      · exact absurd rfl e27
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · exact absurd rfl e36
                                        · exact absurd rfl e55
                                        · exact absurd rfl e62
                                  · exact absurd rfl e54
                                  · exact absurd rfl e58
                                · exact absurd rfl e12
                              · exact absurd rfl e37
                              · exact absurd rfl e38
                            · exact absurd rfl e46
                    · exact absurd rfl e30
                    · rcases h3 c13 with rfl | rfl | rfl
                      · rcases h3 c2 with rfl | rfl | rfl
                        · exact absurd rfl e6
                        · rcases h3 c14 with rfl | rfl | rfl
                          · rcases h3 c15 with rfl | rfl | rfl
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e46
                              · rcases h3 c10 with rfl | rfl | rfl
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · rcases h3 c21 with rfl | rfl | rfl
                                      · exact absurd rfl e60
                                      · rcases h3 c1 with rfl | rfl | rfl
                                        · exact absurd rfl e4
                                        · exact absurd rfl e2
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e56
                                          · exact absurd rfl e27
                                          · exact absurd rfl e3
                                      · exact absurd rfl e48
                                    · exact absurd rfl e8
                                    · exact absurd rfl e35
                                  · exact absurd rfl e54
                                  · exact absurd rfl e58
                                · exact absurd rfl e37
                                · exact absurd rfl e38
                              · exact absurd rfl e34
                            · exact absurd rfl e22
                            · exact absurd rfl e33
                          · exact absurd rfl e7
                          · exact absurd rfl e32
                        · exact absurd rfl e9
                      · exact absurd rfl e18
                      · exact absurd rfl e31
                · exact absurd rfl e42
              · exact absurd rfl e19
            · exact absurd rfl e14
            · rcases h3 c29 with rfl | rfl | rfl
              · exact absurd rfl e64
              · rcases h3 c11 with rfl | rfl | rfl
                · rcases h3 c9 with rfl | rfl | rfl
                  · exact absurd rfl e30
                  · rcases h3 c14 with rfl | rfl | rfl
                    · exact absurd rfl e39
                    · exact absurd rfl e32
                    · rcases h3 c22 with rfl | rfl | rfl
                      · exact absurd rfl e41
                      · exact absurd rfl e35
                      · rcases h3 c16 with rfl | rfl | rfl
                        · exact absurd rfl e40
                        · rcases h3 c21 with rfl | rfl | rfl
                          · rcases h3 c28 with rfl | rfl | rfl
                            · exact absurd rfl e61
                            · exact absurd rfl e36
                            · rcases h3 c18 with rfl | rfl | rfl
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e37
                                · rcases h3 c15 with rfl | rfl | rfl
                                  · exact absurd rfl e46
                                  · exact absurd rfl e22
                                  · rcases h3 c3 with rfl | rfl | rfl
                                    · rcases h3 c30 with rfl | rfl | rfl
                                      · exact absurd rfl e13
                                      · exact absurd rfl e24
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · exact absurd rfl e54
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · rcases h3 c25 with rfl | rfl | rfl
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · exact absurd rfl e11
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · rcases h3 c20 with rfl | rfl | rfl
                                                  · exact absurd rfl e51
                                                  · exact absurd rfl e47
                                                  · exact absurd rfl e59
                                                · exact absurd rfl e43
                                                · exact absurd rfl e53
                                              · exact absurd rfl e44
                                            · exact absurd rfl e57
                                            · exact absurd rfl e25
                                          · exact absurd rfl e27
                                          · exact absurd rfl e62
                                        · exact absurd rfl e58
                                    · exact absurd rfl e10
                                    · exact absurd rfl e12
                                · exact absurd rfl e38
                              · exact absurd rfl e34
                              · exact absurd rfl e55
                          · exact absurd rfl e48
                          · exact absurd rfl e60
                        · rcases h3 c26 with rfl | rfl | rfl
                          · rcases h3 c18 with rfl | rfl | rfl
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e37
                              · rcases h3 c15 with rfl | rfl | rfl
                                · exact absurd rfl e46
                                · exact absurd rfl e22
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · rcases h3 c30 with rfl | rfl | rfl
                                    · exact absurd rfl e13
                                    · exact absurd rfl e24
                                    · rcases h3 c17 with rfl | rfl | rfl
                                      · exact absurd rfl e52
                                      · rcases h3 c12 with rfl | rfl | rfl
                                        · exact absurd rfl e11
                                        · exact absurd rfl e43
                                        · exact absurd rfl e44
                                      · exact absurd rfl e53
                                  · exact absurd rfl e10
                                  · exact absurd rfl e12
                              · exact absurd rfl e38
                            · exact absurd rfl e34
                            · rcases h3 c15 with rfl | rfl | rfl
                              · rcases h3 c28 with rfl | rfl | rfl
                                · rcases h3 c21 with rfl | rfl | rfl
                                  · exact absurd rfl e61
                                  · rcases h3 c1 with rfl | rfl | rfl
                                    · exact absurd rfl e4
                                    · exact absurd rfl e2
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · exact absurd rfl e62
                                      · exact absurd rfl e27
                                      · exact absurd rfl e3
                                  · exact absurd rfl e48
                                · exact absurd rfl e36
                                · exact absurd rfl e55
                              · exact absurd rfl e22
                              · exact absurd rfl e46
                          · exact absurd rfl e66
                          · exact absurd rfl e50
                  · rcases h3 c13 with rfl | rfl | rfl
                    · rcases h3 c2 with rfl | rfl | rfl
                      · exact absurd rfl e6
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e39
                        · exact absurd rfl e7
                        · exact absurd rfl e32
                      · exact absurd rfl e9
                    · exact absurd rfl e21
                    · exact absurd rfl e31
                · rcases h3 c16 with rfl | rfl | rfl
                  · exact absurd rfl e49
                  · exact absurd rfl e40
                  · rcases h3 c26 with rfl | rfl | rfl
                    · rcases h3 c9 with rfl | rfl | rfl
                      · rcases h3 c13 with rfl | rfl | rfl
                        · exact absurd rfl e31
                        · exact absurd rfl e21
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e32
                          · exact absurd rfl e39
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e33
                            · exact absurd rfl e22
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e34
                              · rcases h3 c10 with rfl | rfl | rfl
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · exact absurd rfl e10
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e35
                                      · exact absurd rfl e41
                                      · rcases h3 c23 with rfl | rfl | rfl
                                        · exact absurd rfl e56
                                        · exact absurd rfl e27
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · exact absurd rfl e36
                                          · exact absurd rfl e55
                                          · exact absurd rfl e62
                                    · exact absurd rfl e54
                                    · exact absurd rfl e58
                                  · exact absurd rfl e12
                                · exact absurd rfl e37
                                · exact absurd rfl e38
                              · exact absurd rfl e46
                      · exact absurd rfl e30
                      · rcases h3 c13 with rfl | rfl | rfl
                        · rcases h3 c2 with rfl | rfl | rfl
                          · exact absurd rfl e6
                          · rcases h3 c14 with rfl | rfl | rfl
                            · rcases h3 c15 with rfl | rfl | rfl
                              · rcases h3 c18 with rfl | rfl | rfl
                                · exact absurd rfl e46
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · rcases h3 c21 with rfl | rfl | rfl
                                        · exact absurd rfl e60
                                        · rcases h3 c1 with rfl | rfl | rfl
                                          · exact absurd rfl e4
                                          · exact absurd rfl e2
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · exact absurd rfl e56
                                            · exact absurd rfl e27
                                            · exact absurd rfl e3
                                        · exact absurd rfl e48
                                      · exact absurd rfl e8
                                      · exact absurd rfl e35
                                    · exact absurd rfl e54
                                    · exact absurd rfl e58
                                  · exact absurd rfl e37
                                  · exact absurd rfl e38
                                · exact absurd rfl e34
                              · exact absurd rfl e22
                              · exact absurd rfl e33
                            · exact absurd rfl e7
                            · exact absurd rfl e32
                          · exact absurd rfl e9
                        · exact absurd rfl e21
                        · exact absurd rfl e31
                    · exact absurd rfl e66
                    · exact absurd rfl e50
                · exact absurd rfl e42
              · exact absurd rfl e26
          · exact absurd rfl e23
        · exact absurd rfl e29
      · exact absurd rfl e16
    · rcases h3 c4 with rfl | rfl | rfl
      · rcases h3 c8 with rfl | rfl | rfl
        · rcases h3 c6 with rfl | rfl | rfl
          · rcases h3 c7 with rfl | rfl | rfl
            · exact absurd rfl e14
            · rcases h3 c5 with rfl | rfl | rfl
              · rcases h3 c11 with rfl | rfl | rfl
                · rcases h3 c16 with rfl | rfl | rfl
                  · exact absurd rfl e40
                  · exact absurd rfl e49
                  · rcases h3 c9 with rfl | rfl | rfl
                    · exact absurd rfl e30
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e18
                      · exact absurd rfl e31
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e39
                        · exact absurd rfl e32
                        · rcases h3 c15 with rfl | rfl | rfl
                          · exact absurd rfl e22
                          · exact absurd rfl e33
                          · rcases h3 c18 with rfl | rfl | rfl
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e37
                              · rcases h3 c3 with rfl | rfl | rfl
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e54
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e41
                                    · exact absurd rfl e35
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · exact absurd rfl e27
                                      · exact absurd rfl e56
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · exact absurd rfl e55
                                        · exact absurd rfl e36
                                        · exact absurd rfl e62
                                  · exact absurd rfl e58
                                · exact absurd rfl e10
                                · exact absurd rfl e12
                              · exact absurd rfl e38
                            · exact absurd rfl e34
                            · exact absurd rfl e46
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e18
                      · rcases h3 c2 with rfl | rfl | rfl
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e7
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e22
                            · rcases h3 c18 with rfl | rfl | rfl
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e37
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · exact absurd rfl e54
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e8
                                    · rcases h3 c21 with rfl | rfl | rfl
                                      · rcases h3 c1 with rfl | rfl | rfl
                                        · exact absurd rfl e2
                                        · exact absurd rfl e4
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e27
                                          · exact absurd rfl e56
                                          · exact absurd rfl e3
                                      · exact absurd rfl e60
                                      · exact absurd rfl e48
                                    · exact absurd rfl e35
                                  · exact absurd rfl e58
                                · exact absurd rfl e38
                              · exact absurd rfl e46
                              · exact absurd rfl e34
                            · exact absurd rfl e33
                          · exact absurd rfl e32
                        · exact absurd rfl e6
                        · exact absurd rfl e9
                      · exact absurd rfl e31
                · rcases h3 c9 with rfl | rfl | rfl
                  · rcases h3 c14 with rfl | rfl | rfl
                    · exact absurd rfl e32
                    · exact absurd rfl e39
                    · rcases h3 c22 with rfl | rfl | rfl
                      · exact absurd rfl e35
                      · exact absurd rfl e41
                      · rcases h3 c25 with rfl | rfl | rfl
                        · rcases h3 c19 with rfl | rfl | rfl
                          · exact absurd rfl e57
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e34
                            · exact absurd rfl e54
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e22
                              · rcases h3 c23 with rfl | rfl | rfl
                                · exact absurd rfl e27
                                · exact absurd rfl e56
                                · rcases h3 c1 with rfl | rfl | rfl
                                  · rcases h3 c21 with rfl | rfl | rfl
                                    · exact absurd rfl e2
                                    · rcases h3 c28 with rfl | rfl | rfl
                                      · exact absurd rfl e36
                                      · exact absurd rfl e61
                                      · exact absurd rfl e55
                                    · exact absurd rfl e60
                                  · exact absurd rfl e4
                                  · exact absurd rfl e3
                              · exact absurd rfl e46
                          · exact absurd rfl e58
                        · exact absurd rfl e25
                        · exact absurd rfl e45
                  · exact absurd rfl e30
                  · rcases h3 c13 with rfl | rfl | rfl
                    · exact absurd rfl e18
                    · rcases h3 c2 with rfl | rfl | rfl
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e7
                        · exact absurd rfl e39
                        · exact absurd rfl e32
                      · exact absurd rfl e6
                      · exact absurd rfl e9
                    · exact absurd rfl e31
                · exact absurd rfl e42
              · exact absurd rfl e17
              · exact absurd rfl e19
            · rcases h3 c29 with rfl | rfl | rfl
              · rcases h3 c11 with rfl | rfl | rfl
                · rcases h3 c16 with rfl | rfl | rfl
                  · exact absurd rfl e40
                  · exact absurd rfl e49
                  · rcases h3 c26 with rfl | rfl | rfl
                    · exact absurd rfl e66
                    · rcases h3 c9 with rfl | rfl | rfl
                      · exact absurd rfl e30
                      · rcases h3 c13 with rfl | rfl | rfl
                        · exact absurd rfl e21
                        · exact absurd rfl e31
                        · rcases h3 c14 with rfl | rfl | rfl
                          · exact absurd rfl e39
                          · exact absurd rfl e32
                          · rcases h3 c15 with rfl | rfl | rfl
                            · exact absurd rfl e22
                            · exact absurd rfl e33
                            · rcases h3 c18 with rfl | rfl | rfl
                              · rcases h3 c10 with rfl | rfl | rfl
                                · exact absurd rfl e37
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e54
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e41
                                      · exact absurd rfl e35
                                      · rcases h3 c23 with rfl | rfl | rfl
                                        · exact absurd rfl e27
                                        · exact absurd rfl e56
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · exact absurd rfl e55
                                          · exact absurd rfl e36
                                          · exact absurd rfl e62
                                    · exact absurd rfl e58
                                  · exact absurd rfl e10
                                  · exact absurd rfl e12
                                · exact absurd rfl e38
                              · exact absurd rfl e34
                              · exact absurd rfl e46
                      · rcases h3 c13 with rfl | rfl | rfl
                        · exact absurd rfl e21
                        · rcases h3 c2 with rfl | rfl | rfl
                          · rcases h3 c14 with rfl | rfl | rfl
                            · exact absurd rfl e7
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e22
                              · rcases h3 c18 with rfl | rfl | rfl
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · exact absurd rfl e37
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · exact absurd rfl e54
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · exact absurd rfl e8
                                      · rcases h3 c21 with rfl | rfl | rfl
                                        · rcases h3 c1 with rfl | rfl | rfl
                                          · exact absurd rfl e2
                                          · exact absurd rfl e4
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · exact absurd rfl e27
                                            · exact absurd rfl e56
                                            · exact absurd rfl e3
                                        · exact absurd rfl e60
                                        · exact absurd rfl e48
                                      · exact absurd rfl e35
                                    · exact absurd rfl e58
                                  · exact absurd rfl e38
                                · exact absurd rfl e46
                                · exact absurd rfl e34
                              · exact absurd rfl e33
                            · exact absurd rfl e32
                          · exact absurd rfl e6
                          · exact absurd rfl e9
                        · exact absurd rfl e31
                    · exact absurd rfl e50
                · rcases h3 c9 with rfl | rfl | rfl
                  · rcases h3 c14 with rfl | rfl | rfl
                    · exact absurd rfl e32
                    · exact absurd rfl e39
                    · rcases h3 c22 with rfl | rfl | rfl
                      · exact absurd rfl e35
                      · exact absurd rfl e41
                      · rcases h3 c16 with rfl | rfl | rfl
                        · rcases h3 c21 with rfl | rfl | rfl
                          · exact absurd rfl e48
                          · rcases h3 c28 with rfl | rfl | rfl
                            · exact absurd rfl e36
                            · exact absurd rfl e61
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e34
                              · rcases h3 c10 with rfl | rfl | rfl
                                · rcases h3 c15 with rfl | rfl | rfl
                                  · exact absurd rfl e22
                                  · exact absurd rfl e46
                                  · rcases h3 c3 with rfl | rfl | rfl
                                    · exact absurd rfl e10
                                    · rcases h3 c30 with rfl | rfl | rfl
                                      · exact absurd rfl e24
                                      · exact absurd rfl e13
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e27
                                          · rcases h3 c25 with rfl | rfl | rfl
                                            · exact absurd rfl e57
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · exact absurd rfl e43
                                                · rcases h3 c20 with rfl | rfl | rfl
                                                  · exact absurd rfl e47
                                                  · exact absurd rfl e51
                                                  · exact absurd rfl e59
                                                · exact absurd rfl e53
                                              · exact absurd rfl e11
                                              · exact absurd rfl e44
                                            · exact absurd rfl e25
                                          · exact absurd rfl e62
                                        · exact absurd rfl e54
                                        · exact absurd rfl e58
                                    · exact absurd rfl e12
                                · exact absurd rfl e37
                                · exact absurd rfl e38
                              · exact absurd rfl e55
                          · exact absurd rfl e60
                        · exact absurd rfl e40
                        · rcases h3 c26 with rfl | rfl | rfl
                          · exact absurd rfl e66
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e34
                            · rcases h3 c10 with rfl | rfl | rfl
                              · rcases h3 c15 with rfl | rfl | rfl
                                · exact absurd rfl e22
                                · exact absurd rfl e46
                                · rcases h3 c3 with rfl | rfl | rfl
                                  · exact absurd rfl e10
                                  · rcases h3 c30 with rfl | rfl | rfl
                                    · exact absurd rfl e24
                                    · exact absurd rfl e13
                                    · rcases h3 c17 with rfl | rfl | rfl
                                      · rcases h3 c12 with rfl | rfl | rfl
                                        · exact absurd rfl e43
                                        · exact absurd rfl e11
                                        · exact absurd rfl e44
                                      · exact absurd rfl e52
                                      · exact absurd rfl e53
                                  · exact absurd rfl e12
                              · exact absurd rfl e37
                              · exact absurd rfl e38
                            · rcases h3 c15 with rfl | rfl | rfl
                              · exact absurd rfl e22
                              · rcases h3 c28 with rfl | rfl | rfl
                                · exact absurd rfl e36
                                · rcases h3 c21 with rfl | rfl | rfl
                                  · rcases h3 c1 with rfl | rfl | rfl
                                    · exact absurd rfl e2
                                    · exact absurd rfl e4
                                    · rcases h3 c23 with rfl | rfl | rfl
                                      · exact absurd rfl e27
                                      · exact absurd rfl e62
                                      · exact absurd rfl e3
                                  · exact absurd rfl e61
                                  · exact absurd rfl e48
                                · exact absurd rfl e55
                              · exact absurd rfl e46
                          · exact absurd rfl e50
                  · exact absurd rfl e30
                  · rcases h3 c13 with rfl | rfl | rfl
                    · exact absurd rfl e21
                    · rcases h3 c2 with rfl | rfl | rfl
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e7
                        · exact absurd rfl e39
                        · exact absurd rfl e32
                      · exact absurd rfl e6
                      · exact absurd rfl e9
                    · exact absurd rfl e31
                · exact absurd rfl e42
              · exact absurd rfl e64
              · exact absurd rfl e26
          · rcases h3 c7 with rfl | rfl | rfl
            · exact absurd rfl e14
            · exact absurd rfl e20
            · rcases h3 c29 with rfl | rfl | rfl
              · rcases h3 c30 with rfl | rfl | rfl
                · exact absurd rfl e67
                · exact absurd rfl e24
                · rcases h3 c11 with rfl | rfl | rfl
                  · rcases h3 c16 with rfl | rfl | rfl
                    · exact absurd rfl e40
                    · exact absurd rfl e49
                    · rcases h3 c26 with rfl | rfl | rfl
                      · exact absurd rfl e66
                      · rcases h3 c17 with rfl | rfl | rfl
                        · rcases h3 c12 with rfl | rfl | rfl
                          · exact absurd rfl e43
                          · rcases h3 c3 with rfl | rfl | rfl
                            · rcases h3 c10 with rfl | rfl | rfl
                              · exact absurd rfl e10
                              · rcases h3 c15 with rfl | rfl | rfl
                                · exact absurd rfl e12
                                · exact absurd rfl e22
                                · rcases h3 c9 with rfl | rfl | rfl
                                  · exact absurd rfl e30
                                  · rcases h3 c18 with rfl | rfl | rfl
                                    · rcases h3 c14 with rfl | rfl | rfl
                                      · exact absurd rfl e39
                                      · exact absurd rfl e32
                                      · rcases h3 c19 with rfl | rfl | rfl
                                        · exact absurd rfl e54
                                        · rcases h3 c22 with rfl | rfl | rfl
                                          · exact absurd rfl e41
                                          · exact absurd rfl e35
                                          · rcases h3 c23 with rfl | rfl | rfl
                                            · exact absurd rfl e27
                                            · exact absurd rfl e56
                                            · rcases h3 c28 with rfl | rfl | rfl
                                              · exact absurd rfl e55
                                              · exact absurd rfl e36
                                              · exact absurd rfl e62
                                        · exact absurd rfl e58
                                    · exact absurd rfl e34
                                    · exact absurd rfl e46
                                  · exact absurd rfl e33
                              · exact absurd rfl e38
                            · exact absurd rfl e11
                            · exact absurd rfl e13
                          · exact absurd rfl e44
                        · exact absurd rfl e52
                        · exact absurd rfl e53
                      · exact absurd rfl e50
                  · rcases h3 c9 with rfl | rfl | rfl
                    · rcases h3 c13 with rfl | rfl | rfl
                      · exact absurd rfl e31
                      · exact absurd rfl e21
                      · rcases h3 c14 with rfl | rfl | rfl
                        · exact absurd rfl e32
                        · exact absurd rfl e39
                        · rcases h3 c15 with rfl | rfl | rfl
                          · exact absurd rfl e33
                          · exact absurd rfl e22
                          · rcases h3 c18 with rfl | rfl | rfl
                            · exact absurd rfl e34
                            · rcases h3 c10 with rfl | rfl | rfl
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e10
                                · rcases h3 c19 with rfl | rfl | rfl
                                  · rcases h3 c22 with rfl | rfl | rfl
                                    · exact absurd rfl e35
                                    · exact absurd rfl e41
                                    · rcases h3 c25 with rfl | rfl | rfl
                                      · exact absurd rfl e57
                                      · rcases h3 c28 with rfl | rfl | rfl
                                        · exact absurd rfl e36
                                        · exact absurd rfl e55
                                        · rcases h3 c23 with rfl | rfl | rfl
                                          · exact absurd rfl e27
                                          · rcases h3 c12 with rfl | rfl | rfl
                                            · rcases h3 c17 with rfl | rfl | rfl
                                              · exact absurd rfl e43
                                              · rcases h3 c26 with rfl | rfl | rfl
                                                · exact absurd rfl e66
                                                · exact absurd rfl e52
                                                · rcases h3 c16 with rfl | rfl | rfl
                                                  · rcases h3 c20 with rfl | rfl | rfl
                                                    · exact absurd rfl e47
                                                    · exact absurd rfl e51
                                                    · exact absurd rfl e59
                                                  · exact absurd rfl e40
                                                  · exact absurd rfl e50
                                              · exact absurd rfl e53
                                            · exact absurd rfl e11
                                            · exact absurd rfl e44
                                          · exact absurd rfl e62
                                      · exact absurd rfl e25
                                  · exact absurd rfl e54
                                  · exact absurd rfl e58
                                · exact absurd rfl e12
                              · exact absurd rfl e37
                              · exact absurd rfl e38
                            · exact absurd rfl e46
                    · exact absurd rfl e30
                    · rcases h3 c13 with rfl | rfl | rfl
                      · rcases h3 c2 with rfl | rfl | rfl
                        · exact absurd rfl e6
                        · rcases h3 c14 with rfl | rfl | rfl
                          · rcases h3 c15 with rfl | rfl | rfl
                            · rcases h3 c18 with rfl | rfl | rfl
                              · exact absurd rfl e46
                              · rcases h3 c3 with rfl | rfl | rfl
                                · exact absurd rfl e12
                                · rcases h3 c10 with rfl | rfl | rfl
                                  · rcases h3 c19 with rfl | rfl | rfl
                                    · rcases h3 c22 with rfl | rfl | rfl
                                      · rcases h3 c25 with rfl | rfl | rfl
                                        · exact absurd rfl e45
                                        · rcases h3 c28 with rfl | rfl | rfl
                                          · rcases h3 c5 with rfl | rfl | rfl
                                            · exact absurd rfl e18
                                            · rcases h3 c12 with rfl | rfl | rfl
                                              · rcases h3 c17 with rfl | rfl | rfl
                                                · exact absurd rfl e43
                                                · rcases h3 c26 with rfl | rfl | rfl
                                                  · exact absurd rfl e66
                                                  · exact absurd rfl e52
                                                  · rcases h3 c16 with rfl | rfl | rfl
                                                    · rcases h3 c20 with rfl | rfl | rfl
                                                      · exact absurd rfl e47
                                                      · exact absurd rfl e51
                                                      · exact absurd rfl e59
                                                    · exact absurd rfl e40
                                                    · exact absurd rfl e50
                                                · exact absurd rfl e53
                                              · exact absurd rfl e11
                                              · exact absurd rfl e44
                                            · exact absurd rfl e17
                                          · exact absurd rfl e55
                                          · exact absurd rfl e36
                                        · exact absurd rfl e25
                                      · exact absurd rfl e8
                                      · exact absurd rfl e35
                                    · exact absurd rfl e54
                                    · exact absurd rfl e58
                                  · exact absurd rfl e10
                                  · exact absurd rfl e38
                                · exact absurd rfl e13
                              · exact absurd rfl e34
                            · exact absurd rfl e22
                            · exact absurd rfl e33
                          · exact absurd rfl e7
                          · exact absurd rfl e32
                        · exact absurd rfl e9
                      · exact absurd rfl e21
                      · exact absurd rfl e31
                  · exact absurd rfl e42
              · exact absurd rfl e64
              · exact absurd rfl e26
          · exact absurd rfl e23
        · exact absurd rfl e28
        · exact absurd rfl e29
      · exact absurd rfl e15
      · exact absurd rfl e16
    · exact absurd rfl e63
