import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27413_aux
theorem key : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

set_option maxHeartbeats 0 in
theorem main : ∀ col : ℕ → Fin 3, col 0 = 0 → col 20 = 1 →
    (∀ e ∈ ([(0, 3), (0, 7), (0, 20), (0, 24), (1, 4), (1, 8), (1, 33), (2, 6), (2, 8), (2, 10), (2, 23), (2, 33), (3, 13), (3, 21), (3, 31), (4, 5), (4, 22), (4, 30), (5, 9), (5, 13), (5, 33), (6, 10), (7, 11), (7, 12), (7, 21), (8, 16), (8, 19), (8, 22), (9, 11), (9, 24), (9, 29), (11, 17), (11, 34), (12, 14), (12, 17), (12, 20), (13, 24), (13, 30), (14, 15), (14, 25), (14, 26), (15, 17), (15, 23), (15, 27), (16, 27), (16, 32), (17, 29), (18, 28), (18, 29), (19, 23), (19, 27), (20, 26), (20, 34), (21, 26), (21, 34), (22, 32), (23, 29), (24, 34), (25, 27), (25, 31), (25, 32), (26, 31), (28, 29), (29, 33), (30, 31), (30, 32)] : List (ℕ × ℕ)), col e.1 ≠ col e.2) → False := by
  intro col h0 h20 hcol
  have e0 : col 0 ≠ col 3 := hcol (0, 3) (by simp)
  have e1 : col 0 ≠ col 7 := hcol (0, 7) (by simp)
  have e2 : col 0 ≠ col 20 := hcol (0, 20) (by simp)
  have e3 : col 0 ≠ col 24 := hcol (0, 24) (by simp)
  have e4 : col 1 ≠ col 4 := hcol (1, 4) (by simp)
  have e5 : col 1 ≠ col 8 := hcol (1, 8) (by simp)
  have e6 : col 1 ≠ col 33 := hcol (1, 33) (by simp)
  have e8 : col 2 ≠ col 8 := hcol (2, 8) (by simp)
  have e10 : col 2 ≠ col 23 := hcol (2, 23) (by simp)
  have e11 : col 2 ≠ col 33 := hcol (2, 33) (by simp)
  have e12 : col 3 ≠ col 13 := hcol (3, 13) (by simp)
  have e13 : col 3 ≠ col 21 := hcol (3, 21) (by simp)
  have e14 : col 3 ≠ col 31 := hcol (3, 31) (by simp)
  have e15 : col 4 ≠ col 5 := hcol (4, 5) (by simp)
  have e16 : col 4 ≠ col 22 := hcol (4, 22) (by simp)
  have e17 : col 4 ≠ col 30 := hcol (4, 30) (by simp)
  have e18 : col 5 ≠ col 9 := hcol (5, 9) (by simp)
  have e19 : col 5 ≠ col 13 := hcol (5, 13) (by simp)
  have e20 : col 5 ≠ col 33 := hcol (5, 33) (by simp)
  have e22 : col 7 ≠ col 11 := hcol (7, 11) (by simp)
  have e23 : col 7 ≠ col 12 := hcol (7, 12) (by simp)
  have e24 : col 7 ≠ col 21 := hcol (7, 21) (by simp)
  have e25 : col 8 ≠ col 16 := hcol (8, 16) (by simp)
  have e26 : col 8 ≠ col 19 := hcol (8, 19) (by simp)
  have e27 : col 8 ≠ col 22 := hcol (8, 22) (by simp)
  have e28 : col 9 ≠ col 11 := hcol (9, 11) (by simp)
  have e29 : col 9 ≠ col 24 := hcol (9, 24) (by simp)
  have e30 : col 9 ≠ col 29 := hcol (9, 29) (by simp)
  have e31 : col 11 ≠ col 17 := hcol (11, 17) (by simp)
  have e32 : col 11 ≠ col 34 := hcol (11, 34) (by simp)
  have e33 : col 12 ≠ col 14 := hcol (12, 14) (by simp)
  have e34 : col 12 ≠ col 17 := hcol (12, 17) (by simp)
  have e35 : col 12 ≠ col 20 := hcol (12, 20) (by simp)
  have e36 : col 13 ≠ col 24 := hcol (13, 24) (by simp)
  have e37 : col 13 ≠ col 30 := hcol (13, 30) (by simp)
  have e38 : col 14 ≠ col 15 := hcol (14, 15) (by simp)
  have e39 : col 14 ≠ col 25 := hcol (14, 25) (by simp)
  have e40 : col 14 ≠ col 26 := hcol (14, 26) (by simp)
  have e41 : col 15 ≠ col 17 := hcol (15, 17) (by simp)
  have e42 : col 15 ≠ col 23 := hcol (15, 23) (by simp)
  have e43 : col 15 ≠ col 27 := hcol (15, 27) (by simp)
  have e44 : col 16 ≠ col 27 := hcol (16, 27) (by simp)
  have e45 : col 16 ≠ col 32 := hcol (16, 32) (by simp)
  have e46 : col 17 ≠ col 29 := hcol (17, 29) (by simp)
  have e49 : col 19 ≠ col 23 := hcol (19, 23) (by simp)
  have e50 : col 19 ≠ col 27 := hcol (19, 27) (by simp)
  have e51 : col 20 ≠ col 26 := hcol (20, 26) (by simp)
  have e52 : col 20 ≠ col 34 := hcol (20, 34) (by simp)
  have e53 : col 21 ≠ col 26 := hcol (21, 26) (by simp)
  have e54 : col 21 ≠ col 34 := hcol (21, 34) (by simp)
  have e55 : col 22 ≠ col 32 := hcol (22, 32) (by simp)
  have e56 : col 23 ≠ col 29 := hcol (23, 29) (by simp)
  have e57 : col 24 ≠ col 34 := hcol (24, 34) (by simp)
  have e58 : col 25 ≠ col 27 := hcol (25, 27) (by simp)
  have e59 : col 25 ≠ col 31 := hcol (25, 31) (by simp)
  have e60 : col 25 ≠ col 32 := hcol (25, 32) (by simp)
  have e61 : col 26 ≠ col 31 := hcol (26, 31) (by simp)
  have e63 : col 29 ≠ col 33 := hcol (29, 33) (by simp)
  have e64 : col 30 ≠ col 31 := hcol (30, 31) (by simp)
  have e65 : col 30 ≠ col 32 := hcol (30, 32) (by simp)
  clear hcol
  generalize col 0 = x0 at *
  generalize col 1 = x1 at *
  generalize col 2 = x2 at *
  generalize col 3 = x3 at *
  generalize col 4 = x4 at *
  generalize col 5 = x5 at *
  generalize col 7 = x7 at *
  generalize col 8 = x8 at *
  generalize col 9 = x9 at *
  generalize col 11 = x11 at *
  generalize col 12 = x12 at *
  generalize col 13 = x13 at *
  generalize col 14 = x14 at *
  generalize col 15 = x15 at *
  generalize col 16 = x16 at *
  generalize col 17 = x17 at *
  generalize col 19 = x19 at *
  generalize col 20 = x20 at *
  generalize col 21 = x21 at *
  generalize col 22 = x22 at *
  generalize col 23 = x23 at *
  generalize col 24 = x24 at *
  generalize col 25 = x25 at *
  generalize col 26 = x26 at *
  generalize col 27 = x27 at *
  generalize col 29 = x29 at *
  generalize col 30 = x30 at *
  generalize col 31 = x31 at *
  generalize col 32 = x32 at *
  generalize col 33 = x33 at *
  generalize col 34 = x34 at *
  subst h0
  subst h20
  rcases key x3 with rfl | rfl | rfl
  · exact e0 rfl
  · rcases key x7 with rfl | rfl | rfl
    · exact e1 rfl
    · rcases key x11 with rfl | rfl | rfl
      · rcases key x34 with rfl | rfl | rfl
        · exact e32 rfl
        · exact e52 rfl
        · rcases key x24 with rfl | rfl | rfl
          · exact e3 rfl
          · rcases key x9 with rfl | rfl | rfl
            · exact e28 rfl
            · exact e29 rfl
            · rcases key x21 with rfl | rfl | rfl
              · rcases key x26 with rfl | rfl | rfl
                · exact e53 rfl
                · exact e51 rfl
                · rcases key x31 with rfl | rfl | rfl
                  · rcases key x5 with rfl | rfl | rfl
                    · rcases key x13 with rfl | rfl | rfl
                      · exact e19 rfl
                      · exact e12 rfl
                      · rcases key x30 with rfl | rfl | rfl
                        · exact e64 rfl
                        · rcases key x4 with rfl | rfl | rfl
                          · exact e15 rfl
                          · exact e17 rfl
                          · rcases key x14 with rfl | rfl | rfl
                            · rcases key x12 with rfl | rfl | rfl
                              · exact e33 rfl
                              · exact e23 rfl
                              · rcases key x17 with rfl | rfl | rfl
                                · exact e31 rfl
                                · rcases key x15 with rfl | rfl | rfl
                                  · exact e38 rfl
                                  · exact e41 rfl
                                  · rcases key x29 with rfl | rfl | rfl
                                    · rcases key x23 with rfl | rfl | rfl
                                      · exact e56 rfl
                                      · rcases key x27 with rfl | rfl | rfl
                                        · rcases key x19 with rfl | rfl | rfl
                                          · exact e50 rfl
                                          · exact e49 rfl
                                          · rcases key x8 with rfl | rfl | rfl
                                            · rcases key x1 with rfl | rfl | rfl
                                              · exact e5 rfl
                                              · rcases key x2 with rfl | rfl | rfl
                                                · exact e8 rfl
                                                · exact e10 rfl
                                                · rcases key x33 with rfl | rfl | rfl
                                                  · exact e20 rfl
                                                  · exact e6 rfl
                                                  · exact e11 rfl
                                              · exact e4 rfl
                                            · rcases key x1 with rfl | rfl | rfl
                                              · rcases key x16 with rfl | rfl | rfl
                                                · exact e44 rfl
                                                · exact e25 rfl
                                                · rcases key x32 with rfl | rfl | rfl
                                                  · rcases key x22 with rfl | rfl | rfl
                                                    · exact e55 rfl
                                                    · exact e27 rfl
                                                    · exact e16 rfl
                                                  · exact e65 rfl
                                                  · exact e45 rfl
                                              · exact e5 rfl
                                              · exact e4 rfl
                                            · exact e26 rfl
                                        · rcases key x25 with rfl | rfl | rfl
                                          · exact e39 rfl
                                          · exact e58 rfl
                                          · rcases key x32 with rfl | rfl | rfl
                                            · rcases key x16 with rfl | rfl | rfl
                                              · exact e45 rfl
                                              · exact e44 rfl
                                              · rcases key x22 with rfl | rfl | rfl
                                                · exact e55 rfl
                                                · rcases key x8 with rfl | rfl | rfl
                                                  · rcases key x1 with rfl | rfl | rfl
                                                    · exact e5 rfl
                                                    · rcases key x2 with rfl | rfl | rfl
                                                      · exact e8 rfl
                                                      · exact e10 rfl
                                                      · rcases key x33 with rfl | rfl | rfl
                                                        · exact e20 rfl
                                                        · exact e6 rfl
                                                        · exact e11 rfl
                                                    · exact e4 rfl
                                                  · exact e27 rfl
                                                  · exact e25 rfl
                                                · exact e16 rfl
                                            · exact e65 rfl
                                            · exact e60 rfl
                                        · exact e43 rfl
                                      · exact e42 rfl
                                    · exact e46 rfl
                                    · exact e30 rfl
                                · exact e34 rfl
                            · rcases key x25 with rfl | rfl | rfl
                              · exact e59 rfl
                              · exact e39 rfl
                              · rcases key x32 with rfl | rfl | rfl
                                · rcases key x22 with rfl | rfl | rfl
                                  · exact e55 rfl
                                  · rcases key x8 with rfl | rfl | rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e5 rfl
                                      · rcases key x33 with rfl | rfl | rfl
                                        · exact e20 rfl
                                        · exact e6 rfl
                                        · rcases key x2 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · rcases key x15 with rfl | rfl | rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e42 rfl
                                              · exact e10 rfl
                                              · rcases key x27 with rfl | rfl | rfl
                                                · exact e43 rfl
                                                · rcases key x19 with rfl | rfl | rfl
                                                  · exact e26 rfl
                                                  · exact e50 rfl
                                                  · exact e49 rfl
                                                · exact e58 rfl
                                            · exact e38 rfl
                                            · rcases key x17 with rfl | rfl | rfl
                                              · exact e31 rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · rcases key x29 with rfl | rfl | rfl
                                                  · exact e56 rfl
                                                  · exact e46 rfl
                                                  · exact e30 rfl
                                                · exact e10 rfl
                                                · exact e42 rfl
                                              · exact e41 rfl
                                          · exact e11 rfl
                                      · exact e4 rfl
                                    · exact e27 rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · exact e45 rfl
                                      · rcases key x27 with rfl | rfl | rfl
                                        · rcases key x15 with rfl | rfl | rfl
                                          · exact e43 rfl
                                          · exact e38 rfl
                                          · rcases key x17 with rfl | rfl | rfl
                                            · exact e31 rfl
                                            · rcases key x29 with rfl | rfl | rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · exact e56 rfl
                                                · rcases key x19 with rfl | rfl | rfl
                                                  · exact e50 rfl
                                                  · exact e49 rfl
                                                  · exact e26 rfl
                                                · exact e42 rfl
                                              · exact e46 rfl
                                              · exact e30 rfl
                                            · exact e41 rfl
                                        · exact e44 rfl
                                        · exact e58 rfl
                                      · exact e25 rfl
                                  · exact e16 rfl
                                · exact e65 rfl
                                · exact e60 rfl
                            · exact e40 rfl
                        · exact e37 rfl
                    · rcases key x4 with rfl | rfl | rfl
                      · rcases key x14 with rfl | rfl | rfl
                        · rcases key x12 with rfl | rfl | rfl
                          · exact e33 rfl
                          · exact e23 rfl
                          · rcases key x17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · rcases key x15 with rfl | rfl | rfl
                              · exact e38 rfl
                              · exact e41 rfl
                              · rcases key x29 with rfl | rfl | rfl
                                · rcases key x23 with rfl | rfl | rfl
                                  · exact e56 rfl
                                  · rcases key x33 with rfl | rfl | rfl
                                    · exact e63 rfl
                                    · exact e20 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · rcases key x8 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · exact e5 rfl
                                          · rcases key x19 with rfl | rfl | rfl
                                            · rcases key x27 with rfl | rfl | rfl
                                              · exact e50 rfl
                                              · rcases key x16 with rfl | rfl | rfl
                                                · rcases key x22 with rfl | rfl | rfl
                                                  · exact e16 rfl
                                                  · rcases key x32 with rfl | rfl | rfl
                                                    · exact e45 rfl
                                                    · exact e55 rfl
                                                    · rcases key x25 with rfl | rfl | rfl
                                                      · exact e39 rfl
                                                      · exact e58 rfl
                                                      · exact e60 rfl
                                                  · exact e27 rfl
                                                · exact e44 rfl
                                                · exact e25 rfl
                                              · exact e43 rfl
                                            · exact e49 rfl
                                            · exact e26 rfl
                                        · exact e10 rfl
                                        · exact e11 rfl
                                      · exact e6 rfl
                                  · exact e42 rfl
                                · exact e46 rfl
                                · exact e30 rfl
                            · exact e34 rfl
                        · rcases key x25 with rfl | rfl | rfl
                          · exact e59 rfl
                          · exact e39 rfl
                          · rcases key x15 with rfl | rfl | rfl
                            · rcases key x27 with rfl | rfl | rfl
                              · exact e43 rfl
                              · rcases key x23 with rfl | rfl | rfl
                                · exact e42 rfl
                                · rcases key x29 with rfl | rfl | rfl
                                  · rcases key x33 with rfl | rfl | rfl
                                    · exact e63 rfl
                                    · exact e20 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · rcases key x8 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · exact e5 rfl
                                          · rcases key x16 with rfl | rfl | rfl
                                            · rcases key x32 with rfl | rfl | rfl
                                              · exact e45 rfl
                                              · rcases key x22 with rfl | rfl | rfl
                                                · exact e16 rfl
                                                · exact e55 rfl
                                                · exact e27 rfl
                                              · exact e60 rfl
                                            · exact e44 rfl
                                            · exact e25 rfl
                                        · exact e10 rfl
                                        · exact e11 rfl
                                      · exact e6 rfl
                                  · exact e56 rfl
                                  · exact e30 rfl
                                · rcases key x19 with rfl | rfl | rfl
                                  · rcases key x8 with rfl | rfl | rfl
                                    · exact e26 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · exact e5 rfl
                                      · rcases key x33 with rfl | rfl | rfl
                                        · rcases key x2 with rfl | rfl | rfl
                                          · exact e11 rfl
                                          · exact e8 rfl
                                          · exact e10 rfl
                                        · exact e20 rfl
                                        · exact e6 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · rcases key x16 with rfl | rfl | rfl
                                        · rcases key x32 with rfl | rfl | rfl
                                          · exact e45 rfl
                                          · rcases key x22 with rfl | rfl | rfl
                                            · exact e16 rfl
                                            · exact e55 rfl
                                            · exact e27 rfl
                                          · exact e60 rfl
                                        · exact e44 rfl
                                        · exact e25 rfl
                                      · exact e5 rfl
                                  · exact e50 rfl
                                  · exact e49 rfl
                              · exact e58 rfl
                            · exact e38 rfl
                            · rcases key x17 with rfl | rfl | rfl
                              · exact e31 rfl
                              · rcases key x29 with rfl | rfl | rfl
                                · rcases key x23 with rfl | rfl | rfl
                                  · exact e56 rfl
                                  · rcases key x33 with rfl | rfl | rfl
                                    · exact e63 rfl
                                    · exact e20 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · rcases key x8 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · exact e5 rfl
                                          · rcases key x19 with rfl | rfl | rfl
                                            · rcases key x22 with rfl | rfl | rfl
                                              · exact e16 rfl
                                              · rcases key x32 with rfl | rfl | rfl
                                                · rcases key x16 with rfl | rfl | rfl
                                                  · exact e45 rfl
                                                  · rcases key x27 with rfl | rfl | rfl
                                                    · exact e50 rfl
                                                    · exact e44 rfl
                                                    · exact e43 rfl
                                                  · exact e25 rfl
                                                · exact e55 rfl
                                                · exact e60 rfl
                                              · exact e27 rfl
                                            · exact e49 rfl
                                            · exact e26 rfl
                                        · exact e10 rfl
                                        · exact e11 rfl
                                      · exact e6 rfl
                                  · exact e42 rfl
                                · exact e46 rfl
                                · exact e30 rfl
                              · exact e41 rfl
                        · exact e40 rfl
                      · exact e15 rfl
                      · rcases key x30 with rfl | rfl | rfl
                        · exact e64 rfl
                        · rcases key x14 with rfl | rfl | rfl
                          · rcases key x12 with rfl | rfl | rfl
                            · exact e33 rfl
                            · exact e23 rfl
                            · rcases key x17 with rfl | rfl | rfl
                              · exact e31 rfl
                              · rcases key x15 with rfl | rfl | rfl
                                · exact e38 rfl
                                · exact e41 rfl
                                · rcases key x29 with rfl | rfl | rfl
                                  · rcases key x23 with rfl | rfl | rfl
                                    · exact e56 rfl
                                    · rcases key x33 with rfl | rfl | rfl
                                      · exact e63 rfl
                                      · exact e20 rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · rcases key x8 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · rcases key x22 with rfl | rfl | rfl
                                            · rcases key x32 with rfl | rfl | rfl
                                              · exact e55 rfl
                                              · exact e65 rfl
                                              · rcases key x16 with rfl | rfl | rfl
                                                · rcases key x27 with rfl | rfl | rfl
                                                  · exact e44 rfl
                                                  · rcases key x25 with rfl | rfl | rfl
                                                    · exact e39 rfl
                                                    · exact e58 rfl
                                                    · exact e60 rfl
                                                  · exact e43 rfl
                                                · exact e25 rfl
                                                · exact e45 rfl
                                            · exact e27 rfl
                                            · exact e16 rfl
                                          · rcases key x19 with rfl | rfl | rfl
                                            · rcases key x27 with rfl | rfl | rfl
                                              · exact e50 rfl
                                              · rcases key x16 with rfl | rfl | rfl
                                                · rcases key x32 with rfl | rfl | rfl
                                                  · exact e45 rfl
                                                  · exact e65 rfl
                                                  · rcases key x25 with rfl | rfl | rfl
                                                    · exact e39 rfl
                                                    · exact e58 rfl
                                                    · exact e60 rfl
                                                · exact e44 rfl
                                                · exact e25 rfl
                                              · exact e43 rfl
                                            · exact e49 rfl
                                            · exact e26 rfl
                                        · exact e10 rfl
                                        · exact e11 rfl
                                    · exact e42 rfl
                                  · exact e46 rfl
                                  · exact e30 rfl
                              · exact e34 rfl
                          · rcases key x25 with rfl | rfl | rfl
                            · exact e59 rfl
                            · exact e39 rfl
                            · rcases key x32 with rfl | rfl | rfl
                              · rcases key x22 with rfl | rfl | rfl
                                · exact e55 rfl
                                · rcases key x8 with rfl | rfl | rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e5 rfl
                                    · rcases key x15 with rfl | rfl | rfl
                                      · rcases key x27 with rfl | rfl | rfl
                                        · exact e43 rfl
                                        · rcases key x19 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · exact e50 rfl
                                          · rcases key x23 with rfl | rfl | rfl
                                            · exact e42 rfl
                                            · rcases key x29 with rfl | rfl | rfl
                                              · rcases key x2 with rfl | rfl | rfl
                                                · exact e8 rfl
                                                · exact e10 rfl
                                                · rcases key x33 with rfl | rfl | rfl
                                                  · exact e63 rfl
                                                  · exact e6 rfl
                                                  · exact e11 rfl
                                              · exact e56 rfl
                                              · exact e30 rfl
                                            · exact e49 rfl
                                        · exact e58 rfl
                                      · exact e38 rfl
                                      · rcases key x17 with rfl | rfl | rfl
                                        · exact e31 rfl
                                        · rcases key x29 with rfl | rfl | rfl
                                          · rcases key x23 with rfl | rfl | rfl
                                            · exact e56 rfl
                                            · rcases key x2 with rfl | rfl | rfl
                                              · exact e8 rfl
                                              · exact e10 rfl
                                              · rcases key x33 with rfl | rfl | rfl
                                                · exact e63 rfl
                                                · exact e6 rfl
                                                · exact e11 rfl
                                            · exact e42 rfl
                                          · exact e46 rfl
                                          · exact e30 rfl
                                        · exact e41 rfl
                                    · exact e4 rfl
                                  · exact e27 rfl
                                  · rcases key x16 with rfl | rfl | rfl
                                    · exact e45 rfl
                                    · rcases key x27 with rfl | rfl | rfl
                                      · rcases key x15 with rfl | rfl | rfl
                                        · exact e43 rfl
                                        · exact e38 rfl
                                        · rcases key x17 with rfl | rfl | rfl
                                          · exact e31 rfl
                                          · rcases key x29 with rfl | rfl | rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e56 rfl
                                              · rcases key x19 with rfl | rfl | rfl
                                                · exact e50 rfl
                                                · exact e49 rfl
                                                · exact e26 rfl
                                              · exact e42 rfl
                                            · exact e46 rfl
                                            · exact e30 rfl
                                          · exact e41 rfl
                                      · exact e44 rfl
                                      · exact e58 rfl
                                    · exact e25 rfl
                                · exact e16 rfl
                              · exact e65 rfl
                              · exact e60 rfl
                          · exact e40 rfl
                        · exact e17 rfl
                    · exact e18 rfl
                  · exact e14 rfl
                  · exact e61 rfl
              · exact e13 rfl
              · exact e54 rfl
          · exact e57 rfl
      · exact e22 rfl
      · rcases key x34 with rfl | rfl | rfl
        · rcases key x21 with rfl | rfl | rfl
          · exact e54 rfl
          · exact e13 rfl
          · rcases key x26 with rfl | rfl | rfl
            · rcases key x31 with rfl | rfl | rfl
              · exact e61 rfl
              · exact e14 rfl
              · rcases key x9 with rfl | rfl | rfl
                · rcases key x5 with rfl | rfl | rfl
                  · exact e18 rfl
                  · rcases key x4 with rfl | rfl | rfl
                    · rcases key x30 with rfl | rfl | rfl
                      · exact e17 rfl
                      · rcases key x14 with rfl | rfl | rfl
                        · exact e40 rfl
                        · rcases key x25 with rfl | rfl | rfl
                          · rcases key x32 with rfl | rfl | rfl
                            · exact e60 rfl
                            · exact e65 rfl
                            · rcases key x22 with rfl | rfl | rfl
                              · exact e16 rfl
                              · rcases key x8 with rfl | rfl | rfl
                                · rcases key x16 with rfl | rfl | rfl
                                  · exact e25 rfl
                                  · rcases key x27 with rfl | rfl | rfl
                                    · exact e58 rfl
                                    · exact e44 rfl
                                    · rcases key x15 with rfl | rfl | rfl
                                      · rcases key x17 with rfl | rfl | rfl
                                        · exact e41 rfl
                                        · rcases key x29 with rfl | rfl | rfl
                                          · exact e30 rfl
                                          · exact e46 rfl
                                          · rcases key x23 with rfl | rfl | rfl
                                            · exact e42 rfl
                                            · rcases key x19 with rfl | rfl | rfl
                                              · exact e26 rfl
                                              · exact e49 rfl
                                              · exact e50 rfl
                                            · exact e56 rfl
                                        · exact e31 rfl
                                      · exact e38 rfl
                                      · exact e43 rfl
                                  · exact e45 rfl
                                · exact e27 rfl
                                · rcases key x1 with rfl | rfl | rfl
                                  · exact e4 rfl
                                  · rcases key x15 with rfl | rfl | rfl
                                    · rcases key x17 with rfl | rfl | rfl
                                      · exact e41 rfl
                                      · rcases key x29 with rfl | rfl | rfl
                                        · exact e30 rfl
                                        · exact e46 rfl
                                        · rcases key x23 with rfl | rfl | rfl
                                          · exact e42 rfl
                                          · rcases key x2 with rfl | rfl | rfl
                                            · rcases key x33 with rfl | rfl | rfl
                                              · exact e11 rfl
                                              · exact e6 rfl
                                              · exact e63 rfl
                                            · exact e10 rfl
                                            · exact e8 rfl
                                          · exact e56 rfl
                                      · exact e31 rfl
                                    · exact e38 rfl
                                    · rcases key x27 with rfl | rfl | rfl
                                      · exact e58 rfl
                                      · rcases key x19 with rfl | rfl | rfl
                                        · rcases key x23 with rfl | rfl | rfl
                                          · exact e49 rfl
                                          · rcases key x29 with rfl | rfl | rfl
                                            · exact e30 rfl
                                            · exact e56 rfl
                                            · rcases key x2 with rfl | rfl | rfl
                                              · rcases key x33 with rfl | rfl | rfl
                                                · exact e11 rfl
                                                · exact e6 rfl
                                                · exact e63 rfl
                                              · exact e10 rfl
                                              · exact e8 rfl
                                          · exact e42 rfl
                                        · exact e50 rfl
                                        · exact e26 rfl
                                      · exact e43 rfl
                                  · exact e5 rfl
                              · exact e55 rfl
                          · exact e39 rfl
                          · exact e59 rfl
                        · rcases key x12 with rfl | rfl | rfl
                          · rcases key x17 with rfl | rfl | rfl
                            · exact e34 rfl
                            · rcases key x15 with rfl | rfl | rfl
                              · rcases key x29 with rfl | rfl | rfl
                                · exact e30 rfl
                                · exact e46 rfl
                                · rcases key x23 with rfl | rfl | rfl
                                  · exact e42 rfl
                                  · rcases key x33 with rfl | rfl | rfl
                                    · rcases key x2 with rfl | rfl | rfl
                                      · exact e11 rfl
                                      · exact e10 rfl
                                      · rcases key x8 with rfl | rfl | rfl
                                        · rcases key x19 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · exact e49 rfl
                                          · rcases key x27 with rfl | rfl | rfl
                                            · exact e43 rfl
                                            · rcases key x16 with rfl | rfl | rfl
                                              · exact e25 rfl
                                              · exact e44 rfl
                                              · rcases key x32 with rfl | rfl | rfl
                                                · rcases key x25 with rfl | rfl | rfl
                                                  · exact e60 rfl
                                                  · exact e58 rfl
                                                  · exact e39 rfl
                                                · exact e65 rfl
                                                · exact e45 rfl
                                            · exact e50 rfl
                                        · rcases key x22 with rfl | rfl | rfl
                                          · exact e16 rfl
                                          · exact e27 rfl
                                          · rcases key x32 with rfl | rfl | rfl
                                            · rcases key x16 with rfl | rfl | rfl
                                              · exact e45 rfl
                                              · exact e25 rfl
                                              · rcases key x27 with rfl | rfl | rfl
                                                · exact e43 rfl
                                                · rcases key x25 with rfl | rfl | rfl
                                                  · exact e60 rfl
                                                  · exact e58 rfl
                                                  · exact e39 rfl
                                                · exact e44 rfl
                                            · exact e65 rfl
                                            · exact e55 rfl
                                        · exact e8 rfl
                                    · exact e20 rfl
                                    · exact e63 rfl
                                  · exact e56 rfl
                              · exact e41 rfl
                              · exact e38 rfl
                            · exact e31 rfl
                          · exact e23 rfl
                          · exact e33 rfl
                      · exact e64 rfl
                    · exact e15 rfl
                    · rcases key x14 with rfl | rfl | rfl
                      · exact e40 rfl
                      · rcases key x25 with rfl | rfl | rfl
                        · rcases key x15 with rfl | rfl | rfl
                          · rcases key x17 with rfl | rfl | rfl
                            · exact e41 rfl
                            · rcases key x29 with rfl | rfl | rfl
                              · exact e30 rfl
                              · exact e46 rfl
                              · rcases key x23 with rfl | rfl | rfl
                                · exact e42 rfl
                                · rcases key x33 with rfl | rfl | rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e6 rfl
                                    · rcases key x2 with rfl | rfl | rfl
                                      · exact e11 rfl
                                      · exact e10 rfl
                                      · rcases key x8 with rfl | rfl | rfl
                                        · rcases key x19 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · exact e49 rfl
                                          · rcases key x22 with rfl | rfl | rfl
                                            · exact e27 rfl
                                            · rcases key x32 with rfl | rfl | rfl
                                              · exact e60 rfl
                                              · exact e55 rfl
                                              · rcases key x16 with rfl | rfl | rfl
                                                · exact e25 rfl
                                                · rcases key x27 with rfl | rfl | rfl
                                                  · exact e43 rfl
                                                  · exact e44 rfl
                                                  · exact e50 rfl
                                                · exact e45 rfl
                                            · exact e16 rfl
                                        · exact e5 rfl
                                        · exact e8 rfl
                                    · exact e4 rfl
                                  · exact e20 rfl
                                  · exact e63 rfl
                                · exact e56 rfl
                            · exact e31 rfl
                          · exact e38 rfl
                          · rcases key x27 with rfl | rfl | rfl
                            · exact e58 rfl
                            · rcases key x23 with rfl | rfl | rfl
                              · rcases key x19 with rfl | rfl | rfl
                                · exact e49 rfl
                                · exact e50 rfl
                                · rcases key x8 with rfl | rfl | rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e5 rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · exact e25 rfl
                                      · exact e44 rfl
                                      · rcases key x32 with rfl | rfl | rfl
                                        · exact e60 rfl
                                        · rcases key x22 with rfl | rfl | rfl
                                          · exact e27 rfl
                                          · exact e55 rfl
                                          · exact e16 rfl
                                        · exact e45 rfl
                                    · exact e4 rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · rcases key x33 with rfl | rfl | rfl
                                      · exact e6 rfl
                                      · exact e20 rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · exact e10 rfl
                                        · exact e8 rfl
                                        · exact e11 rfl
                                    · exact e5 rfl
                                    · exact e4 rfl
                                  · exact e26 rfl
                              · rcases key x29 with rfl | rfl | rfl
                                · exact e30 rfl
                                · exact e56 rfl
                                · rcases key x33 with rfl | rfl | rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e6 rfl
                                    · rcases key x2 with rfl | rfl | rfl
                                      · exact e11 rfl
                                      · exact e10 rfl
                                      · rcases key x8 with rfl | rfl | rfl
                                        · rcases key x16 with rfl | rfl | rfl
                                          · exact e25 rfl
                                          · exact e44 rfl
                                          · rcases key x32 with rfl | rfl | rfl
                                            · exact e60 rfl
                                            · rcases key x22 with rfl | rfl | rfl
                                              · exact e27 rfl
                                              · exact e55 rfl
                                              · exact e16 rfl
                                            · exact e45 rfl
                                        · exact e5 rfl
                                        · exact e8 rfl
                                    · exact e4 rfl
                                  · exact e20 rfl
                                  · exact e63 rfl
                              · exact e42 rfl
                            · exact e43 rfl
                        · exact e39 rfl
                        · exact e59 rfl
                      · rcases key x12 with rfl | rfl | rfl
                        · rcases key x17 with rfl | rfl | rfl
                          · exact e34 rfl
                          · rcases key x15 with rfl | rfl | rfl
                            · rcases key x29 with rfl | rfl | rfl
                              · exact e30 rfl
                              · exact e46 rfl
                              · rcases key x23 with rfl | rfl | rfl
                                · exact e42 rfl
                                · rcases key x33 with rfl | rfl | rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e6 rfl
                                    · rcases key x2 with rfl | rfl | rfl
                                      · exact e11 rfl
                                      · exact e10 rfl
                                      · rcases key x8 with rfl | rfl | rfl
                                        · rcases key x19 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · exact e49 rfl
                                          · rcases key x27 with rfl | rfl | rfl
                                            · exact e43 rfl
                                            · rcases key x16 with rfl | rfl | rfl
                                              · exact e25 rfl
                                              · exact e44 rfl
                                              · rcases key x22 with rfl | rfl | rfl
                                                · exact e27 rfl
                                                · rcases key x32 with rfl | rfl | rfl
                                                  · rcases key x25 with rfl | rfl | rfl
                                                    · exact e60 rfl
                                                    · exact e58 rfl
                                                    · exact e39 rfl
                                                  · exact e55 rfl
                                                  · exact e45 rfl
                                                · exact e16 rfl
                                            · exact e50 rfl
                                        · exact e5 rfl
                                        · exact e8 rfl
                                    · exact e4 rfl
                                  · exact e20 rfl
                                  · exact e63 rfl
                                · exact e56 rfl
                            · exact e41 rfl
                            · exact e38 rfl
                          · exact e31 rfl
                        · exact e23 rfl
                        · exact e33 rfl
                  · rcases key x13 with rfl | rfl | rfl
                    · rcases key x30 with rfl | rfl | rfl
                      · exact e37 rfl
                      · rcases key x4 with rfl | rfl | rfl
                        · rcases key x14 with rfl | rfl | rfl
                          · exact e40 rfl
                          · rcases key x25 with rfl | rfl | rfl
                            · rcases key x32 with rfl | rfl | rfl
                              · exact e60 rfl
                              · exact e65 rfl
                              · rcases key x22 with rfl | rfl | rfl
                                · exact e16 rfl
                                · rcases key x8 with rfl | rfl | rfl
                                  · rcases key x16 with rfl | rfl | rfl
                                    · exact e25 rfl
                                    · rcases key x27 with rfl | rfl | rfl
                                      · exact e58 rfl
                                      · exact e44 rfl
                                      · rcases key x15 with rfl | rfl | rfl
                                        · rcases key x17 with rfl | rfl | rfl
                                          · exact e41 rfl
                                          · rcases key x29 with rfl | rfl | rfl
                                            · exact e30 rfl
                                            · exact e46 rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e42 rfl
                                              · rcases key x19 with rfl | rfl | rfl
                                                · exact e26 rfl
                                                · exact e49 rfl
                                                · exact e50 rfl
                                              · exact e56 rfl
                                          · exact e31 rfl
                                        · exact e38 rfl
                                        · exact e43 rfl
                                    · exact e45 rfl
                                  · exact e27 rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e4 rfl
                                    · rcases key x33 with rfl | rfl | rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · exact e11 rfl
                                        · rcases key x15 with rfl | rfl | rfl
                                          · rcases key x17 with rfl | rfl | rfl
                                            · exact e41 rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e42 rfl
                                              · exact e10 rfl
                                              · rcases key x29 with rfl | rfl | rfl
                                                · exact e30 rfl
                                                · exact e46 rfl
                                                · exact e56 rfl
                                            · exact e31 rfl
                                          · exact e38 rfl
                                          · rcases key x23 with rfl | rfl | rfl
                                            · rcases key x27 with rfl | rfl | rfl
                                              · exact e58 rfl
                                              · rcases key x19 with rfl | rfl | rfl
                                                · exact e49 rfl
                                                · exact e50 rfl
                                                · exact e26 rfl
                                              · exact e43 rfl
                                            · exact e10 rfl
                                            · exact e42 rfl
                                        · exact e8 rfl
                                      · exact e6 rfl
                                      · exact e20 rfl
                                    · exact e5 rfl
                                · exact e55 rfl
                            · exact e39 rfl
                            · exact e59 rfl
                          · rcases key x12 with rfl | rfl | rfl
                            · rcases key x17 with rfl | rfl | rfl
                              · exact e34 rfl
                              · rcases key x15 with rfl | rfl | rfl
                                · rcases key x29 with rfl | rfl | rfl
                                  · exact e30 rfl
                                  · exact e46 rfl
                                  · rcases key x23 with rfl | rfl | rfl
                                    · exact e42 rfl
                                    · rcases key x27 with rfl | rfl | rfl
                                      · exact e43 rfl
                                      · rcases key x25 with rfl | rfl | rfl
                                        · rcases key x32 with rfl | rfl | rfl
                                          · exact e60 rfl
                                          · exact e65 rfl
                                          · rcases key x16 with rfl | rfl | rfl
                                            · rcases key x22 with rfl | rfl | rfl
                                              · exact e16 rfl
                                              · rcases key x8 with rfl | rfl | rfl
                                                · exact e25 rfl
                                                · exact e27 rfl
                                                · rcases key x1 with rfl | rfl | rfl
                                                  · exact e4 rfl
                                                  · rcases key x2 with rfl | rfl | rfl
                                                    · rcases key x33 with rfl | rfl | rfl
                                                      · exact e11 rfl
                                                      · exact e6 rfl
                                                      · exact e20 rfl
                                                    · exact e10 rfl
                                                    · exact e8 rfl
                                                  · exact e5 rfl
                                              · exact e55 rfl
                                            · exact e44 rfl
                                            · exact e45 rfl
                                        · exact e58 rfl
                                        · exact e39 rfl
                                      · rcases key x19 with rfl | rfl | rfl
                                        · rcases key x8 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · rcases key x1 with rfl | rfl | rfl
                                            · exact e4 rfl
                                            · exact e5 rfl
                                            · rcases key x16 with rfl | rfl | rfl
                                              · rcases key x32 with rfl | rfl | rfl
                                                · exact e45 rfl
                                                · exact e65 rfl
                                                · rcases key x22 with rfl | rfl | rfl
                                                  · exact e16 rfl
                                                  · exact e27 rfl
                                                  · exact e55 rfl
                                              · exact e25 rfl
                                              · exact e44 rfl
                                          · rcases key x1 with rfl | rfl | rfl
                                            · exact e4 rfl
                                            · rcases key x2 with rfl | rfl | rfl
                                              · rcases key x33 with rfl | rfl | rfl
                                                · exact e11 rfl
                                                · exact e6 rfl
                                                · exact e20 rfl
                                              · exact e10 rfl
                                              · exact e8 rfl
                                            · exact e5 rfl
                                        · exact e49 rfl
                                        · exact e50 rfl
                                    · exact e56 rfl
                                · exact e41 rfl
                                · exact e38 rfl
                              · exact e31 rfl
                            · exact e23 rfl
                            · exact e33 rfl
                        · exact e17 rfl
                        · exact e15 rfl
                      · exact e64 rfl
                    · exact e12 rfl
                    · exact e19 rfl
                · rcases key x24 with rfl | rfl | rfl
                  · exact e3 rfl
                  · exact e29 rfl
                  · rcases key x13 with rfl | rfl | rfl
                    · rcases key x5 with rfl | rfl | rfl
                      · exact e19 rfl
                      · exact e18 rfl
                      · rcases key x30 with rfl | rfl | rfl
                        · exact e37 rfl
                        · rcases key x4 with rfl | rfl | rfl
                          · rcases key x14 with rfl | rfl | rfl
                            · exact e40 rfl
                            · rcases key x25 with rfl | rfl | rfl
                              · rcases key x32 with rfl | rfl | rfl
                                · exact e60 rfl
                                · exact e65 rfl
                                · rcases key x22 with rfl | rfl | rfl
                                  · exact e16 rfl
                                  · rcases key x8 with rfl | rfl | rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · exact e25 rfl
                                      · rcases key x27 with rfl | rfl | rfl
                                        · exact e58 rfl
                                        · exact e44 rfl
                                        · rcases key x15 with rfl | rfl | rfl
                                          · rcases key x17 with rfl | rfl | rfl
                                            · exact e41 rfl
                                            · rcases key x19 with rfl | rfl | rfl
                                              · exact e26 rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · exact e42 rfl
                                                · exact e49 rfl
                                                · rcases key x2 with rfl | rfl | rfl
                                                  · exact e8 rfl
                                                  · rcases key x33 with rfl | rfl | rfl
                                                    · rcases key x29 with rfl | rfl | rfl
                                                      · exact e63 rfl
                                                      · exact e30 rfl
                                                      · exact e56 rfl
                                                    · exact e11 rfl
                                                    · exact e20 rfl
                                                  · exact e10 rfl
                                              · exact e50 rfl
                                            · exact e31 rfl
                                          · exact e38 rfl
                                          · exact e43 rfl
                                      · exact e45 rfl
                                    · exact e27 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · rcases key x33 with rfl | rfl | rfl
                                        · rcases key x29 with rfl | rfl | rfl
                                          · exact e63 rfl
                                          · exact e30 rfl
                                          · rcases key x2 with rfl | rfl | rfl
                                            · exact e11 rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · rcases key x15 with rfl | rfl | rfl
                                                · exact e42 rfl
                                                · exact e38 rfl
                                                · rcases key x27 with rfl | rfl | rfl
                                                  · exact e58 rfl
                                                  · rcases key x19 with rfl | rfl | rfl
                                                    · exact e49 rfl
                                                    · exact e50 rfl
                                                    · exact e26 rfl
                                                  · exact e43 rfl
                                              · exact e10 rfl
                                              · exact e56 rfl
                                            · exact e8 rfl
                                        · exact e6 rfl
                                        · exact e20 rfl
                                      · exact e5 rfl
                                  · exact e55 rfl
                              · exact e39 rfl
                              · exact e59 rfl
                            · rcases key x12 with rfl | rfl | rfl
                              · rcases key x17 with rfl | rfl | rfl
                                · exact e34 rfl
                                · rcases key x15 with rfl | rfl | rfl
                                  · rcases key x23 with rfl | rfl | rfl
                                    · exact e42 rfl
                                    · rcases key x27 with rfl | rfl | rfl
                                      · exact e43 rfl
                                      · rcases key x25 with rfl | rfl | rfl
                                        · rcases key x32 with rfl | rfl | rfl
                                          · exact e60 rfl
                                          · exact e65 rfl
                                          · rcases key x16 with rfl | rfl | rfl
                                            · rcases key x22 with rfl | rfl | rfl
                                              · exact e16 rfl
                                              · rcases key x8 with rfl | rfl | rfl
                                                · exact e25 rfl
                                                · exact e27 rfl
                                                · rcases key x1 with rfl | rfl | rfl
                                                  · exact e4 rfl
                                                  · rcases key x33 with rfl | rfl | rfl
                                                    · rcases key x2 with rfl | rfl | rfl
                                                      · exact e11 rfl
                                                      · exact e10 rfl
                                                      · exact e8 rfl
                                                    · exact e6 rfl
                                                    · exact e20 rfl
                                                  · exact e5 rfl
                                              · exact e55 rfl
                                            · exact e44 rfl
                                            · exact e45 rfl
                                        · exact e58 rfl
                                        · exact e39 rfl
                                      · rcases key x19 with rfl | rfl | rfl
                                        · rcases key x8 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · rcases key x1 with rfl | rfl | rfl
                                            · exact e4 rfl
                                            · exact e5 rfl
                                            · rcases key x16 with rfl | rfl | rfl
                                              · rcases key x32 with rfl | rfl | rfl
                                                · exact e45 rfl
                                                · exact e65 rfl
                                                · rcases key x22 with rfl | rfl | rfl
                                                  · exact e16 rfl
                                                  · exact e27 rfl
                                                  · exact e55 rfl
                                              · exact e25 rfl
                                              · exact e44 rfl
                                          · rcases key x1 with rfl | rfl | rfl
                                            · exact e4 rfl
                                            · rcases key x33 with rfl | rfl | rfl
                                              · rcases key x2 with rfl | rfl | rfl
                                                · exact e11 rfl
                                                · exact e10 rfl
                                                · exact e8 rfl
                                              · exact e6 rfl
                                              · exact e20 rfl
                                            · exact e5 rfl
                                        · exact e49 rfl
                                        · exact e50 rfl
                                    · rcases key x29 with rfl | rfl | rfl
                                      · rcases key x33 with rfl | rfl | rfl
                                        · exact e63 rfl
                                        · rcases key x1 with rfl | rfl | rfl
                                          · exact e4 rfl
                                          · exact e6 rfl
                                          · rcases key x2 with rfl | rfl | rfl
                                            · rcases key x8 with rfl | rfl | rfl
                                              · exact e8 rfl
                                              · rcases key x19 with rfl | rfl | rfl
                                                · rcases key x22 with rfl | rfl | rfl
                                                  · exact e16 rfl
                                                  · exact e27 rfl
                                                  · rcases key x32 with rfl | rfl | rfl
                                                    · rcases key x16 with rfl | rfl | rfl
                                                      · exact e45 rfl
                                                      · exact e25 rfl
                                                      · rcases key x25 with rfl | rfl | rfl
                                                        · exact e60 rfl
                                                        · rcases key x27 with rfl | rfl | rfl
                                                          · exact e43 rfl
                                                          · exact e58 rfl
                                                          · exact e44 rfl
                                                        · exact e39 rfl
                                                    · exact e65 rfl
                                                    · exact e55 rfl
                                                · exact e26 rfl
                                                · exact e49 rfl
                                              · exact e5 rfl
                                            · exact e11 rfl
                                            · exact e10 rfl
                                        · exact e20 rfl
                                      · exact e30 rfl
                                      · exact e56 rfl
                                  · exact e41 rfl
                                  · exact e38 rfl
                                · exact e31 rfl
                              · exact e23 rfl
                              · exact e33 rfl
                          · exact e17 rfl
                          · exact e15 rfl
                        · exact e64 rfl
                    · exact e12 rfl
                    · exact e36 rfl
                · exact e28 rfl
            · exact e51 rfl
            · exact e53 rfl
        · exact e52 rfl
        · exact e32 rfl
    · rcases key x12 with rfl | rfl | rfl
      · rcases key x21 with rfl | rfl | rfl
        · rcases key x26 with rfl | rfl | rfl
          · exact e53 rfl
          · exact e51 rfl
          · rcases key x14 with rfl | rfl | rfl
            · exact e33 rfl
            · rcases key x31 with rfl | rfl | rfl
              · rcases key x25 with rfl | rfl | rfl
                · exact e59 rfl
                · exact e39 rfl
                · rcases key x34 with rfl | rfl | rfl
                  · exact e54 rfl
                  · exact e52 rfl
                  · rcases key x24 with rfl | rfl | rfl
                    · exact e3 rfl
                    · rcases key x9 with rfl | rfl | rfl
                      · rcases key x11 with rfl | rfl | rfl
                        · exact e28 rfl
                        · rcases key x17 with rfl | rfl | rfl
                          · exact e34 rfl
                          · exact e31 rfl
                          · rcases key x15 with rfl | rfl | rfl
                            · rcases key x27 with rfl | rfl | rfl
                              · exact e43 rfl
                              · rcases key x29 with rfl | rfl | rfl
                                · exact e30 rfl
                                · rcases key x23 with rfl | rfl | rfl
                                  · exact e42 rfl
                                  · exact e56 rfl
                                  · rcases key x19 with rfl | rfl | rfl
                                    · rcases key x8 with rfl | rfl | rfl
                                      · exact e26 rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · rcases key x33 with rfl | rfl | rfl
                                          · exact e11 rfl
                                          · exact e63 rfl
                                          · rcases key x5 with rfl | rfl | rfl
                                            · exact e18 rfl
                                            · rcases key x1 with rfl | rfl | rfl
                                              · rcases key x4 with rfl | rfl | rfl
                                                · exact e4 rfl
                                                · exact e15 rfl
                                                · rcases key x30 with rfl | rfl | rfl
                                                  · exact e64 rfl
                                                  · rcases key x32 with rfl | rfl | rfl
                                                    · rcases key x22 with rfl | rfl | rfl
                                                      · exact e55 rfl
                                                      · exact e27 rfl
                                                      · exact e16 rfl
                                                    · exact e65 rfl
                                                    · exact e60 rfl
                                                  · exact e17 rfl
                                              · exact e5 rfl
                                              · exact e6 rfl
                                            · exact e20 rfl
                                        · exact e8 rfl
                                        · exact e10 rfl
                                      · rcases key x16 with rfl | rfl | rfl
                                        · rcases key x32 with rfl | rfl | rfl
                                          · exact e45 rfl
                                          · rcases key x30 with rfl | rfl | rfl
                                            · exact e64 rfl
                                            · exact e65 rfl
                                            · rcases key x13 with rfl | rfl | rfl
                                              · rcases key x22 with rfl | rfl | rfl
                                                · rcases key x4 with rfl | rfl | rfl
                                                  · exact e16 rfl
                                                  · rcases key x1 with rfl | rfl | rfl
                                                    · rcases key x33 with rfl | rfl | rfl
                                                      · exact e6 rfl
                                                      · exact e63 rfl
                                                      · rcases key x5 with rfl | rfl | rfl
                                                        · exact e18 rfl
                                                        · exact e15 rfl
                                                        · exact e20 rfl
                                                    · exact e4 rfl
                                                    · exact e5 rfl
                                                  · exact e17 rfl
                                                · exact e55 rfl
                                                · exact e27 rfl
                                              · exact e12 rfl
                                              · exact e37 rfl
                                          · exact e60 rfl
                                        · exact e44 rfl
                                        · exact e25 rfl
                                    · exact e50 rfl
                                    · exact e49 rfl
                                · exact e46 rfl
                              · exact e58 rfl
                            · exact e38 rfl
                            · exact e41 rfl
                        · exact e22 rfl
                      · exact e29 rfl
                      · rcases key x5 with rfl | rfl | rfl
                        · rcases key x13 with rfl | rfl | rfl
                          · exact e19 rfl
                          · exact e12 rfl
                          · rcases key x30 with rfl | rfl | rfl
                            · exact e64 rfl
                            · rcases key x4 with rfl | rfl | rfl
                              · exact e15 rfl
                              · exact e17 rfl
                              · rcases key x32 with rfl | rfl | rfl
                                · rcases key x22 with rfl | rfl | rfl
                                  · exact e55 rfl
                                  · rcases key x8 with rfl | rfl | rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e5 rfl
                                      · rcases key x33 with rfl | rfl | rfl
                                        · exact e20 rfl
                                        · exact e6 rfl
                                        · rcases key x2 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · rcases key x15 with rfl | rfl | rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e42 rfl
                                              · exact e10 rfl
                                              · rcases key x27 with rfl | rfl | rfl
                                                · exact e43 rfl
                                                · rcases key x19 with rfl | rfl | rfl
                                                  · exact e26 rfl
                                                  · exact e50 rfl
                                                  · exact e49 rfl
                                                · exact e58 rfl
                                            · exact e38 rfl
                                            · rcases key x17 with rfl | rfl | rfl
                                              · exact e34 rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · rcases key x29 with rfl | rfl | rfl
                                                  · exact e56 rfl
                                                  · exact e46 rfl
                                                  · exact e30 rfl
                                                · exact e10 rfl
                                                · exact e42 rfl
                                              · exact e41 rfl
                                          · exact e11 rfl
                                      · exact e4 rfl
                                    · exact e27 rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · exact e45 rfl
                                      · rcases key x27 with rfl | rfl | rfl
                                        · rcases key x15 with rfl | rfl | rfl
                                          · exact e43 rfl
                                          · exact e38 rfl
                                          · rcases key x17 with rfl | rfl | rfl
                                            · exact e34 rfl
                                            · rcases key x29 with rfl | rfl | rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · exact e56 rfl
                                                · rcases key x19 with rfl | rfl | rfl
                                                  · exact e50 rfl
                                                  · exact e49 rfl
                                                  · exact e26 rfl
                                                · exact e42 rfl
                                              · exact e46 rfl
                                              · exact e30 rfl
                                            · exact e41 rfl
                                        · exact e44 rfl
                                        · exact e58 rfl
                                      · exact e25 rfl
                                  · exact e16 rfl
                                · exact e65 rfl
                                · exact e60 rfl
                            · exact e37 rfl
                        · rcases key x4 with rfl | rfl | rfl
                          · rcases key x15 with rfl | rfl | rfl
                            · rcases key x27 with rfl | rfl | rfl
                              · exact e43 rfl
                              · rcases key x23 with rfl | rfl | rfl
                                · exact e42 rfl
                                · rcases key x29 with rfl | rfl | rfl
                                  · rcases key x33 with rfl | rfl | rfl
                                    · exact e63 rfl
                                    · exact e20 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · rcases key x8 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · exact e5 rfl
                                          · rcases key x16 with rfl | rfl | rfl
                                            · rcases key x32 with rfl | rfl | rfl
                                              · exact e45 rfl
                                              · rcases key x22 with rfl | rfl | rfl
                                                · exact e16 rfl
                                                · exact e55 rfl
                                                · exact e27 rfl
                                              · exact e60 rfl
                                            · exact e44 rfl
                                            · exact e25 rfl
                                        · exact e10 rfl
                                        · exact e11 rfl
                                      · exact e6 rfl
                                  · exact e56 rfl
                                  · exact e30 rfl
                                · rcases key x19 with rfl | rfl | rfl
                                  · rcases key x8 with rfl | rfl | rfl
                                    · exact e26 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · exact e5 rfl
                                      · rcases key x33 with rfl | rfl | rfl
                                        · rcases key x2 with rfl | rfl | rfl
                                          · exact e11 rfl
                                          · exact e8 rfl
                                          · exact e10 rfl
                                        · exact e20 rfl
                                        · exact e6 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · rcases key x16 with rfl | rfl | rfl
                                        · rcases key x32 with rfl | rfl | rfl
                                          · exact e45 rfl
                                          · rcases key x22 with rfl | rfl | rfl
                                            · exact e16 rfl
                                            · exact e55 rfl
                                            · exact e27 rfl
                                          · exact e60 rfl
                                        · exact e44 rfl
                                        · exact e25 rfl
                                      · exact e5 rfl
                                  · exact e50 rfl
                                  · exact e49 rfl
                              · exact e58 rfl
                            · exact e38 rfl
                            · rcases key x17 with rfl | rfl | rfl
                              · exact e34 rfl
                              · rcases key x29 with rfl | rfl | rfl
                                · rcases key x23 with rfl | rfl | rfl
                                  · exact e56 rfl
                                  · rcases key x33 with rfl | rfl | rfl
                                    · exact e63 rfl
                                    · exact e20 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · rcases key x8 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · exact e5 rfl
                                          · rcases key x19 with rfl | rfl | rfl
                                            · rcases key x22 with rfl | rfl | rfl
                                              · exact e16 rfl
                                              · rcases key x32 with rfl | rfl | rfl
                                                · rcases key x16 with rfl | rfl | rfl
                                                  · exact e45 rfl
                                                  · rcases key x27 with rfl | rfl | rfl
                                                    · exact e50 rfl
                                                    · exact e44 rfl
                                                    · exact e43 rfl
                                                  · exact e25 rfl
                                                · exact e55 rfl
                                                · exact e60 rfl
                                              · exact e27 rfl
                                            · exact e49 rfl
                                            · exact e26 rfl
                                        · exact e10 rfl
                                        · exact e11 rfl
                                      · exact e6 rfl
                                  · exact e42 rfl
                                · exact e46 rfl
                                · exact e30 rfl
                              · exact e41 rfl
                          · exact e15 rfl
                          · rcases key x30 with rfl | rfl | rfl
                            · exact e64 rfl
                            · rcases key x32 with rfl | rfl | rfl
                              · rcases key x22 with rfl | rfl | rfl
                                · exact e55 rfl
                                · rcases key x8 with rfl | rfl | rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e5 rfl
                                    · rcases key x15 with rfl | rfl | rfl
                                      · rcases key x27 with rfl | rfl | rfl
                                        · exact e43 rfl
                                        · rcases key x19 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · exact e50 rfl
                                          · rcases key x23 with rfl | rfl | rfl
                                            · exact e42 rfl
                                            · rcases key x29 with rfl | rfl | rfl
                                              · rcases key x2 with rfl | rfl | rfl
                                                · exact e8 rfl
                                                · exact e10 rfl
                                                · rcases key x33 with rfl | rfl | rfl
                                                  · exact e63 rfl
                                                  · exact e6 rfl
                                                  · exact e11 rfl
                                              · exact e56 rfl
                                              · exact e30 rfl
                                            · exact e49 rfl
                                        · exact e58 rfl
                                      · exact e38 rfl
                                      · rcases key x17 with rfl | rfl | rfl
                                        · exact e34 rfl
                                        · rcases key x29 with rfl | rfl | rfl
                                          · rcases key x23 with rfl | rfl | rfl
                                            · exact e56 rfl
                                            · rcases key x2 with rfl | rfl | rfl
                                              · exact e8 rfl
                                              · exact e10 rfl
                                              · rcases key x33 with rfl | rfl | rfl
                                                · exact e63 rfl
                                                · exact e6 rfl
                                                · exact e11 rfl
                                            · exact e42 rfl
                                          · exact e46 rfl
                                          · exact e30 rfl
                                        · exact e41 rfl
                                    · exact e4 rfl
                                  · exact e27 rfl
                                  · rcases key x16 with rfl | rfl | rfl
                                    · exact e45 rfl
                                    · rcases key x27 with rfl | rfl | rfl
                                      · rcases key x15 with rfl | rfl | rfl
                                        · exact e43 rfl
                                        · exact e38 rfl
                                        · rcases key x17 with rfl | rfl | rfl
                                          · exact e34 rfl
                                          · rcases key x29 with rfl | rfl | rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e56 rfl
                                              · rcases key x19 with rfl | rfl | rfl
                                                · exact e50 rfl
                                                · exact e49 rfl
                                                · exact e26 rfl
                                              · exact e42 rfl
                                            · exact e46 rfl
                                            · exact e30 rfl
                                          · exact e41 rfl
                                      · exact e44 rfl
                                      · exact e58 rfl
                                    · exact e25 rfl
                                · exact e16 rfl
                              · exact e65 rfl
                              · exact e60 rfl
                            · exact e17 rfl
                        · exact e18 rfl
                    · exact e57 rfl
              · exact e14 rfl
              · exact e61 rfl
            · exact e40 rfl
        · exact e13 rfl
        · exact e24 rfl
      · exact e35 rfl
      · exact e23 rfl
  · rcases key x7 with rfl | rfl | rfl
    · exact e1 rfl
    · rcases key x21 with rfl | rfl | rfl
      · rcases key x26 with rfl | rfl | rfl
        · exact e53 rfl
        · exact e51 rfl
        · rcases key x34 with rfl | rfl | rfl
          · exact e54 rfl
          · exact e52 rfl
          · rcases key x11 with rfl | rfl | rfl
            · rcases key x24 with rfl | rfl | rfl
              · exact e3 rfl
              · rcases key x9 with rfl | rfl | rfl
                · exact e28 rfl
                · exact e29 rfl
                · rcases key x13 with rfl | rfl | rfl
                  · rcases key x5 with rfl | rfl | rfl
                    · exact e19 rfl
                    · rcases key x4 with rfl | rfl | rfl
                      · rcases key x14 with rfl | rfl | rfl
                        · rcases key x12 with rfl | rfl | rfl
                          · exact e33 rfl
                          · exact e23 rfl
                          · rcases key x17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · rcases key x15 with rfl | rfl | rfl
                              · exact e38 rfl
                              · exact e41 rfl
                              · rcases key x29 with rfl | rfl | rfl
                                · rcases key x23 with rfl | rfl | rfl
                                  · exact e56 rfl
                                  · rcases key x33 with rfl | rfl | rfl
                                    · exact e63 rfl
                                    · exact e20 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · rcases key x8 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · exact e5 rfl
                                          · rcases key x19 with rfl | rfl | rfl
                                            · rcases key x27 with rfl | rfl | rfl
                                              · exact e50 rfl
                                              · rcases key x25 with rfl | rfl | rfl
                                                · exact e39 rfl
                                                · exact e58 rfl
                                                · rcases key x16 with rfl | rfl | rfl
                                                  · rcases key x32 with rfl | rfl | rfl
                                                    · exact e45 rfl
                                                    · rcases key x22 with rfl | rfl | rfl
                                                      · exact e16 rfl
                                                      · exact e55 rfl
                                                      · exact e27 rfl
                                                    · exact e60 rfl
                                                  · exact e44 rfl
                                                  · exact e25 rfl
                                              · exact e43 rfl
                                            · exact e49 rfl
                                            · exact e26 rfl
                                        · exact e10 rfl
                                        · exact e11 rfl
                                      · exact e6 rfl
                                  · exact e42 rfl
                                · exact e46 rfl
                                · exact e30 rfl
                            · exact e34 rfl
                        · rcases key x15 with rfl | rfl | rfl
                          · rcases key x23 with rfl | rfl | rfl
                            · exact e42 rfl
                            · rcases key x29 with rfl | rfl | rfl
                              · rcases key x33 with rfl | rfl | rfl
                                · exact e63 rfl
                                · exact e20 rfl
                                · rcases key x1 with rfl | rfl | rfl
                                  · exact e4 rfl
                                  · rcases key x2 with rfl | rfl | rfl
                                    · rcases key x8 with rfl | rfl | rfl
                                      · exact e8 rfl
                                      · exact e5 rfl
                                      · rcases key x19 with rfl | rfl | rfl
                                        · rcases key x22 with rfl | rfl | rfl
                                          · exact e16 rfl
                                          · rcases key x25 with rfl | rfl | rfl
                                            · rcases key x32 with rfl | rfl | rfl
                                              · exact e60 rfl
                                              · exact e55 rfl
                                              · rcases key x30 with rfl | rfl | rfl
                                                · exact e17 rfl
                                                · rcases key x31 with rfl | rfl | rfl
                                                  · exact e59 rfl
                                                  · exact e64 rfl
                                                  · exact e14 rfl
                                                · exact e65 rfl
                                            · exact e39 rfl
                                            · rcases key x32 with rfl | rfl | rfl
                                              · rcases key x16 with rfl | rfl | rfl
                                                · exact e45 rfl
                                                · rcases key x27 with rfl | rfl | rfl
                                                  · exact e43 rfl
                                                  · exact e44 rfl
                                                  · exact e58 rfl
                                                · exact e25 rfl
                                              · exact e55 rfl
                                              · exact e60 rfl
                                          · exact e27 rfl
                                        · exact e49 rfl
                                        · exact e26 rfl
                                    · exact e10 rfl
                                    · exact e11 rfl
                                  · exact e6 rfl
                              · exact e56 rfl
                              · exact e30 rfl
                            · rcases key x25 with rfl | rfl | rfl
                              · rcases key x31 with rfl | rfl | rfl
                                · exact e59 rfl
                                · rcases key x30 with rfl | rfl | rfl
                                  · exact e17 rfl
                                  · exact e64 rfl
                                  · rcases key x32 with rfl | rfl | rfl
                                    · exact e60 rfl
                                    · rcases key x22 with rfl | rfl | rfl
                                      · exact e16 rfl
                                      · exact e55 rfl
                                      · rcases key x8 with rfl | rfl | rfl
                                        · rcases key x2 with rfl | rfl | rfl
                                          · exact e8 rfl
                                          · rcases key x16 with rfl | rfl | rfl
                                            · exact e25 rfl
                                            · exact e45 rfl
                                            · rcases key x19 with rfl | rfl | rfl
                                              · exact e26 rfl
                                              · rcases key x27 with rfl | rfl | rfl
                                                · exact e43 rfl
                                                · exact e50 rfl
                                                · exact e44 rfl
                                              · exact e49 rfl
                                          · exact e10 rfl
                                        · rcases key x1 with rfl | rfl | rfl
                                          · exact e4 rfl
                                          · exact e5 rfl
                                          · rcases key x33 with rfl | rfl | rfl
                                            · rcases key x2 with rfl | rfl | rfl
                                              · exact e11 rfl
                                              · exact e8 rfl
                                              · exact e10 rfl
                                            · exact e20 rfl
                                            · exact e6 rfl
                                        · exact e27 rfl
                                    · exact e65 rfl
                                · exact e14 rfl
                              · exact e39 rfl
                              · rcases key x27 with rfl | rfl | rfl
                                · exact e43 rfl
                                · rcases key x19 with rfl | rfl | rfl
                                  · rcases key x8 with rfl | rfl | rfl
                                    · exact e26 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · exact e5 rfl
                                      · rcases key x33 with rfl | rfl | rfl
                                        · rcases key x2 with rfl | rfl | rfl
                                          · exact e11 rfl
                                          · exact e8 rfl
                                          · exact e10 rfl
                                        · exact e20 rfl
                                        · exact e6 rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e4 rfl
                                      · rcases key x16 with rfl | rfl | rfl
                                        · rcases key x32 with rfl | rfl | rfl
                                          · exact e45 rfl
                                          · rcases key x22 with rfl | rfl | rfl
                                            · exact e16 rfl
                                            · exact e55 rfl
                                            · exact e27 rfl
                                          · exact e60 rfl
                                        · exact e44 rfl
                                        · exact e25 rfl
                                      · exact e5 rfl
                                  · exact e50 rfl
                                  · exact e49 rfl
                                · exact e58 rfl
                          · exact e38 rfl
                          · rcases key x17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · rcases key x29 with rfl | rfl | rfl
                              · rcases key x23 with rfl | rfl | rfl
                                · exact e56 rfl
                                · rcases key x33 with rfl | rfl | rfl
                                  · exact e63 rfl
                                  · exact e20 rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e4 rfl
                                    · rcases key x2 with rfl | rfl | rfl
                                      · rcases key x8 with rfl | rfl | rfl
                                        · exact e8 rfl
                                        · exact e5 rfl
                                        · rcases key x19 with rfl | rfl | rfl
                                          · rcases key x27 with rfl | rfl | rfl
                                            · exact e50 rfl
                                            · rcases key x16 with rfl | rfl | rfl
                                              · rcases key x22 with rfl | rfl | rfl
                                                · exact e16 rfl
                                                · rcases key x32 with rfl | rfl | rfl
                                                  · exact e45 rfl
                                                  · exact e55 rfl
                                                  · rcases key x25 with rfl | rfl | rfl
                                                    · rcases key x30 with rfl | rfl | rfl
                                                      · exact e17 rfl
                                                      · rcases key x31 with rfl | rfl | rfl
                                                        · exact e59 rfl
                                                        · exact e64 rfl
                                                        · exact e14 rfl
                                                      · exact e65 rfl
                                                    · exact e39 rfl
                                                    · exact e60 rfl
                                                · exact e27 rfl
                                              · exact e44 rfl
                                              · exact e25 rfl
                                            · exact e43 rfl
                                          · exact e49 rfl
                                          · exact e26 rfl
                                      · exact e10 rfl
                                      · exact e11 rfl
                                    · exact e6 rfl
                                · exact e42 rfl
                              · exact e46 rfl
                              · exact e30 rfl
                            · exact e41 rfl
                        · exact e40 rfl
                      · exact e15 rfl
                      · rcases key x30 with rfl | rfl | rfl
                        · exact e37 rfl
                        · rcases key x31 with rfl | rfl | rfl
                          · rcases key x14 with rfl | rfl | rfl
                            · rcases key x12 with rfl | rfl | rfl
                              · exact e33 rfl
                              · exact e23 rfl
                              · rcases key x17 with rfl | rfl | rfl
                                · exact e31 rfl
                                · rcases key x15 with rfl | rfl | rfl
                                  · exact e38 rfl
                                  · exact e41 rfl
                                  · rcases key x29 with rfl | rfl | rfl
                                    · rcases key x23 with rfl | rfl | rfl
                                      · exact e56 rfl
                                      · rcases key x33 with rfl | rfl | rfl
                                        · exact e63 rfl
                                        · exact e20 rfl
                                        · rcases key x2 with rfl | rfl | rfl
                                          · rcases key x8 with rfl | rfl | rfl
                                            · exact e8 rfl
                                            · rcases key x22 with rfl | rfl | rfl
                                              · rcases key x32 with rfl | rfl | rfl
                                                · exact e55 rfl
                                                · exact e65 rfl
                                                · rcases key x16 with rfl | rfl | rfl
                                                  · rcases key x27 with rfl | rfl | rfl
                                                    · exact e44 rfl
                                                    · rcases key x25 with rfl | rfl | rfl
                                                      · exact e39 rfl
                                                      · exact e58 rfl
                                                      · exact e60 rfl
                                                    · exact e43 rfl
                                                  · exact e25 rfl
                                                  · exact e45 rfl
                                              · exact e27 rfl
                                              · exact e16 rfl
                                            · rcases key x19 with rfl | rfl | rfl
                                              · rcases key x27 with rfl | rfl | rfl
                                                · exact e50 rfl
                                                · rcases key x16 with rfl | rfl | rfl
                                                  · rcases key x32 with rfl | rfl | rfl
                                                    · exact e45 rfl
                                                    · exact e65 rfl
                                                    · rcases key x25 with rfl | rfl | rfl
                                                      · exact e39 rfl
                                                      · exact e58 rfl
                                                      · exact e60 rfl
                                                  · exact e44 rfl
                                                  · exact e25 rfl
                                                · exact e43 rfl
                                              · exact e49 rfl
                                              · exact e26 rfl
                                          · exact e10 rfl
                                          · exact e11 rfl
                                      · exact e42 rfl
                                    · exact e46 rfl
                                    · exact e30 rfl
                                · exact e34 rfl
                            · rcases key x25 with rfl | rfl | rfl
                              · exact e59 rfl
                              · exact e39 rfl
                              · rcases key x32 with rfl | rfl | rfl
                                · rcases key x22 with rfl | rfl | rfl
                                  · exact e55 rfl
                                  · rcases key x8 with rfl | rfl | rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e5 rfl
                                      · rcases key x15 with rfl | rfl | rfl
                                        · rcases key x27 with rfl | rfl | rfl
                                          · exact e43 rfl
                                          · rcases key x19 with rfl | rfl | rfl
                                            · exact e26 rfl
                                            · exact e50 rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e42 rfl
                                              · rcases key x29 with rfl | rfl | rfl
                                                · rcases key x2 with rfl | rfl | rfl
                                                  · exact e8 rfl
                                                  · exact e10 rfl
                                                  · rcases key x33 with rfl | rfl | rfl
                                                    · exact e63 rfl
                                                    · exact e6 rfl
                                                    · exact e11 rfl
                                                · exact e56 rfl
                                                · exact e30 rfl
                                              · exact e49 rfl
                                          · exact e58 rfl
                                        · exact e38 rfl
                                        · rcases key x17 with rfl | rfl | rfl
                                          · exact e31 rfl
                                          · rcases key x29 with rfl | rfl | rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e56 rfl
                                              · rcases key x2 with rfl | rfl | rfl
                                                · exact e8 rfl
                                                · exact e10 rfl
                                                · rcases key x33 with rfl | rfl | rfl
                                                  · exact e63 rfl
                                                  · exact e6 rfl
                                                  · exact e11 rfl
                                              · exact e42 rfl
                                            · exact e46 rfl
                                            · exact e30 rfl
                                          · exact e41 rfl
                                      · exact e4 rfl
                                    · exact e27 rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · exact e45 rfl
                                      · rcases key x27 with rfl | rfl | rfl
                                        · rcases key x15 with rfl | rfl | rfl
                                          · exact e43 rfl
                                          · exact e38 rfl
                                          · rcases key x17 with rfl | rfl | rfl
                                            · exact e31 rfl
                                            · rcases key x29 with rfl | rfl | rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · exact e56 rfl
                                                · rcases key x19 with rfl | rfl | rfl
                                                  · exact e50 rfl
                                                  · exact e49 rfl
                                                  · exact e26 rfl
                                                · exact e42 rfl
                                              · exact e46 rfl
                                              · exact e30 rfl
                                            · exact e41 rfl
                                        · exact e44 rfl
                                        · exact e58 rfl
                                      · exact e25 rfl
                                  · exact e16 rfl
                                · exact e65 rfl
                                · exact e60 rfl
                            · exact e40 rfl
                          · exact e64 rfl
                          · exact e14 rfl
                        · exact e17 rfl
                    · exact e18 rfl
                  · exact e36 rfl
                  · exact e12 rfl
              · exact e57 rfl
            · exact e22 rfl
            · exact e32 rfl
      · exact e24 rfl
      · exact e13 rfl
    · rcases key x12 with rfl | rfl | rfl
      · rcases key x11 with rfl | rfl | rfl
        · rcases key x34 with rfl | rfl | rfl
          · exact e32 rfl
          · exact e52 rfl
          · rcases key x24 with rfl | rfl | rfl
            · exact e3 rfl
            · rcases key x9 with rfl | rfl | rfl
              · exact e28 rfl
              · exact e29 rfl
              · rcases key x13 with rfl | rfl | rfl
                · rcases key x5 with rfl | rfl | rfl
                  · exact e19 rfl
                  · rcases key x4 with rfl | rfl | rfl
                    · rcases key x14 with rfl | rfl | rfl
                      · exact e33 rfl
                      · rcases key x15 with rfl | rfl | rfl
                        · rcases key x23 with rfl | rfl | rfl
                          · exact e42 rfl
                          · rcases key x29 with rfl | rfl | rfl
                            · rcases key x33 with rfl | rfl | rfl
                              · exact e63 rfl
                              · exact e20 rfl
                              · rcases key x1 with rfl | rfl | rfl
                                · exact e4 rfl
                                · rcases key x2 with rfl | rfl | rfl
                                  · rcases key x8 with rfl | rfl | rfl
                                    · exact e8 rfl
                                    · exact e5 rfl
                                    · rcases key x19 with rfl | rfl | rfl
                                      · rcases key x22 with rfl | rfl | rfl
                                        · exact e16 rfl
                                        · rcases key x25 with rfl | rfl | rfl
                                          · rcases key x31 with rfl | rfl | rfl
                                            · exact e59 rfl
                                            · rcases key x32 with rfl | rfl | rfl
                                              · exact e60 rfl
                                              · exact e55 rfl
                                              · rcases key x30 with rfl | rfl | rfl
                                                · exact e17 rfl
                                                · exact e64 rfl
                                                · exact e65 rfl
                                            · exact e14 rfl
                                          · exact e39 rfl
                                          · rcases key x32 with rfl | rfl | rfl
                                            · rcases key x16 with rfl | rfl | rfl
                                              · exact e45 rfl
                                              · rcases key x27 with rfl | rfl | rfl
                                                · exact e43 rfl
                                                · exact e44 rfl
                                                · exact e58 rfl
                                              · exact e25 rfl
                                            · exact e55 rfl
                                            · exact e60 rfl
                                        · exact e27 rfl
                                      · exact e49 rfl
                                      · exact e26 rfl
                                  · exact e10 rfl
                                  · exact e11 rfl
                                · exact e6 rfl
                            · exact e56 rfl
                            · exact e30 rfl
                          · rcases key x25 with rfl | rfl | rfl
                            · rcases key x31 with rfl | rfl | rfl
                              · exact e59 rfl
                              · rcases key x30 with rfl | rfl | rfl
                                · exact e17 rfl
                                · exact e64 rfl
                                · rcases key x32 with rfl | rfl | rfl
                                  · exact e60 rfl
                                  · rcases key x22 with rfl | rfl | rfl
                                    · exact e16 rfl
                                    · exact e55 rfl
                                    · rcases key x8 with rfl | rfl | rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · exact e8 rfl
                                        · rcases key x16 with rfl | rfl | rfl
                                          · exact e25 rfl
                                          · exact e45 rfl
                                          · rcases key x19 with rfl | rfl | rfl
                                            · exact e26 rfl
                                            · rcases key x27 with rfl | rfl | rfl
                                              · exact e43 rfl
                                              · exact e50 rfl
                                              · exact e44 rfl
                                            · exact e49 rfl
                                        · exact e10 rfl
                                      · rcases key x1 with rfl | rfl | rfl
                                        · exact e4 rfl
                                        · exact e5 rfl
                                        · rcases key x33 with rfl | rfl | rfl
                                          · rcases key x2 with rfl | rfl | rfl
                                            · exact e11 rfl
                                            · exact e8 rfl
                                            · exact e10 rfl
                                          · exact e20 rfl
                                          · exact e6 rfl
                                      · exact e27 rfl
                                  · exact e65 rfl
                              · exact e14 rfl
                            · exact e39 rfl
                            · rcases key x27 with rfl | rfl | rfl
                              · exact e43 rfl
                              · rcases key x19 with rfl | rfl | rfl
                                · rcases key x8 with rfl | rfl | rfl
                                  · exact e26 rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e4 rfl
                                    · exact e5 rfl
                                    · rcases key x33 with rfl | rfl | rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · exact e11 rfl
                                        · exact e8 rfl
                                        · exact e10 rfl
                                      · exact e20 rfl
                                      · exact e6 rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e4 rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · rcases key x32 with rfl | rfl | rfl
                                        · exact e45 rfl
                                        · rcases key x22 with rfl | rfl | rfl
                                          · exact e16 rfl
                                          · exact e55 rfl
                                          · exact e27 rfl
                                        · exact e60 rfl
                                      · exact e44 rfl
                                      · exact e25 rfl
                                    · exact e5 rfl
                                · exact e50 rfl
                                · exact e49 rfl
                              · exact e58 rfl
                        · exact e38 rfl
                        · rcases key x17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · rcases key x29 with rfl | rfl | rfl
                            · rcases key x23 with rfl | rfl | rfl
                              · exact e56 rfl
                              · rcases key x33 with rfl | rfl | rfl
                                · exact e63 rfl
                                · exact e20 rfl
                                · rcases key x1 with rfl | rfl | rfl
                                  · exact e4 rfl
                                  · rcases key x2 with rfl | rfl | rfl
                                    · rcases key x8 with rfl | rfl | rfl
                                      · exact e8 rfl
                                      · exact e5 rfl
                                      · rcases key x19 with rfl | rfl | rfl
                                        · rcases key x27 with rfl | rfl | rfl
                                          · exact e50 rfl
                                          · rcases key x16 with rfl | rfl | rfl
                                            · rcases key x22 with rfl | rfl | rfl
                                              · exact e16 rfl
                                              · rcases key x32 with rfl | rfl | rfl
                                                · exact e45 rfl
                                                · exact e55 rfl
                                                · rcases key x25 with rfl | rfl | rfl
                                                  · rcases key x31 with rfl | rfl | rfl
                                                    · exact e59 rfl
                                                    · rcases key x30 with rfl | rfl | rfl
                                                      · exact e17 rfl
                                                      · exact e64 rfl
                                                      · exact e65 rfl
                                                    · exact e14 rfl
                                                  · exact e39 rfl
                                                  · exact e60 rfl
                                              · exact e27 rfl
                                            · exact e44 rfl
                                            · exact e25 rfl
                                          · exact e43 rfl
                                        · exact e49 rfl
                                        · exact e26 rfl
                                    · exact e10 rfl
                                    · exact e11 rfl
                                  · exact e6 rfl
                              · exact e42 rfl
                            · exact e46 rfl
                            · exact e30 rfl
                          · exact e41 rfl
                      · rcases key x26 with rfl | rfl | rfl
                        · rcases key x31 with rfl | rfl | rfl
                          · exact e61 rfl
                          · rcases key x25 with rfl | rfl | rfl
                            · rcases key x30 with rfl | rfl | rfl
                              · exact e17 rfl
                              · exact e64 rfl
                              · rcases key x32 with rfl | rfl | rfl
                                · exact e60 rfl
                                · rcases key x22 with rfl | rfl | rfl
                                  · exact e16 rfl
                                  · exact e55 rfl
                                  · rcases key x21 with rfl | rfl | rfl
                                    · exact e53 rfl
                                    · rcases key x8 with rfl | rfl | rfl
                                      · rcases key x16 with rfl | rfl | rfl
                                        · exact e25 rfl
                                        · exact e45 rfl
                                        · rcases key x27 with rfl | rfl | rfl
                                          · exact e58 rfl
                                          · rcases key x15 with rfl | rfl | rfl
                                            · rcases key x19 with rfl | rfl | rfl
                                              · exact e26 rfl
                                              · exact e50 rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · exact e42 rfl
                                                · rcases key x29 with rfl | rfl | rfl
                                                  · rcases key x33 with rfl | rfl | rfl
                                                    · exact e63 rfl
                                                    · exact e20 rfl
                                                    · rcases key x2 with rfl | rfl | rfl
                                                      · exact e8 rfl
                                                      · exact e10 rfl
                                                      · exact e11 rfl
                                                  · exact e56 rfl
                                                  · exact e30 rfl
                                                · exact e49 rfl
                                            · exact e43 rfl
                                            · exact e38 rfl
                                          · exact e44 rfl
                                      · rcases key x1 with rfl | rfl | rfl
                                        · exact e4 rfl
                                        · exact e5 rfl
                                        · rcases key x33 with rfl | rfl | rfl
                                          · rcases key x29 with rfl | rfl | rfl
                                            · exact e63 rfl
                                            · rcases key x2 with rfl | rfl | rfl
                                              · exact e11 rfl
                                              · exact e8 rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · rcases key x15 with rfl | rfl | rfl
                                                  · exact e42 rfl
                                                  · rcases key x27 with rfl | rfl | rfl
                                                    · exact e58 rfl
                                                    · exact e43 rfl
                                                    · rcases key x19 with rfl | rfl | rfl
                                                      · exact e49 rfl
                                                      · exact e26 rfl
                                                      · exact e50 rfl
                                                  · exact e38 rfl
                                                · exact e56 rfl
                                                · exact e10 rfl
                                            · exact e30 rfl
                                          · exact e20 rfl
                                          · exact e6 rfl
                                      · exact e27 rfl
                                    · exact e13 rfl
                                · exact e65 rfl
                            · exact e59 rfl
                            · exact e39 rfl
                          · exact e14 rfl
                        · exact e51 rfl
                        · exact e40 rfl
                    · exact e15 rfl
                    · rcases key x30 with rfl | rfl | rfl
                      · exact e37 rfl
                      · rcases key x31 with rfl | rfl | rfl
                        · rcases key x26 with rfl | rfl | rfl
                          · exact e61 rfl
                          · exact e51 rfl
                          · rcases key x14 with rfl | rfl | rfl
                            · exact e33 rfl
                            · rcases key x25 with rfl | rfl | rfl
                              · exact e59 rfl
                              · exact e39 rfl
                              · rcases key x32 with rfl | rfl | rfl
                                · rcases key x22 with rfl | rfl | rfl
                                  · exact e55 rfl
                                  · rcases key x8 with rfl | rfl | rfl
                                    · rcases key x1 with rfl | rfl | rfl
                                      · exact e5 rfl
                                      · rcases key x15 with rfl | rfl | rfl
                                        · rcases key x27 with rfl | rfl | rfl
                                          · exact e43 rfl
                                          · rcases key x19 with rfl | rfl | rfl
                                            · exact e26 rfl
                                            · exact e50 rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e42 rfl
                                              · rcases key x29 with rfl | rfl | rfl
                                                · rcases key x2 with rfl | rfl | rfl
                                                  · exact e8 rfl
                                                  · exact e10 rfl
                                                  · rcases key x33 with rfl | rfl | rfl
                                                    · exact e63 rfl
                                                    · exact e6 rfl
                                                    · exact e11 rfl
                                                · exact e56 rfl
                                                · exact e30 rfl
                                              · exact e49 rfl
                                          · exact e58 rfl
                                        · exact e38 rfl
                                        · rcases key x17 with rfl | rfl | rfl
                                          · exact e31 rfl
                                          · rcases key x29 with rfl | rfl | rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e56 rfl
                                              · rcases key x2 with rfl | rfl | rfl
                                                · exact e8 rfl
                                                · exact e10 rfl
                                                · rcases key x33 with rfl | rfl | rfl
                                                  · exact e63 rfl
                                                  · exact e6 rfl
                                                  · exact e11 rfl
                                              · exact e42 rfl
                                            · exact e46 rfl
                                            · exact e30 rfl
                                          · exact e41 rfl
                                      · exact e4 rfl
                                    · exact e27 rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · exact e45 rfl
                                      · rcases key x27 with rfl | rfl | rfl
                                        · rcases key x15 with rfl | rfl | rfl
                                          · exact e43 rfl
                                          · exact e38 rfl
                                          · rcases key x17 with rfl | rfl | rfl
                                            · exact e31 rfl
                                            · rcases key x29 with rfl | rfl | rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · exact e56 rfl
                                                · rcases key x19 with rfl | rfl | rfl
                                                  · exact e50 rfl
                                                  · exact e49 rfl
                                                  · exact e26 rfl
                                                · exact e42 rfl
                                              · exact e46 rfl
                                              · exact e30 rfl
                                            · exact e41 rfl
                                        · exact e44 rfl
                                        · exact e58 rfl
                                      · exact e25 rfl
                                  · exact e16 rfl
                                · exact e65 rfl
                                · exact e60 rfl
                            · exact e40 rfl
                        · exact e64 rfl
                        · exact e14 rfl
                      · exact e17 rfl
                  · exact e18 rfl
                · exact e36 rfl
                · exact e12 rfl
            · exact e57 rfl
        · rcases key x17 with rfl | rfl | rfl
          · exact e34 rfl
          · exact e31 rfl
          · rcases key x9 with rfl | rfl | rfl
            · rcases key x29 with rfl | rfl | rfl
              · exact e30 rfl
              · rcases key x5 with rfl | rfl | rfl
                · exact e18 rfl
                · rcases key x13 with rfl | rfl | rfl
                  · rcases key x4 with rfl | rfl | rfl
                    · rcases key x14 with rfl | rfl | rfl
                      · exact e33 rfl
                      · rcases key x15 with rfl | rfl | rfl
                        · rcases key x23 with rfl | rfl | rfl
                          · exact e42 rfl
                          · exact e56 rfl
                          · rcases key x25 with rfl | rfl | rfl
                            · rcases key x31 with rfl | rfl | rfl
                              · exact e59 rfl
                              · rcases key x30 with rfl | rfl | rfl
                                · exact e17 rfl
                                · exact e64 rfl
                                · rcases key x32 with rfl | rfl | rfl
                                  · exact e60 rfl
                                  · rcases key x22 with rfl | rfl | rfl
                                    · exact e16 rfl
                                    · exact e55 rfl
                                    · rcases key x8 with rfl | rfl | rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · exact e8 rfl
                                        · rcases key x16 with rfl | rfl | rfl
                                          · exact e25 rfl
                                          · exact e45 rfl
                                          · rcases key x19 with rfl | rfl | rfl
                                            · exact e26 rfl
                                            · rcases key x27 with rfl | rfl | rfl
                                              · exact e43 rfl
                                              · exact e50 rfl
                                              · exact e44 rfl
                                            · exact e49 rfl
                                        · exact e10 rfl
                                      · rcases key x1 with rfl | rfl | rfl
                                        · exact e4 rfl
                                        · exact e5 rfl
                                        · rcases key x2 with rfl | rfl | rfl
                                          · rcases key x33 with rfl | rfl | rfl
                                            · exact e11 rfl
                                            · exact e20 rfl
                                            · exact e6 rfl
                                          · exact e8 rfl
                                          · exact e10 rfl
                                      · exact e27 rfl
                                  · exact e65 rfl
                              · exact e14 rfl
                            · exact e39 rfl
                            · rcases key x27 with rfl | rfl | rfl
                              · exact e43 rfl
                              · rcases key x19 with rfl | rfl | rfl
                                · rcases key x8 with rfl | rfl | rfl
                                  · exact e26 rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e4 rfl
                                    · exact e5 rfl
                                    · rcases key x2 with rfl | rfl | rfl
                                      · rcases key x33 with rfl | rfl | rfl
                                        · exact e11 rfl
                                        · exact e20 rfl
                                        · exact e6 rfl
                                      · exact e8 rfl
                                      · exact e10 rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e4 rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · rcases key x32 with rfl | rfl | rfl
                                        · exact e45 rfl
                                        · rcases key x22 with rfl | rfl | rfl
                                          · exact e16 rfl
                                          · exact e55 rfl
                                          · exact e27 rfl
                                        · exact e60 rfl
                                      · exact e44 rfl
                                      · exact e25 rfl
                                    · exact e5 rfl
                                · exact e50 rfl
                                · exact e49 rfl
                              · exact e58 rfl
                        · exact e38 rfl
                        · exact e41 rfl
                      · rcases key x26 with rfl | rfl | rfl
                        · rcases key x31 with rfl | rfl | rfl
                          · exact e61 rfl
                          · rcases key x25 with rfl | rfl | rfl
                            · rcases key x21 with rfl | rfl | rfl
                              · exact e53 rfl
                              · rcases key x30 with rfl | rfl | rfl
                                · exact e17 rfl
                                · exact e64 rfl
                                · rcases key x32 with rfl | rfl | rfl
                                  · exact e60 rfl
                                  · rcases key x22 with rfl | rfl | rfl
                                    · exact e16 rfl
                                    · exact e55 rfl
                                    · rcases key x8 with rfl | rfl | rfl
                                      · rcases key x16 with rfl | rfl | rfl
                                        · exact e25 rfl
                                        · exact e45 rfl
                                        · rcases key x27 with rfl | rfl | rfl
                                          · exact e58 rfl
                                          · rcases key x15 with rfl | rfl | rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e42 rfl
                                              · exact e56 rfl
                                              · rcases key x19 with rfl | rfl | rfl
                                                · exact e26 rfl
                                                · exact e50 rfl
                                                · exact e49 rfl
                                            · exact e43 rfl
                                            · exact e38 rfl
                                          · exact e44 rfl
                                      · rcases key x1 with rfl | rfl | rfl
                                        · exact e4 rfl
                                        · exact e5 rfl
                                        · rcases key x33 with rfl | rfl | rfl
                                          · rcases key x2 with rfl | rfl | rfl
                                            · exact e11 rfl
                                            · exact e8 rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · rcases key x15 with rfl | rfl | rfl
                                                · exact e42 rfl
                                                · rcases key x27 with rfl | rfl | rfl
                                                  · exact e58 rfl
                                                  · exact e43 rfl
                                                  · rcases key x19 with rfl | rfl | rfl
                                                    · exact e49 rfl
                                                    · exact e26 rfl
                                                    · exact e50 rfl
                                                · exact e38 rfl
                                              · exact e56 rfl
                                              · exact e10 rfl
                                          · exact e20 rfl
                                          · exact e6 rfl
                                      · exact e27 rfl
                                  · exact e65 rfl
                              · exact e13 rfl
                            · exact e59 rfl
                            · exact e39 rfl
                          · exact e14 rfl
                        · exact e51 rfl
                        · exact e40 rfl
                    · exact e15 rfl
                    · rcases key x30 with rfl | rfl | rfl
                      · exact e37 rfl
                      · rcases key x31 with rfl | rfl | rfl
                        · rcases key x26 with rfl | rfl | rfl
                          · exact e61 rfl
                          · exact e51 rfl
                          · rcases key x14 with rfl | rfl | rfl
                            · exact e33 rfl
                            · rcases key x15 with rfl | rfl | rfl
                              · rcases key x23 with rfl | rfl | rfl
                                · exact e42 rfl
                                · exact e56 rfl
                                · rcases key x25 with rfl | rfl | rfl
                                  · exact e59 rfl
                                  · exact e39 rfl
                                  · rcases key x27 with rfl | rfl | rfl
                                    · exact e43 rfl
                                    · rcases key x32 with rfl | rfl | rfl
                                      · rcases key x16 with rfl | rfl | rfl
                                        · exact e45 rfl
                                        · exact e44 rfl
                                        · rcases key x19 with rfl | rfl | rfl
                                          · rcases key x8 with rfl | rfl | rfl
                                            · exact e26 rfl
                                            · rcases key x22 with rfl | rfl | rfl
                                              · exact e55 rfl
                                              · exact e27 rfl
                                              · exact e16 rfl
                                            · exact e25 rfl
                                          · exact e50 rfl
                                          · exact e49 rfl
                                      · exact e65 rfl
                                      · exact e60 rfl
                                    · exact e58 rfl
                              · exact e38 rfl
                              · exact e41 rfl
                            · exact e40 rfl
                        · exact e64 rfl
                        · exact e14 rfl
                      · exact e17 rfl
                  · exact e19 rfl
                  · exact e12 rfl
                · rcases key x33 with rfl | rfl | rfl
                  · rcases key x4 with rfl | rfl | rfl
                    · rcases key x14 with rfl | rfl | rfl
                      · exact e33 rfl
                      · rcases key x15 with rfl | rfl | rfl
                        · rcases key x23 with rfl | rfl | rfl
                          · exact e42 rfl
                          · exact e56 rfl
                          · rcases key x2 with rfl | rfl | rfl
                            · exact e11 rfl
                            · rcases key x8 with rfl | rfl | rfl
                              · rcases key x19 with rfl | rfl | rfl
                                · exact e26 rfl
                                · rcases key x27 with rfl | rfl | rfl
                                  · exact e43 rfl
                                  · exact e50 rfl
                                  · rcases key x25 with rfl | rfl | rfl
                                    · rcases key x31 with rfl | rfl | rfl
                                      · exact e59 rfl
                                      · rcases key x30 with rfl | rfl | rfl
                                        · exact e17 rfl
                                        · exact e64 rfl
                                        · rcases key x32 with rfl | rfl | rfl
                                          · exact e60 rfl
                                          · rcases key x16 with rfl | rfl | rfl
                                            · exact e25 rfl
                                            · exact e45 rfl
                                            · exact e44 rfl
                                          · exact e65 rfl
                                      · exact e14 rfl
                                    · exact e39 rfl
                                    · exact e58 rfl
                                · exact e49 rfl
                              · exact e8 rfl
                              · rcases key x22 with rfl | rfl | rfl
                                · exact e16 rfl
                                · rcases key x1 with rfl | rfl | rfl
                                  · exact e4 rfl
                                  · rcases key x25 with rfl | rfl | rfl
                                    · rcases key x31 with rfl | rfl | rfl
                                      · exact e59 rfl
                                      · rcases key x30 with rfl | rfl | rfl
                                        · exact e17 rfl
                                        · exact e64 rfl
                                        · rcases key x32 with rfl | rfl | rfl
                                          · exact e60 rfl
                                          · exact e55 rfl
                                          · exact e65 rfl
                                      · exact e14 rfl
                                    · exact e39 rfl
                                    · rcases key x27 with rfl | rfl | rfl
                                      · exact e43 rfl
                                      · rcases key x32 with rfl | rfl | rfl
                                        · rcases key x16 with rfl | rfl | rfl
                                          · exact e45 rfl
                                          · exact e44 rfl
                                          · exact e25 rfl
                                        · exact e55 rfl
                                        · exact e60 rfl
                                      · exact e58 rfl
                                  · exact e5 rfl
                                · exact e27 rfl
                            · exact e10 rfl
                        · exact e38 rfl
                        · exact e41 rfl
                      · rcases key x26 with rfl | rfl | rfl
                        · rcases key x31 with rfl | rfl | rfl
                          · exact e61 rfl
                          · rcases key x25 with rfl | rfl | rfl
                            · rcases key x30 with rfl | rfl | rfl
                              · exact e17 rfl
                              · exact e64 rfl
                              · rcases key x32 with rfl | rfl | rfl
                                · exact e60 rfl
                                · rcases key x21 with rfl | rfl | rfl
                                  · exact e53 rfl
                                  · rcases key x22 with rfl | rfl | rfl
                                    · exact e16 rfl
                                    · exact e55 rfl
                                    · rcases key x8 with rfl | rfl | rfl
                                      · rcases key x16 with rfl | rfl | rfl
                                        · exact e25 rfl
                                        · exact e45 rfl
                                        · rcases key x27 with rfl | rfl | rfl
                                          · exact e58 rfl
                                          · rcases key x15 with rfl | rfl | rfl
                                            · rcases key x23 with rfl | rfl | rfl
                                              · exact e42 rfl
                                              · exact e56 rfl
                                              · rcases key x19 with rfl | rfl | rfl
                                                · exact e26 rfl
                                                · exact e50 rfl
                                                · exact e49 rfl
                                            · exact e43 rfl
                                            · exact e38 rfl
                                          · exact e44 rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · exact e11 rfl
                                        · exact e8 rfl
                                        · rcases key x23 with rfl | rfl | rfl
                                          · rcases key x15 with rfl | rfl | rfl
                                            · exact e42 rfl
                                            · rcases key x27 with rfl | rfl | rfl
                                              · exact e58 rfl
                                              · exact e43 rfl
                                              · rcases key x19 with rfl | rfl | rfl
                                                · exact e49 rfl
                                                · exact e26 rfl
                                                · exact e50 rfl
                                            · exact e38 rfl
                                          · exact e56 rfl
                                          · exact e10 rfl
                                      · exact e27 rfl
                                  · exact e13 rfl
                                · exact e65 rfl
                            · exact e59 rfl
                            · exact e39 rfl
                          · exact e14 rfl
                        · exact e51 rfl
                        · exact e40 rfl
                    · rcases key x1 with rfl | rfl | rfl
                      · exact e6 rfl
                      · exact e4 rfl
                      · rcases key x8 with rfl | rfl | rfl
                        · rcases key x22 with rfl | rfl | rfl
                          · exact e27 rfl
                          · exact e16 rfl
                          · rcases key x14 with rfl | rfl | rfl
                            · exact e33 rfl
                            · rcases key x15 with rfl | rfl | rfl
                              · rcases key x23 with rfl | rfl | rfl
                                · exact e42 rfl
                                · exact e56 rfl
                                · rcases key x19 with rfl | rfl | rfl
                                  · exact e26 rfl
                                  · rcases key x27 with rfl | rfl | rfl
                                    · exact e43 rfl
                                    · exact e50 rfl
                                    · rcases key x25 with rfl | rfl | rfl
                                      · rcases key x31 with rfl | rfl | rfl
                                        · exact e59 rfl
                                        · rcases key x32 with rfl | rfl | rfl
                                          · exact e60 rfl
                                          · rcases key x16 with rfl | rfl | rfl
                                            · exact e25 rfl
                                            · exact e45 rfl
                                            · exact e44 rfl
                                          · exact e55 rfl
                                        · exact e14 rfl
                                      · exact e39 rfl
                                      · exact e58 rfl
                                  · exact e49 rfl
                              · exact e38 rfl
                              · exact e41 rfl
                            · rcases key x26 with rfl | rfl | rfl
                              · rcases key x31 with rfl | rfl | rfl
                                · exact e61 rfl
                                · rcases key x25 with rfl | rfl | rfl
                                  · rcases key x32 with rfl | rfl | rfl
                                    · exact e60 rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · exact e25 rfl
                                      · exact e45 rfl
                                      · rcases key x27 with rfl | rfl | rfl
                                        · exact e58 rfl
                                        · rcases key x15 with rfl | rfl | rfl
                                          · rcases key x23 with rfl | rfl | rfl
                                            · exact e42 rfl
                                            · exact e56 rfl
                                            · rcases key x19 with rfl | rfl | rfl
                                              · exact e26 rfl
                                              · exact e50 rfl
                                              · exact e49 rfl
                                          · exact e43 rfl
                                          · exact e38 rfl
                                        · exact e44 rfl
                                    · exact e55 rfl
                                  · exact e59 rfl
                                  · exact e39 rfl
                                · exact e14 rfl
                              · exact e51 rfl
                              · exact e40 rfl
                        · rcases key x2 with rfl | rfl | rfl
                          · exact e11 rfl
                          · exact e8 rfl
                          · rcases key x23 with rfl | rfl | rfl
                            · rcases key x15 with rfl | rfl | rfl
                              · exact e42 rfl
                              · rcases key x14 with rfl | rfl | rfl
                                · exact e33 rfl
                                · exact e38 rfl
                                · rcases key x26 with rfl | rfl | rfl
                                  · rcases key x31 with rfl | rfl | rfl
                                    · exact e61 rfl
                                    · rcases key x25 with rfl | rfl | rfl
                                      · rcases key x27 with rfl | rfl | rfl
                                        · exact e58 rfl
                                        · exact e43 rfl
                                        · rcases key x19 with rfl | rfl | rfl
                                          · exact e49 rfl
                                          · exact e26 rfl
                                          · exact e50 rfl
                                      · exact e59 rfl
                                      · exact e39 rfl
                                    · exact e14 rfl
                                  · exact e51 rfl
                                  · exact e40 rfl
                              · exact e41 rfl
                            · exact e56 rfl
                            · exact e10 rfl
                        · exact e5 rfl
                    · exact e15 rfl
                  · exact e63 rfl
                  · exact e20 rfl
              · exact e46 rfl
            · exact e28 rfl
            · rcases key x24 with rfl | rfl | rfl
              · exact e3 rfl
              · rcases key x13 with rfl | rfl | rfl
                · rcases key x5 with rfl | rfl | rfl
                  · exact e19 rfl
                  · rcases key x4 with rfl | rfl | rfl
                    · rcases key x14 with rfl | rfl | rfl
                      · exact e33 rfl
                      · rcases key x15 with rfl | rfl | rfl
                        · rcases key x23 with rfl | rfl | rfl
                          · exact e42 rfl
                          · rcases key x29 with rfl | rfl | rfl
                            · rcases key x33 with rfl | rfl | rfl
                              · exact e63 rfl
                              · exact e20 rfl
                              · rcases key x1 with rfl | rfl | rfl
                                · exact e4 rfl
                                · rcases key x2 with rfl | rfl | rfl
                                  · rcases key x8 with rfl | rfl | rfl
                                    · exact e8 rfl
                                    · exact e5 rfl
                                    · rcases key x19 with rfl | rfl | rfl
                                      · rcases key x22 with rfl | rfl | rfl
                                        · exact e16 rfl
                                        · rcases key x25 with rfl | rfl | rfl
                                          · rcases key x31 with rfl | rfl | rfl
                                            · exact e59 rfl
                                            · rcases key x32 with rfl | rfl | rfl
                                              · exact e60 rfl
                                              · exact e55 rfl
                                              · rcases key x30 with rfl | rfl | rfl
                                                · exact e17 rfl
                                                · exact e64 rfl
                                                · exact e65 rfl
                                            · exact e14 rfl
                                          · exact e39 rfl
                                          · rcases key x32 with rfl | rfl | rfl
                                            · rcases key x16 with rfl | rfl | rfl
                                              · exact e45 rfl
                                              · rcases key x27 with rfl | rfl | rfl
                                                · exact e43 rfl
                                                · exact e44 rfl
                                                · exact e58 rfl
                                              · exact e25 rfl
                                            · exact e55 rfl
                                            · exact e60 rfl
                                        · exact e27 rfl
                                      · exact e49 rfl
                                      · exact e26 rfl
                                  · exact e10 rfl
                                  · exact e11 rfl
                                · exact e6 rfl
                            · exact e56 rfl
                            · exact e30 rfl
                          · rcases key x25 with rfl | rfl | rfl
                            · rcases key x31 with rfl | rfl | rfl
                              · exact e59 rfl
                              · rcases key x30 with rfl | rfl | rfl
                                · exact e17 rfl
                                · exact e64 rfl
                                · rcases key x32 with rfl | rfl | rfl
                                  · exact e60 rfl
                                  · rcases key x22 with rfl | rfl | rfl
                                    · exact e16 rfl
                                    · exact e55 rfl
                                    · rcases key x8 with rfl | rfl | rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · exact e8 rfl
                                        · rcases key x16 with rfl | rfl | rfl
                                          · exact e25 rfl
                                          · exact e45 rfl
                                          · rcases key x19 with rfl | rfl | rfl
                                            · exact e26 rfl
                                            · rcases key x27 with rfl | rfl | rfl
                                              · exact e43 rfl
                                              · exact e50 rfl
                                              · exact e44 rfl
                                            · exact e49 rfl
                                        · exact e10 rfl
                                      · rcases key x1 with rfl | rfl | rfl
                                        · exact e4 rfl
                                        · exact e5 rfl
                                        · rcases key x33 with rfl | rfl | rfl
                                          · rcases key x2 with rfl | rfl | rfl
                                            · exact e11 rfl
                                            · exact e8 rfl
                                            · exact e10 rfl
                                          · exact e20 rfl
                                          · exact e6 rfl
                                      · exact e27 rfl
                                  · exact e65 rfl
                              · exact e14 rfl
                            · exact e39 rfl
                            · rcases key x27 with rfl | rfl | rfl
                              · exact e43 rfl
                              · rcases key x19 with rfl | rfl | rfl
                                · rcases key x8 with rfl | rfl | rfl
                                  · exact e26 rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e4 rfl
                                    · exact e5 rfl
                                    · rcases key x33 with rfl | rfl | rfl
                                      · rcases key x2 with rfl | rfl | rfl
                                        · exact e11 rfl
                                        · exact e8 rfl
                                        · exact e10 rfl
                                      · exact e20 rfl
                                      · exact e6 rfl
                                  · rcases key x1 with rfl | rfl | rfl
                                    · exact e4 rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · rcases key x32 with rfl | rfl | rfl
                                        · exact e45 rfl
                                        · rcases key x22 with rfl | rfl | rfl
                                          · exact e16 rfl
                                          · exact e55 rfl
                                          · exact e27 rfl
                                        · exact e60 rfl
                                      · exact e44 rfl
                                      · exact e25 rfl
                                    · exact e5 rfl
                                · exact e50 rfl
                                · exact e49 rfl
                              · exact e58 rfl
                        · exact e38 rfl
                        · exact e41 rfl
                      · rcases key x26 with rfl | rfl | rfl
                        · rcases key x31 with rfl | rfl | rfl
                          · exact e61 rfl
                          · rcases key x25 with rfl | rfl | rfl
                            · rcases key x21 with rfl | rfl | rfl
                              · exact e53 rfl
                              · rcases key x30 with rfl | rfl | rfl
                                · exact e17 rfl
                                · exact e64 rfl
                                · rcases key x32 with rfl | rfl | rfl
                                  · exact e60 rfl
                                  · rcases key x22 with rfl | rfl | rfl
                                    · exact e16 rfl
                                    · exact e55 rfl
                                    · rcases key x8 with rfl | rfl | rfl
                                      · rcases key x16 with rfl | rfl | rfl
                                        · exact e25 rfl
                                        · exact e45 rfl
                                        · rcases key x27 with rfl | rfl | rfl
                                          · exact e58 rfl
                                          · rcases key x15 with rfl | rfl | rfl
                                            · rcases key x19 with rfl | rfl | rfl
                                              · exact e26 rfl
                                              · exact e50 rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · exact e42 rfl
                                                · rcases key x2 with rfl | rfl | rfl
                                                  · exact e8 rfl
                                                  · exact e10 rfl
                                                  · rcases key x33 with rfl | rfl | rfl
                                                    · rcases key x29 with rfl | rfl | rfl
                                                      · exact e63 rfl
                                                      · exact e56 rfl
                                                      · exact e30 rfl
                                                    · exact e20 rfl
                                                    · exact e11 rfl
                                                · exact e49 rfl
                                            · exact e43 rfl
                                            · exact e38 rfl
                                          · exact e44 rfl
                                      · rcases key x1 with rfl | rfl | rfl
                                        · exact e4 rfl
                                        · exact e5 rfl
                                        · rcases key x33 with rfl | rfl | rfl
                                          · rcases key x2 with rfl | rfl | rfl
                                            · exact e11 rfl
                                            · exact e8 rfl
                                            · rcases key x29 with rfl | rfl | rfl
                                              · exact e63 rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · rcases key x15 with rfl | rfl | rfl
                                                  · exact e42 rfl
                                                  · rcases key x27 with rfl | rfl | rfl
                                                    · exact e58 rfl
                                                    · exact e43 rfl
                                                    · rcases key x19 with rfl | rfl | rfl
                                                      · exact e49 rfl
                                                      · exact e26 rfl
                                                      · exact e50 rfl
                                                  · exact e38 rfl
                                                · exact e56 rfl
                                                · exact e10 rfl
                                              · exact e30 rfl
                                          · exact e20 rfl
                                          · exact e6 rfl
                                      · exact e27 rfl
                                  · exact e65 rfl
                              · exact e13 rfl
                            · exact e59 rfl
                            · exact e39 rfl
                          · exact e14 rfl
                        · exact e51 rfl
                        · exact e40 rfl
                    · exact e15 rfl
                    · rcases key x30 with rfl | rfl | rfl
                      · exact e37 rfl
                      · rcases key x31 with rfl | rfl | rfl
                        · rcases key x26 with rfl | rfl | rfl
                          · exact e61 rfl
                          · exact e51 rfl
                          · rcases key x14 with rfl | rfl | rfl
                            · exact e33 rfl
                            · rcases key x15 with rfl | rfl | rfl
                              · rcases key x25 with rfl | rfl | rfl
                                · exact e59 rfl
                                · exact e39 rfl
                                · rcases key x27 with rfl | rfl | rfl
                                  · exact e43 rfl
                                  · rcases key x32 with rfl | rfl | rfl
                                    · rcases key x16 with rfl | rfl | rfl
                                      · exact e45 rfl
                                      · exact e44 rfl
                                      · rcases key x22 with rfl | rfl | rfl
                                        · exact e55 rfl
                                        · rcases key x8 with rfl | rfl | rfl
                                          · rcases key x1 with rfl | rfl | rfl
                                            · exact e5 rfl
                                            · rcases key x19 with rfl | rfl | rfl
                                              · exact e26 rfl
                                              · exact e50 rfl
                                              · rcases key x23 with rfl | rfl | rfl
                                                · exact e42 rfl
                                                · rcases key x2 with rfl | rfl | rfl
                                                  · exact e8 rfl
                                                  · exact e10 rfl
                                                  · rcases key x29 with rfl | rfl | rfl
                                                    · rcases key x33 with rfl | rfl | rfl
                                                      · exact e63 rfl
                                                      · exact e6 rfl
                                                      · exact e11 rfl
                                                    · exact e56 rfl
                                                    · exact e30 rfl
                                                · exact e49 rfl
                                            · exact e4 rfl
                                          · exact e27 rfl
                                          · exact e25 rfl
                                        · exact e16 rfl
                                    · exact e65 rfl
                                    · exact e60 rfl
                                  · exact e58 rfl
                              · exact e38 rfl
                              · exact e41 rfl
                            · exact e40 rfl
                        · exact e64 rfl
                        · exact e14 rfl
                      · exact e17 rfl
                  · exact e18 rfl
                · exact e36 rfl
                · exact e12 rfl
              · exact e29 rfl
        · exact e22 rfl
      · exact e35 rfl
      · exact e23 rfl

end PEqualNP.Outside.L_lib_27413_aux

open PEqualNP.Outside.L_lib_27413_aux in
theorem PEqualNP.Outside.L_lib_27413 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 7), (0, 20), (0, 24), (1, 4), (1, 8), (1, 33), (2, 6), (2, 8), (2, 10), (2, 23), (2, 33), (3, 13), (3, 21), (3, 31), (4, 5), (4, 22), (4, 30), (5, 9), (5, 13), (5, 33), (6, 10), (7, 11), (7, 12), (7, 21), (8, 16), (8, 19), (8, 22), (9, 11), (9, 24), (9, 29), (11, 17), (11, 34), (12, 14), (12, 17), (12, 20), (13, 24), (13, 30), (14, 15), (14, 25), (14, 26), (15, 17), (15, 23), (15, 27), (16, 27), (16, 32), (17, 29), (18, 28), (18, 29), (19, 23), (19, 27), (20, 26), (20, 34), (21, 26), (21, 34), (22, 32), (23, 29), (24, 34), (25, 27), (25, 31), (25, 32), (26, 31), (28, 29), (29, 33), (30, 31), (30, 32)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have h020 : col 0 ≠ col 20 := hcol (0, 20) (by simp)
  rcases key (col 0) with h0 | h0 | h0 <;> rcases key (col 20) with h1 | h1 | h1
  · exact h020 (h0.trans h1.symm)
  · exact main (fun n => col n - 0) (by show col 0 - 0 = 0; rw [h0]; decide) (by show col 20 - 0 = 1; rw [h1]; decide) (fun e he h => hcol e he ((by decide : ∀ x y : Fin 3, x - 0 = y - 0 → x = y) _ _ h))
  · exact main (fun n => 0 - col n) (by show 0 - col 0 = 0; rw [h0]; decide) (by show 0 - col 20 = 1; rw [h1]; decide) (fun e he h => hcol e he ((by decide : ∀ x y : Fin 3, 0 - x = 0 - y → x = y) _ _ h))
  · exact main (fun n => 1 - col n) (by show 1 - col 0 = 0; rw [h0]; decide) (by show 1 - col 20 = 1; rw [h1]; decide) (fun e he h => hcol e he ((by decide : ∀ x y : Fin 3, 1 - x = 1 - y → x = y) _ _ h))
  · exact h020 (h0.trans h1.symm)
  · exact main (fun n => col n - 1) (by show col 0 - 1 = 0; rw [h0]; decide) (by show col 20 - 1 = 1; rw [h1]; decide) (fun e he h => hcol e he ((by decide : ∀ x y : Fin 3, x - 1 = y - 1 → x = y) _ _ h))
  · exact main (fun n => col n - 2) (by show col 0 - 2 = 0; rw [h0]; decide) (by show col 20 - 2 = 1; rw [h1]; decide) (fun e he h => hcol e he ((by decide : ∀ x y : Fin 3, x - 2 = y - 2 → x = y) _ _ h))
  · exact main (fun n => 2 - col n) (by show 2 - col 0 = 0; rw [h0]; decide) (by show 2 - col 20 = 1; rw [h1]; decide) (fun e he h => hcol e he ((by decide : ∀ x y : Fin 3, 2 - x = 2 - y → x = y) _ _ h))
  · exact h020 (h0.trans h1.symm)
