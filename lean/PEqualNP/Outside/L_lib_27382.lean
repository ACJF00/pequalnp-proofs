import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27382_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem aux (col : ℕ → Fin 3) (h20 : col 20 = 0) (h7 : col 7 = 1)
    (hcol : ∀ e ∈ ([(0, 7), (0, 19), (0, 21), (0, 25), (1, 6), (1, 17), (1, 24), (1, 29), (2, 3), (2, 20), (2, 27), (3, 8), (3, 23), (3, 30), (4, 20), (4, 21), (4, 25), (5, 20), (5, 25), (5, 29), (6, 20), (6, 23), (7, 20), (7, 22), (8, 20), (8, 24), (9, 20), (9, 22), (9, 31), (10, 20), (10, 27), (10, 31), (11, 12), (11, 19), (11, 28), (12, 18), (12, 20), (12, 21), (13, 14), (13, 18), (13, 20), (14, 16), (14, 27), (14, 31), (15, 20), (15, 23), (15, 30), (16, 20), (16, 30), (17, 20), (17, 26), (18, 22), (18, 31), (19, 20), (19, 26), (20, 28), (21, 22), (23, 24), (24, 28), (25, 26), (26, 29), (27, 30), (28, 29)] : List (ℕ × ℕ)), col e.1 ≠ col e.2) : False := by
  have key : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have e0 : col 0 ≠ col 7 := hcol (0, 7) (by simp)
  have e1 : col 0 ≠ col 19 := hcol (0, 19) (by simp)
  have e2 : col 0 ≠ col 21 := hcol (0, 21) (by simp)
  have e3 : col 0 ≠ col 25 := hcol (0, 25) (by simp)
  have e4 : col 1 ≠ col 6 := hcol (1, 6) (by simp)
  have e5 : col 1 ≠ col 17 := hcol (1, 17) (by simp)
  have e6 : col 1 ≠ col 24 := hcol (1, 24) (by simp)
  have e7 : col 1 ≠ col 29 := hcol (1, 29) (by simp)
  have e8 : col 2 ≠ col 3 := hcol (2, 3) (by simp)
  have e9 : col 2 ≠ col 20 := hcol (2, 20) (by simp)
  have e10 : col 2 ≠ col 27 := hcol (2, 27) (by simp)
  have e11 : col 3 ≠ col 8 := hcol (3, 8) (by simp)
  have e12 : col 3 ≠ col 23 := hcol (3, 23) (by simp)
  have e13 : col 3 ≠ col 30 := hcol (3, 30) (by simp)
  have e14 : col 4 ≠ col 20 := hcol (4, 20) (by simp)
  have e15 : col 4 ≠ col 21 := hcol (4, 21) (by simp)
  have e16 : col 4 ≠ col 25 := hcol (4, 25) (by simp)
  have e17 : col 5 ≠ col 20 := hcol (5, 20) (by simp)
  have e18 : col 5 ≠ col 25 := hcol (5, 25) (by simp)
  have e19 : col 5 ≠ col 29 := hcol (5, 29) (by simp)
  have e20 : col 6 ≠ col 20 := hcol (6, 20) (by simp)
  have e21 : col 6 ≠ col 23 := hcol (6, 23) (by simp)
  have e22 : col 7 ≠ col 20 := hcol (7, 20) (by simp)
  have e23 : col 7 ≠ col 22 := hcol (7, 22) (by simp)
  have e24 : col 8 ≠ col 20 := hcol (8, 20) (by simp)
  have e25 : col 8 ≠ col 24 := hcol (8, 24) (by simp)
  have e26 : col 9 ≠ col 20 := hcol (9, 20) (by simp)
  have e27 : col 9 ≠ col 22 := hcol (9, 22) (by simp)
  have e28 : col 9 ≠ col 31 := hcol (9, 31) (by simp)
  have e29 : col 10 ≠ col 20 := hcol (10, 20) (by simp)
  have e30 : col 10 ≠ col 27 := hcol (10, 27) (by simp)
  have e31 : col 10 ≠ col 31 := hcol (10, 31) (by simp)
  have e32 : col 11 ≠ col 12 := hcol (11, 12) (by simp)
  have e33 : col 11 ≠ col 19 := hcol (11, 19) (by simp)
  have e34 : col 11 ≠ col 28 := hcol (11, 28) (by simp)
  have e35 : col 12 ≠ col 18 := hcol (12, 18) (by simp)
  have e36 : col 12 ≠ col 20 := hcol (12, 20) (by simp)
  have e37 : col 12 ≠ col 21 := hcol (12, 21) (by simp)
  have e38 : col 13 ≠ col 14 := hcol (13, 14) (by simp)
  have e39 : col 13 ≠ col 18 := hcol (13, 18) (by simp)
  have e40 : col 13 ≠ col 20 := hcol (13, 20) (by simp)
  have e41 : col 14 ≠ col 16 := hcol (14, 16) (by simp)
  have e42 : col 14 ≠ col 27 := hcol (14, 27) (by simp)
  have e43 : col 14 ≠ col 31 := hcol (14, 31) (by simp)
  have e44 : col 15 ≠ col 20 := hcol (15, 20) (by simp)
  have e45 : col 15 ≠ col 23 := hcol (15, 23) (by simp)
  have e46 : col 15 ≠ col 30 := hcol (15, 30) (by simp)
  have e47 : col 16 ≠ col 20 := hcol (16, 20) (by simp)
  have e48 : col 16 ≠ col 30 := hcol (16, 30) (by simp)
  have e49 : col 17 ≠ col 20 := hcol (17, 20) (by simp)
  have e50 : col 17 ≠ col 26 := hcol (17, 26) (by simp)
  have e51 : col 18 ≠ col 22 := hcol (18, 22) (by simp)
  have e52 : col 18 ≠ col 31 := hcol (18, 31) (by simp)
  have e53 : col 19 ≠ col 20 := hcol (19, 20) (by simp)
  have e54 : col 19 ≠ col 26 := hcol (19, 26) (by simp)
  have e55 : col 20 ≠ col 28 := hcol (20, 28) (by simp)
  have e56 : col 21 ≠ col 22 := hcol (21, 22) (by simp)
  have e57 : col 23 ≠ col 24 := hcol (23, 24) (by simp)
  have e58 : col 24 ≠ col 28 := hcol (24, 28) (by simp)
  have e59 : col 25 ≠ col 26 := hcol (25, 26) (by simp)
  have e60 : col 26 ≠ col 29 := hcol (26, 29) (by simp)
  have e61 : col 27 ≠ col 30 := hcol (27, 30) (by simp)
  have e62 : col 28 ≠ col 29 := hcol (28, 29) (by simp)
  clear hcol
  rcases key (col 0) with h0 | h0 | h0
  · rcases key (col 12) with h12 | h12 | h12
    · exact e36 (h12.trans h20.symm)
    · rcases key (col 21) with h21 | h21 | h21
      · exact e2 (h0.trans h21.symm)
      · exact e37 (h12.trans h21.symm)
      · rcases key (col 22) with h22 | h22 | h22
        · rcases key (col 18) with h18 | h18 | h18
          · exact e51 (h18.trans h22.symm)
          · exact e35 (h12.trans h18.symm)
          · rcases key (col 4) with h4 | h4 | h4
            · exact e14 (h4.trans h20.symm)
            · rcases key (col 25) with h25 | h25 | h25
              · exact e3 (h0.trans h25.symm)
              · exact e16 (h4.trans h25.symm)
              · rcases key (col 5) with h5 | h5 | h5
                · exact e17 (h5.trans h20.symm)
                · rcases key (col 13) with h13 | h13 | h13
                  · exact e40 (h13.trans h20.symm)
                  · rcases key (col 14) with h14 | h14 | h14
                    · rcases key (col 31) with h31 | h31 | h31
                      · exact e43 (h14.trans h31.symm)
                      · rcases key (col 10) with h10 | h10 | h10
                        · exact e29 (h10.trans h20.symm)
                        · exact e31 (h10.trans h31.symm)
                        · rcases key (col 27) with h27 | h27 | h27
                          · exact e42 (h14.trans h27.symm)
                          · rcases key (col 2) with h2 | h2 | h2
                            · exact e9 (h2.trans h20.symm)
                            · exact e10 (h2.trans h27.symm)
                            · rcases key (col 9) with h9 | h9 | h9
                              · exact e26 (h9.trans h20.symm)
                              · exact e28 (h9.trans h31.symm)
                              · rcases key (col 3) with h3 | h3 | h3
                                · rcases key (col 30) with h30 | h30 | h30
                                  · exact e13 (h3.trans h30.symm)
                                  · exact e61 (h27.trans h30.symm)
                                  · rcases key (col 15) with h15 | h15 | h15
                                    · exact e44 (h15.trans h20.symm)
                                    · rcases key (col 23) with h23 | h23 | h23
                                      · exact e12 (h3.trans h23.symm)
                                      · exact e45 (h15.trans h23.symm)
                                      · rcases key (col 6) with h6 | h6 | h6
                                        · exact e20 (h6.trans h20.symm)
                                        · rcases key (col 16) with h16 | h16 | h16
                                          · exact e41 (h14.trans h16.symm)
                                          · rcases key (col 1) with h1 | h1 | h1
                                            · rcases key (col 24) with h24 | h24 | h24
                                              · exact e6 (h1.trans h24.symm)
                                              · rcases key (col 28) with h28 | h28 | h28
                                                · exact e55 (h20.trans h28.symm)
                                                · exact e58 (h24.trans h28.symm)
                                                · rcases key (col 29) with h29 | h29 | h29
                                                  · exact e7 (h1.trans h29.symm)
                                                  · exact e19 (h5.trans h29.symm)
                                                  · exact e62 (h28.trans h29.symm)
                                              · exact e57 (h23.trans h24.symm)
                                            · exact e4 (h1.trans h6.symm)
                                            · rcases key (col 29) with h29 | h29 | h29
                                              · rcases key (col 26) with h26 | h26 | h26
                                                · exact e60 (h26.trans h29.symm)
                                                · rcases key (col 17) with h17 | h17 | h17
                                                  · exact e49 (h17.trans h20.symm)
                                                  · exact e50 (h17.trans h26.symm)
                                                  · exact e5 (h1.trans h17.symm)
                                                · exact e59 (h25.trans h26.symm)
                                              · exact e19 (h5.trans h29.symm)
                                              · exact e7 (h1.trans h29.symm)
                                          · exact e48 (h16.trans h30.symm)
                                        · exact e21 (h6.trans h23.symm)
                                    · exact e46 (h15.trans h30.symm)
                                · rcases key (col 8) with h8 | h8 | h8
                                  · exact e24 (h8.trans h20.symm)
                                  · exact e11 (h3.trans h8.symm)
                                  · rcases key (col 23) with h23 | h23 | h23
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e57 (h23.trans h24.symm)
                                      · rcases key (col 28) with h28 | h28 | h28
                                        · exact e55 (h20.trans h28.symm)
                                        · exact e58 (h24.trans h28.symm)
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · rcases key (col 1) with h1 | h1 | h1
                                            · exact e7 (h1.trans h29.symm)
                                            · exact e6 (h1.trans h24.symm)
                                            · rcases key (col 26) with h26 | h26 | h26
                                              · exact e60 (h26.trans h29.symm)
                                              · rcases key (col 17) with h17 | h17 | h17
                                                · exact e49 (h17.trans h20.symm)
                                                · exact e50 (h17.trans h26.symm)
                                                · exact e5 (h1.trans h17.symm)
                                              · exact e59 (h25.trans h26.symm)
                                          · exact e19 (h5.trans h29.symm)
                                          · exact e62 (h28.trans h29.symm)
                                      · exact e25 (h8.trans h24.symm)
                                    · exact e12 (h3.trans h23.symm)
                                    · rcases key (col 6) with h6 | h6 | h6
                                      · exact e20 (h6.trans h20.symm)
                                      · rcases key (col 15) with h15 | h15 | h15
                                        · exact e44 (h15.trans h20.symm)
                                        · rcases key (col 1) with h1 | h1 | h1
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · exact e7 (h1.trans h29.symm)
                                            · exact e19 (h5.trans h29.symm)
                                            · rcases key (col 28) with h28 | h28 | h28
                                              · exact e55 (h20.trans h28.symm)
                                              · rcases key (col 24) with h24 | h24 | h24
                                                · exact e6 (h1.trans h24.symm)
                                                · exact e58 (h24.trans h28.symm)
                                                · exact e25 (h8.trans h24.symm)
                                              · exact e62 (h28.trans h29.symm)
                                          · exact e4 (h1.trans h6.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · rcases key (col 26) with h26 | h26 | h26
                                              · exact e60 (h26.trans h29.symm)
                                              · rcases key (col 17) with h17 | h17 | h17
                                                · exact e49 (h17.trans h20.symm)
                                                · exact e50 (h17.trans h26.symm)
                                                · exact e5 (h1.trans h17.symm)
                                              · exact e59 (h25.trans h26.symm)
                                            · exact e19 (h5.trans h29.symm)
                                            · exact e7 (h1.trans h29.symm)
                                        · exact e45 (h15.trans h23.symm)
                                      · exact e21 (h6.trans h23.symm)
                                · exact e8 (h2.trans h3.symm)
                          · exact e30 (h10.trans h27.symm)
                      · exact e52 (h18.trans h31.symm)
                    · exact e38 (h13.trans h14.symm)
                    · rcases key (col 16) with h16 | h16 | h16
                      · exact e47 (h16.trans h20.symm)
                      · rcases key (col 26) with h26 | h26 | h26
                        · rcases key (col 29) with h29 | h29 | h29
                          · exact e60 (h26.trans h29.symm)
                          · exact e19 (h5.trans h29.symm)
                          · rcases key (col 28) with h28 | h28 | h28
                            · exact e55 (h20.trans h28.symm)
                            · rcases key (col 1) with h1 | h1 | h1
                              · rcases key (col 24) with h24 | h24 | h24
                                · exact e6 (h1.trans h24.symm)
                                · exact e58 (h24.trans h28.symm)
                                · rcases key (col 8) with h8 | h8 | h8
                                  · exact e24 (h8.trans h20.symm)
                                  · rcases key (col 3) with h3 | h3 | h3
                                    · rcases key (col 23) with h23 | h23 | h23
                                      · exact e12 (h3.trans h23.symm)
                                      · rcases key (col 30) with h30 | h30 | h30
                                        · exact e13 (h3.trans h30.symm)
                                        · exact e48 (h16.trans h30.symm)
                                        · rcases key (col 15) with h15 | h15 | h15
                                          · exact e44 (h15.trans h20.symm)
                                          · exact e45 (h15.trans h23.symm)
                                          · exact e46 (h15.trans h30.symm)
                                      · exact e57 (h23.trans h24.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases key (col 30) with h30 | h30 | h30
                                      · rcases key (col 27) with h27 | h27 | h27
                                        · exact e61 (h27.trans h30.symm)
                                        · rcases key (col 2) with h2 | h2 | h2
                                          · exact e9 (h2.trans h20.symm)
                                          · exact e10 (h2.trans h27.symm)
                                          · exact e8 (h2.trans h3.symm)
                                        · exact e42 (h14.trans h27.symm)
                                      · exact e48 (h16.trans h30.symm)
                                      · exact e13 (h3.trans h30.symm)
                                  · exact e25 (h8.trans h24.symm)
                              · rcases key (col 6) with h6 | h6 | h6
                                · exact e20 (h6.trans h20.symm)
                                · exact e4 (h1.trans h6.symm)
                                · rcases key (col 17) with h17 | h17 | h17
                                  · exact e49 (h17.trans h20.symm)
                                  · exact e5 (h1.trans h17.symm)
                                  · rcases key (col 23) with h23 | h23 | h23
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e57 (h23.trans h24.symm)
                                      · exact e6 (h1.trans h24.symm)
                                      · rcases key (col 8) with h8 | h8 | h8
                                        · exact e24 (h8.trans h20.symm)
                                        · rcases key (col 3) with h3 | h3 | h3
                                          · exact e12 (h3.trans h23.symm)
                                          · exact e11 (h3.trans h8.symm)
                                          · rcases key (col 30) with h30 | h30 | h30
                                            · rcases key (col 27) with h27 | h27 | h27
                                              · exact e61 (h27.trans h30.symm)
                                              · rcases key (col 2) with h2 | h2 | h2
                                                · exact e9 (h2.trans h20.symm)
                                                · exact e10 (h2.trans h27.symm)
                                                · exact e8 (h2.trans h3.symm)
                                              · exact e42 (h14.trans h27.symm)
                                            · exact e48 (h16.trans h30.symm)
                                            · exact e13 (h3.trans h30.symm)
                                        · exact e25 (h8.trans h24.symm)
                                    · rcases key (col 15) with h15 | h15 | h15
                                      · exact e44 (h15.trans h20.symm)
                                      · exact e45 (h15.trans h23.symm)
                                      · rcases key (col 30) with h30 | h30 | h30
                                        · rcases key (col 3) with h3 | h3 | h3
                                          · exact e13 (h3.trans h30.symm)
                                          · exact e12 (h3.trans h23.symm)
                                          · rcases key (col 27) with h27 | h27 | h27
                                            · exact e61 (h27.trans h30.symm)
                                            · rcases key (col 2) with h2 | h2 | h2
                                              · exact e9 (h2.trans h20.symm)
                                              · exact e10 (h2.trans h27.symm)
                                              · exact e8 (h2.trans h3.symm)
                                            · exact e42 (h14.trans h27.symm)
                                        · exact e48 (h16.trans h30.symm)
                                        · exact e46 (h15.trans h30.symm)
                                    · exact e21 (h6.trans h23.symm)
                              · exact e7 (h1.trans h29.symm)
                            · exact e62 (h28.trans h29.symm)
                        · rcases key (col 17) with h17 | h17 | h17
                          · exact e49 (h17.trans h20.symm)
                          · exact e50 (h17.trans h26.symm)
                          · rcases key (col 19) with h19 | h19 | h19
                            · exact e1 (h0.trans h19.symm)
                            · exact e54 (h19.trans h26.symm)
                            · rcases key (col 11) with h11 | h11 | h11
                              · rcases key (col 1) with h1 | h1 | h1
                                · rcases key (col 29) with h29 | h29 | h29
                                  · exact e7 (h1.trans h29.symm)
                                  · exact e19 (h5.trans h29.symm)
                                  · rcases key (col 28) with h28 | h28 | h28
                                    · exact e34 (h11.trans h28.symm)
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e6 (h1.trans h24.symm)
                                      · exact e58 (h24.trans h28.symm)
                                      · rcases key (col 8) with h8 | h8 | h8
                                        · exact e24 (h8.trans h20.symm)
                                        · rcases key (col 3) with h3 | h3 | h3
                                          · rcases key (col 23) with h23 | h23 | h23
                                            · exact e12 (h3.trans h23.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · exact e13 (h3.trans h30.symm)
                                              · exact e48 (h16.trans h30.symm)
                                              · rcases key (col 15) with h15 | h15 | h15
                                                · exact e44 (h15.trans h20.symm)
                                                · exact e45 (h15.trans h23.symm)
                                                · exact e46 (h15.trans h30.symm)
                                            · exact e57 (h23.trans h24.symm)
                                          · exact e11 (h3.trans h8.symm)
                                          · rcases key (col 30) with h30 | h30 | h30
                                            · rcases key (col 27) with h27 | h27 | h27
                                              · exact e61 (h27.trans h30.symm)
                                              · rcases key (col 2) with h2 | h2 | h2
                                                · exact e9 (h2.trans h20.symm)
                                                · exact e10 (h2.trans h27.symm)
                                                · exact e8 (h2.trans h3.symm)
                                              · exact e42 (h14.trans h27.symm)
                                            · exact e48 (h16.trans h30.symm)
                                            · exact e13 (h3.trans h30.symm)
                                        · exact e25 (h8.trans h24.symm)
                                    · exact e62 (h28.trans h29.symm)
                                · rcases key (col 6) with h6 | h6 | h6
                                  · exact e20 (h6.trans h20.symm)
                                  · exact e4 (h1.trans h6.symm)
                                  · rcases key (col 23) with h23 | h23 | h23
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e57 (h23.trans h24.symm)
                                      · exact e6 (h1.trans h24.symm)
                                      · rcases key (col 8) with h8 | h8 | h8
                                        · exact e24 (h8.trans h20.symm)
                                        · rcases key (col 3) with h3 | h3 | h3
                                          · exact e12 (h3.trans h23.symm)
                                          · exact e11 (h3.trans h8.symm)
                                          · rcases key (col 30) with h30 | h30 | h30
                                            · rcases key (col 27) with h27 | h27 | h27
                                              · exact e61 (h27.trans h30.symm)
                                              · rcases key (col 2) with h2 | h2 | h2
                                                · exact e9 (h2.trans h20.symm)
                                                · exact e10 (h2.trans h27.symm)
                                                · exact e8 (h2.trans h3.symm)
                                              · exact e42 (h14.trans h27.symm)
                                            · exact e48 (h16.trans h30.symm)
                                            · exact e13 (h3.trans h30.symm)
                                        · exact e25 (h8.trans h24.symm)
                                    · rcases key (col 15) with h15 | h15 | h15
                                      · exact e44 (h15.trans h20.symm)
                                      · exact e45 (h15.trans h23.symm)
                                      · rcases key (col 30) with h30 | h30 | h30
                                        · rcases key (col 3) with h3 | h3 | h3
                                          · exact e13 (h3.trans h30.symm)
                                          · exact e12 (h3.trans h23.symm)
                                          · rcases key (col 27) with h27 | h27 | h27
                                            · exact e61 (h27.trans h30.symm)
                                            · rcases key (col 2) with h2 | h2 | h2
                                              · exact e9 (h2.trans h20.symm)
                                              · exact e10 (h2.trans h27.symm)
                                              · exact e8 (h2.trans h3.symm)
                                            · exact e42 (h14.trans h27.symm)
                                        · exact e48 (h16.trans h30.symm)
                                        · exact e46 (h15.trans h30.symm)
                                    · exact e21 (h6.trans h23.symm)
                                · exact e5 (h1.trans h17.symm)
                              · exact e32 (h11.trans h12.symm)
                              · exact e33 (h11.trans h19.symm)
                        · exact e59 (h25.trans h26.symm)
                      · exact e41 (h14.trans h16.symm)
                  · exact e39 (h13.trans h18.symm)
                · exact e18 (h5.trans h25.symm)
            · exact e15 (h4.trans h21.symm)
        · exact e23 (h7.trans h22.symm)
        · exact e56 (h21.trans h22.symm)
    · rcases key (col 21) with h21 | h21 | h21
      · exact e2 (h0.trans h21.symm)
      · rcases key (col 4) with h4 | h4 | h4
        · exact e14 (h4.trans h20.symm)
        · exact e15 (h4.trans h21.symm)
        · rcases key (col 25) with h25 | h25 | h25
          · exact e3 (h0.trans h25.symm)
          · rcases key (col 5) with h5 | h5 | h5
            · exact e17 (h5.trans h20.symm)
            · exact e18 (h5.trans h25.symm)
            · rcases key (col 18) with h18 | h18 | h18
              · rcases key (col 22) with h22 | h22 | h22
                · exact e51 (h18.trans h22.symm)
                · exact e23 (h7.trans h22.symm)
                · rcases key (col 9) with h9 | h9 | h9
                  · exact e26 (h9.trans h20.symm)
                  · rcases key (col 31) with h31 | h31 | h31
                    · exact e52 (h18.trans h31.symm)
                    · exact e28 (h9.trans h31.symm)
                    · rcases key (col 10) with h10 | h10 | h10
                      · exact e29 (h10.trans h20.symm)
                      · rcases key (col 14) with h14 | h14 | h14
                        · rcases key (col 27) with h27 | h27 | h27
                          · exact e42 (h14.trans h27.symm)
                          · exact e30 (h10.trans h27.symm)
                          · rcases key (col 2) with h2 | h2 | h2
                            · exact e9 (h2.trans h20.symm)
                            · rcases key (col 3) with h3 | h3 | h3
                              · rcases key (col 30) with h30 | h30 | h30
                                · exact e13 (h3.trans h30.symm)
                                · rcases key (col 15) with h15 | h15 | h15
                                  · exact e44 (h15.trans h20.symm)
                                  · exact e46 (h15.trans h30.symm)
                                  · rcases key (col 23) with h23 | h23 | h23
                                    · exact e12 (h3.trans h23.symm)
                                    · rcases key (col 6) with h6 | h6 | h6
                                      · exact e20 (h6.trans h20.symm)
                                      · exact e21 (h6.trans h23.symm)
                                      · rcases key (col 16) with h16 | h16 | h16
                                        · exact e41 (h14.trans h16.symm)
                                        · exact e48 (h16.trans h30.symm)
                                        · rcases key (col 1) with h1 | h1 | h1
                                          · rcases key (col 24) with h24 | h24 | h24
                                            · exact e6 (h1.trans h24.symm)
                                            · exact e57 (h23.trans h24.symm)
                                            · rcases key (col 28) with h28 | h28 | h28
                                              · exact e55 (h20.trans h28.symm)
                                              · rcases key (col 29) with h29 | h29 | h29
                                                · exact e7 (h1.trans h29.symm)
                                                · exact e62 (h28.trans h29.symm)
                                                · exact e19 (h5.trans h29.symm)
                                              · exact e58 (h24.trans h28.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · rcases key (col 26) with h26 | h26 | h26
                                              · exact e60 (h26.trans h29.symm)
                                              · exact e59 (h25.trans h26.symm)
                                              · rcases key (col 17) with h17 | h17 | h17
                                                · exact e49 (h17.trans h20.symm)
                                                · exact e5 (h1.trans h17.symm)
                                                · exact e50 (h17.trans h26.symm)
                                            · exact e7 (h1.trans h29.symm)
                                            · exact e19 (h5.trans h29.symm)
                                          · exact e4 (h1.trans h6.symm)
                                    · exact e45 (h15.trans h23.symm)
                                · exact e61 (h27.trans h30.symm)
                              · exact e8 (h2.trans h3.symm)
                              · rcases key (col 8) with h8 | h8 | h8
                                · exact e24 (h8.trans h20.symm)
                                · rcases key (col 23) with h23 | h23 | h23
                                  · rcases key (col 24) with h24 | h24 | h24
                                    · exact e57 (h23.trans h24.symm)
                                    · exact e25 (h8.trans h24.symm)
                                    · rcases key (col 28) with h28 | h28 | h28
                                      · exact e55 (h20.trans h28.symm)
                                      · rcases key (col 29) with h29 | h29 | h29
                                        · rcases key (col 1) with h1 | h1 | h1
                                          · exact e7 (h1.trans h29.symm)
                                          · rcases key (col 26) with h26 | h26 | h26
                                            · exact e60 (h26.trans h29.symm)
                                            · exact e59 (h25.trans h26.symm)
                                            · rcases key (col 17) with h17 | h17 | h17
                                              · exact e49 (h17.trans h20.symm)
                                              · exact e5 (h1.trans h17.symm)
                                              · exact e50 (h17.trans h26.symm)
                                          · exact e6 (h1.trans h24.symm)
                                        · exact e62 (h28.trans h29.symm)
                                        · exact e19 (h5.trans h29.symm)
                                      · exact e58 (h24.trans h28.symm)
                                  · rcases key (col 6) with h6 | h6 | h6
                                    · exact e20 (h6.trans h20.symm)
                                    · exact e21 (h6.trans h23.symm)
                                    · rcases key (col 15) with h15 | h15 | h15
                                      · exact e44 (h15.trans h20.symm)
                                      · exact e45 (h15.trans h23.symm)
                                      · rcases key (col 1) with h1 | h1 | h1
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · exact e7 (h1.trans h29.symm)
                                          · rcases key (col 28) with h28 | h28 | h28
                                            · exact e55 (h20.trans h28.symm)
                                            · exact e62 (h28.trans h29.symm)
                                            · rcases key (col 24) with h24 | h24 | h24
                                              · exact e6 (h1.trans h24.symm)
                                              · exact e25 (h8.trans h24.symm)
                                              · exact e58 (h24.trans h28.symm)
                                          · exact e19 (h5.trans h29.symm)
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · rcases key (col 26) with h26 | h26 | h26
                                            · exact e60 (h26.trans h29.symm)
                                            · exact e59 (h25.trans h26.symm)
                                            · rcases key (col 17) with h17 | h17 | h17
                                              · exact e49 (h17.trans h20.symm)
                                              · exact e5 (h1.trans h17.symm)
                                              · exact e50 (h17.trans h26.symm)
                                          · exact e7 (h1.trans h29.symm)
                                          · exact e19 (h5.trans h29.symm)
                                        · exact e4 (h1.trans h6.symm)
                                  · exact e12 (h3.trans h23.symm)
                                · exact e11 (h3.trans h8.symm)
                            · exact e10 (h2.trans h27.symm)
                        · rcases key (col 16) with h16 | h16 | h16
                          · exact e47 (h16.trans h20.symm)
                          · exact e41 (h14.trans h16.symm)
                          · rcases key (col 13) with h13 | h13 | h13
                            · exact e39 (h13.trans h18.symm)
                            · exact e38 (h13.trans h14.symm)
                            · rcases key (col 26) with h26 | h26 | h26
                              · rcases key (col 29) with h29 | h29 | h29
                                · exact e60 (h26.trans h29.symm)
                                · rcases key (col 28) with h28 | h28 | h28
                                  · exact e55 (h20.trans h28.symm)
                                  · exact e62 (h28.trans h29.symm)
                                  · rcases key (col 1) with h1 | h1 | h1
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e6 (h1.trans h24.symm)
                                      · rcases key (col 8) with h8 | h8 | h8
                                        · exact e24 (h8.trans h20.symm)
                                        · exact e25 (h8.trans h24.symm)
                                        · rcases key (col 3) with h3 | h3 | h3
                                          · rcases key (col 23) with h23 | h23 | h23
                                            · exact e12 (h3.trans h23.symm)
                                            · exact e57 (h23.trans h24.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · exact e13 (h3.trans h30.symm)
                                              · rcases key (col 15) with h15 | h15 | h15
                                                · exact e44 (h15.trans h20.symm)
                                                · exact e46 (h15.trans h30.symm)
                                                · exact e45 (h15.trans h23.symm)
                                              · exact e48 (h16.trans h30.symm)
                                          · rcases key (col 30) with h30 | h30 | h30
                                            · rcases key (col 2) with h2 | h2 | h2
                                              · exact e9 (h2.trans h20.symm)
                                              · exact e8 (h2.trans h3.symm)
                                              · rcases key (col 27) with h27 | h27 | h27
                                                · exact e61 (h27.trans h30.symm)
                                                · exact e30 (h10.trans h27.symm)
                                                · exact e10 (h2.trans h27.symm)
                                            · exact e13 (h3.trans h30.symm)
                                            · exact e48 (h16.trans h30.symm)
                                          · exact e11 (h3.trans h8.symm)
                                      · exact e58 (h24.trans h28.symm)
                                    · exact e7 (h1.trans h29.symm)
                                    · rcases key (col 6) with h6 | h6 | h6
                                      · exact e20 (h6.trans h20.symm)
                                      · rcases key (col 17) with h17 | h17 | h17
                                        · exact e49 (h17.trans h20.symm)
                                        · rcases key (col 23) with h23 | h23 | h23
                                          · rcases key (col 24) with h24 | h24 | h24
                                            · exact e57 (h23.trans h24.symm)
                                            · rcases key (col 8) with h8 | h8 | h8
                                              · exact e24 (h8.trans h20.symm)
                                              · exact e25 (h8.trans h24.symm)
                                              · rcases key (col 3) with h3 | h3 | h3
                                                · exact e12 (h3.trans h23.symm)
                                                · rcases key (col 30) with h30 | h30 | h30
                                                  · rcases key (col 2) with h2 | h2 | h2
                                                    · exact e9 (h2.trans h20.symm)
                                                    · exact e8 (h2.trans h3.symm)
                                                    · rcases key (col 27) with h27 | h27 | h27
                                                      · exact e61 (h27.trans h30.symm)
                                                      · exact e30 (h10.trans h27.symm)
                                                      · exact e10 (h2.trans h27.symm)
                                                  · exact e13 (h3.trans h30.symm)
                                                  · exact e48 (h16.trans h30.symm)
                                                · exact e11 (h3.trans h8.symm)
                                            · exact e6 (h1.trans h24.symm)
                                          · exact e21 (h6.trans h23.symm)
                                          · rcases key (col 15) with h15 | h15 | h15
                                            · exact e44 (h15.trans h20.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · rcases key (col 3) with h3 | h3 | h3
                                                · exact e13 (h3.trans h30.symm)
                                                · rcases key (col 2) with h2 | h2 | h2
                                                  · exact e9 (h2.trans h20.symm)
                                                  · exact e8 (h2.trans h3.symm)
                                                  · rcases key (col 27) with h27 | h27 | h27
                                                    · exact e61 (h27.trans h30.symm)
                                                    · exact e30 (h10.trans h27.symm)
                                                    · exact e10 (h2.trans h27.symm)
                                                · exact e12 (h3.trans h23.symm)
                                              · exact e46 (h15.trans h30.symm)
                                              · exact e48 (h16.trans h30.symm)
                                            · exact e45 (h15.trans h23.symm)
                                        · exact e5 (h1.trans h17.symm)
                                      · exact e4 (h1.trans h6.symm)
                                · exact e19 (h5.trans h29.symm)
                              · exact e59 (h25.trans h26.symm)
                              · rcases key (col 17) with h17 | h17 | h17
                                · exact e49 (h17.trans h20.symm)
                                · rcases key (col 19) with h19 | h19 | h19
                                  · exact e1 (h0.trans h19.symm)
                                  · rcases key (col 11) with h11 | h11 | h11
                                    · rcases key (col 1) with h1 | h1 | h1
                                      · rcases key (col 29) with h29 | h29 | h29
                                        · exact e7 (h1.trans h29.symm)
                                        · rcases key (col 28) with h28 | h28 | h28
                                          · exact e34 (h11.trans h28.symm)
                                          · exact e62 (h28.trans h29.symm)
                                          · rcases key (col 24) with h24 | h24 | h24
                                            · exact e6 (h1.trans h24.symm)
                                            · rcases key (col 8) with h8 | h8 | h8
                                              · exact e24 (h8.trans h20.symm)
                                              · exact e25 (h8.trans h24.symm)
                                              · rcases key (col 3) with h3 | h3 | h3
                                                · rcases key (col 23) with h23 | h23 | h23
                                                  · exact e12 (h3.trans h23.symm)
                                                  · exact e57 (h23.trans h24.symm)
                                                  · rcases key (col 30) with h30 | h30 | h30
                                                    · exact e13 (h3.trans h30.symm)
                                                    · rcases key (col 15) with h15 | h15 | h15
                                                      · exact e44 (h15.trans h20.symm)
                                                      · exact e46 (h15.trans h30.symm)
                                                      · exact e45 (h15.trans h23.symm)
                                                    · exact e48 (h16.trans h30.symm)
                                                · rcases key (col 30) with h30 | h30 | h30
                                                  · rcases key (col 2) with h2 | h2 | h2
                                                    · exact e9 (h2.trans h20.symm)
                                                    · exact e8 (h2.trans h3.symm)
                                                    · rcases key (col 27) with h27 | h27 | h27
                                                      · exact e61 (h27.trans h30.symm)
                                                      · exact e30 (h10.trans h27.symm)
                                                      · exact e10 (h2.trans h27.symm)
                                                  · exact e13 (h3.trans h30.symm)
                                                  · exact e48 (h16.trans h30.symm)
                                                · exact e11 (h3.trans h8.symm)
                                            · exact e58 (h24.trans h28.symm)
                                        · exact e19 (h5.trans h29.symm)
                                      · exact e5 (h1.trans h17.symm)
                                      · rcases key (col 6) with h6 | h6 | h6
                                        · exact e20 (h6.trans h20.symm)
                                        · rcases key (col 23) with h23 | h23 | h23
                                          · rcases key (col 24) with h24 | h24 | h24
                                            · exact e57 (h23.trans h24.symm)
                                            · rcases key (col 8) with h8 | h8 | h8
                                              · exact e24 (h8.trans h20.symm)
                                              · exact e25 (h8.trans h24.symm)
                                              · rcases key (col 3) with h3 | h3 | h3
                                                · exact e12 (h3.trans h23.symm)
                                                · rcases key (col 30) with h30 | h30 | h30
                                                  · rcases key (col 2) with h2 | h2 | h2
                                                    · exact e9 (h2.trans h20.symm)
                                                    · exact e8 (h2.trans h3.symm)
                                                    · rcases key (col 27) with h27 | h27 | h27
                                                      · exact e61 (h27.trans h30.symm)
                                                      · exact e30 (h10.trans h27.symm)
                                                      · exact e10 (h2.trans h27.symm)
                                                  · exact e13 (h3.trans h30.symm)
                                                  · exact e48 (h16.trans h30.symm)
                                                · exact e11 (h3.trans h8.symm)
                                            · exact e6 (h1.trans h24.symm)
                                          · exact e21 (h6.trans h23.symm)
                                          · rcases key (col 15) with h15 | h15 | h15
                                            · exact e44 (h15.trans h20.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · rcases key (col 3) with h3 | h3 | h3
                                                · exact e13 (h3.trans h30.symm)
                                                · rcases key (col 2) with h2 | h2 | h2
                                                  · exact e9 (h2.trans h20.symm)
                                                  · exact e8 (h2.trans h3.symm)
                                                  · rcases key (col 27) with h27 | h27 | h27
                                                    · exact e61 (h27.trans h30.symm)
                                                    · exact e30 (h10.trans h27.symm)
                                                    · exact e10 (h2.trans h27.symm)
                                                · exact e12 (h3.trans h23.symm)
                                              · exact e46 (h15.trans h30.symm)
                                              · exact e48 (h16.trans h30.symm)
                                            · exact e45 (h15.trans h23.symm)
                                        · exact e4 (h1.trans h6.symm)
                                    · exact e33 (h11.trans h19.symm)
                                    · exact e32 (h11.trans h12.symm)
                                  · exact e54 (h19.trans h26.symm)
                                · exact e50 (h17.trans h26.symm)
                        · exact e43 (h14.trans h31.symm)
                      · exact e31 (h10.trans h31.symm)
                  · exact e27 (h9.trans h22.symm)
              · rcases key (col 13) with h13 | h13 | h13
                · exact e40 (h13.trans h20.symm)
                · exact e39 (h13.trans h18.symm)
                · rcases key (col 14) with h14 | h14 | h14
                  · rcases key (col 31) with h31 | h31 | h31
                    · exact e43 (h14.trans h31.symm)
                    · exact e52 (h18.trans h31.symm)
                    · rcases key (col 9) with h9 | h9 | h9
                      · exact e26 (h9.trans h20.symm)
                      · rcases key (col 10) with h10 | h10 | h10
                        · exact e29 (h10.trans h20.symm)
                        · rcases key (col 27) with h27 | h27 | h27
                          · exact e42 (h14.trans h27.symm)
                          · exact e30 (h10.trans h27.symm)
                          · rcases key (col 2) with h2 | h2 | h2
                            · exact e9 (h2.trans h20.symm)
                            · rcases key (col 3) with h3 | h3 | h3
                              · rcases key (col 30) with h30 | h30 | h30
                                · exact e13 (h3.trans h30.symm)
                                · rcases key (col 15) with h15 | h15 | h15
                                  · exact e44 (h15.trans h20.symm)
                                  · exact e46 (h15.trans h30.symm)
                                  · rcases key (col 23) with h23 | h23 | h23
                                    · exact e12 (h3.trans h23.symm)
                                    · rcases key (col 6) with h6 | h6 | h6
                                      · exact e20 (h6.trans h20.symm)
                                      · exact e21 (h6.trans h23.symm)
                                      · rcases key (col 16) with h16 | h16 | h16
                                        · exact e41 (h14.trans h16.symm)
                                        · exact e48 (h16.trans h30.symm)
                                        · rcases key (col 1) with h1 | h1 | h1
                                          · rcases key (col 24) with h24 | h24 | h24
                                            · exact e6 (h1.trans h24.symm)
                                            · exact e57 (h23.trans h24.symm)
                                            · rcases key (col 28) with h28 | h28 | h28
                                              · exact e55 (h20.trans h28.symm)
                                              · rcases key (col 29) with h29 | h29 | h29
                                                · exact e7 (h1.trans h29.symm)
                                                · exact e62 (h28.trans h29.symm)
                                                · exact e19 (h5.trans h29.symm)
                                              · exact e58 (h24.trans h28.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · rcases key (col 26) with h26 | h26 | h26
                                              · exact e60 (h26.trans h29.symm)
                                              · exact e59 (h25.trans h26.symm)
                                              · rcases key (col 17) with h17 | h17 | h17
                                                · exact e49 (h17.trans h20.symm)
                                                · exact e5 (h1.trans h17.symm)
                                                · exact e50 (h17.trans h26.symm)
                                            · exact e7 (h1.trans h29.symm)
                                            · exact e19 (h5.trans h29.symm)
                                          · exact e4 (h1.trans h6.symm)
                                    · exact e45 (h15.trans h23.symm)
                                · exact e61 (h27.trans h30.symm)
                              · exact e8 (h2.trans h3.symm)
                              · rcases key (col 8) with h8 | h8 | h8
                                · exact e24 (h8.trans h20.symm)
                                · rcases key (col 23) with h23 | h23 | h23
                                  · rcases key (col 24) with h24 | h24 | h24
                                    · exact e57 (h23.trans h24.symm)
                                    · exact e25 (h8.trans h24.symm)
                                    · rcases key (col 28) with h28 | h28 | h28
                                      · exact e55 (h20.trans h28.symm)
                                      · rcases key (col 29) with h29 | h29 | h29
                                        · rcases key (col 1) with h1 | h1 | h1
                                          · exact e7 (h1.trans h29.symm)
                                          · rcases key (col 26) with h26 | h26 | h26
                                            · exact e60 (h26.trans h29.symm)
                                            · exact e59 (h25.trans h26.symm)
                                            · rcases key (col 17) with h17 | h17 | h17
                                              · exact e49 (h17.trans h20.symm)
                                              · exact e5 (h1.trans h17.symm)
                                              · exact e50 (h17.trans h26.symm)
                                          · exact e6 (h1.trans h24.symm)
                                        · exact e62 (h28.trans h29.symm)
                                        · exact e19 (h5.trans h29.symm)
                                      · exact e58 (h24.trans h28.symm)
                                  · rcases key (col 6) with h6 | h6 | h6
                                    · exact e20 (h6.trans h20.symm)
                                    · exact e21 (h6.trans h23.symm)
                                    · rcases key (col 15) with h15 | h15 | h15
                                      · exact e44 (h15.trans h20.symm)
                                      · exact e45 (h15.trans h23.symm)
                                      · rcases key (col 1) with h1 | h1 | h1
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · exact e7 (h1.trans h29.symm)
                                          · rcases key (col 28) with h28 | h28 | h28
                                            · exact e55 (h20.trans h28.symm)
                                            · exact e62 (h28.trans h29.symm)
                                            · rcases key (col 24) with h24 | h24 | h24
                                              · exact e6 (h1.trans h24.symm)
                                              · exact e25 (h8.trans h24.symm)
                                              · exact e58 (h24.trans h28.symm)
                                          · exact e19 (h5.trans h29.symm)
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · rcases key (col 26) with h26 | h26 | h26
                                            · exact e60 (h26.trans h29.symm)
                                            · exact e59 (h25.trans h26.symm)
                                            · rcases key (col 17) with h17 | h17 | h17
                                              · exact e49 (h17.trans h20.symm)
                                              · exact e5 (h1.trans h17.symm)
                                              · exact e50 (h17.trans h26.symm)
                                          · exact e7 (h1.trans h29.symm)
                                          · exact e19 (h5.trans h29.symm)
                                        · exact e4 (h1.trans h6.symm)
                                  · exact e12 (h3.trans h23.symm)
                                · exact e11 (h3.trans h8.symm)
                            · exact e10 (h2.trans h27.symm)
                        · exact e31 (h10.trans h31.symm)
                      · exact e28 (h9.trans h31.symm)
                  · rcases key (col 16) with h16 | h16 | h16
                    · exact e47 (h16.trans h20.symm)
                    · exact e41 (h14.trans h16.symm)
                    · rcases key (col 26) with h26 | h26 | h26
                      · rcases key (col 29) with h29 | h29 | h29
                        · exact e60 (h26.trans h29.symm)
                        · rcases key (col 28) with h28 | h28 | h28
                          · exact e55 (h20.trans h28.symm)
                          · exact e62 (h28.trans h29.symm)
                          · rcases key (col 1) with h1 | h1 | h1
                            · rcases key (col 24) with h24 | h24 | h24
                              · exact e6 (h1.trans h24.symm)
                              · rcases key (col 8) with h8 | h8 | h8
                                · exact e24 (h8.trans h20.symm)
                                · exact e25 (h8.trans h24.symm)
                                · rcases key (col 3) with h3 | h3 | h3
                                  · rcases key (col 23) with h23 | h23 | h23
                                    · exact e12 (h3.trans h23.symm)
                                    · exact e57 (h23.trans h24.symm)
                                    · rcases key (col 30) with h30 | h30 | h30
                                      · exact e13 (h3.trans h30.symm)
                                      · rcases key (col 15) with h15 | h15 | h15
                                        · exact e44 (h15.trans h20.symm)
                                        · exact e46 (h15.trans h30.symm)
                                        · exact e45 (h15.trans h23.symm)
                                      · exact e48 (h16.trans h30.symm)
                                  · rcases key (col 30) with h30 | h30 | h30
                                    · rcases key (col 27) with h27 | h27 | h27
                                      · exact e61 (h27.trans h30.symm)
                                      · exact e42 (h14.trans h27.symm)
                                      · rcases key (col 2) with h2 | h2 | h2
                                        · exact e9 (h2.trans h20.symm)
                                        · exact e8 (h2.trans h3.symm)
                                        · exact e10 (h2.trans h27.symm)
                                    · exact e13 (h3.trans h30.symm)
                                    · exact e48 (h16.trans h30.symm)
                                  · exact e11 (h3.trans h8.symm)
                              · exact e58 (h24.trans h28.symm)
                            · exact e7 (h1.trans h29.symm)
                            · rcases key (col 6) with h6 | h6 | h6
                              · exact e20 (h6.trans h20.symm)
                              · rcases key (col 17) with h17 | h17 | h17
                                · exact e49 (h17.trans h20.symm)
                                · rcases key (col 23) with h23 | h23 | h23
                                  · rcases key (col 24) with h24 | h24 | h24
                                    · exact e57 (h23.trans h24.symm)
                                    · rcases key (col 8) with h8 | h8 | h8
                                      · exact e24 (h8.trans h20.symm)
                                      · exact e25 (h8.trans h24.symm)
                                      · rcases key (col 3) with h3 | h3 | h3
                                        · exact e12 (h3.trans h23.symm)
                                        · rcases key (col 30) with h30 | h30 | h30
                                          · rcases key (col 27) with h27 | h27 | h27
                                            · exact e61 (h27.trans h30.symm)
                                            · exact e42 (h14.trans h27.symm)
                                            · rcases key (col 2) with h2 | h2 | h2
                                              · exact e9 (h2.trans h20.symm)
                                              · exact e8 (h2.trans h3.symm)
                                              · exact e10 (h2.trans h27.symm)
                                          · exact e13 (h3.trans h30.symm)
                                          · exact e48 (h16.trans h30.symm)
                                        · exact e11 (h3.trans h8.symm)
                                    · exact e6 (h1.trans h24.symm)
                                  · exact e21 (h6.trans h23.symm)
                                  · rcases key (col 15) with h15 | h15 | h15
                                    · exact e44 (h15.trans h20.symm)
                                    · rcases key (col 30) with h30 | h30 | h30
                                      · rcases key (col 3) with h3 | h3 | h3
                                        · exact e13 (h3.trans h30.symm)
                                        · rcases key (col 27) with h27 | h27 | h27
                                          · exact e61 (h27.trans h30.symm)
                                          · exact e42 (h14.trans h27.symm)
                                          · rcases key (col 2) with h2 | h2 | h2
                                            · exact e9 (h2.trans h20.symm)
                                            · exact e8 (h2.trans h3.symm)
                                            · exact e10 (h2.trans h27.symm)
                                        · exact e12 (h3.trans h23.symm)
                                      · exact e46 (h15.trans h30.symm)
                                      · exact e48 (h16.trans h30.symm)
                                    · exact e45 (h15.trans h23.symm)
                                · exact e5 (h1.trans h17.symm)
                              · exact e4 (h1.trans h6.symm)
                        · exact e19 (h5.trans h29.symm)
                      · exact e59 (h25.trans h26.symm)
                      · rcases key (col 17) with h17 | h17 | h17
                        · exact e49 (h17.trans h20.symm)
                        · rcases key (col 19) with h19 | h19 | h19
                          · exact e1 (h0.trans h19.symm)
                          · rcases key (col 11) with h11 | h11 | h11
                            · rcases key (col 1) with h1 | h1 | h1
                              · rcases key (col 29) with h29 | h29 | h29
                                · exact e7 (h1.trans h29.symm)
                                · rcases key (col 28) with h28 | h28 | h28
                                  · exact e34 (h11.trans h28.symm)
                                  · exact e62 (h28.trans h29.symm)
                                  · rcases key (col 24) with h24 | h24 | h24
                                    · exact e6 (h1.trans h24.symm)
                                    · rcases key (col 8) with h8 | h8 | h8
                                      · exact e24 (h8.trans h20.symm)
                                      · exact e25 (h8.trans h24.symm)
                                      · rcases key (col 3) with h3 | h3 | h3
                                        · rcases key (col 23) with h23 | h23 | h23
                                          · exact e12 (h3.trans h23.symm)
                                          · exact e57 (h23.trans h24.symm)
                                          · rcases key (col 30) with h30 | h30 | h30
                                            · exact e13 (h3.trans h30.symm)
                                            · rcases key (col 15) with h15 | h15 | h15
                                              · exact e44 (h15.trans h20.symm)
                                              · exact e46 (h15.trans h30.symm)
                                              · exact e45 (h15.trans h23.symm)
                                            · exact e48 (h16.trans h30.symm)
                                        · rcases key (col 30) with h30 | h30 | h30
                                          · rcases key (col 27) with h27 | h27 | h27
                                            · exact e61 (h27.trans h30.symm)
                                            · exact e42 (h14.trans h27.symm)
                                            · rcases key (col 2) with h2 | h2 | h2
                                              · exact e9 (h2.trans h20.symm)
                                              · exact e8 (h2.trans h3.symm)
                                              · exact e10 (h2.trans h27.symm)
                                          · exact e13 (h3.trans h30.symm)
                                          · exact e48 (h16.trans h30.symm)
                                        · exact e11 (h3.trans h8.symm)
                                    · exact e58 (h24.trans h28.symm)
                                · exact e19 (h5.trans h29.symm)
                              · exact e5 (h1.trans h17.symm)
                              · rcases key (col 6) with h6 | h6 | h6
                                · exact e20 (h6.trans h20.symm)
                                · rcases key (col 23) with h23 | h23 | h23
                                  · rcases key (col 24) with h24 | h24 | h24
                                    · exact e57 (h23.trans h24.symm)
                                    · rcases key (col 8) with h8 | h8 | h8
                                      · exact e24 (h8.trans h20.symm)
                                      · exact e25 (h8.trans h24.symm)
                                      · rcases key (col 3) with h3 | h3 | h3
                                        · exact e12 (h3.trans h23.symm)
                                        · rcases key (col 30) with h30 | h30 | h30
                                          · rcases key (col 27) with h27 | h27 | h27
                                            · exact e61 (h27.trans h30.symm)
                                            · exact e42 (h14.trans h27.symm)
                                            · rcases key (col 2) with h2 | h2 | h2
                                              · exact e9 (h2.trans h20.symm)
                                              · exact e8 (h2.trans h3.symm)
                                              · exact e10 (h2.trans h27.symm)
                                          · exact e13 (h3.trans h30.symm)
                                          · exact e48 (h16.trans h30.symm)
                                        · exact e11 (h3.trans h8.symm)
                                    · exact e6 (h1.trans h24.symm)
                                  · exact e21 (h6.trans h23.symm)
                                  · rcases key (col 15) with h15 | h15 | h15
                                    · exact e44 (h15.trans h20.symm)
                                    · rcases key (col 30) with h30 | h30 | h30
                                      · rcases key (col 3) with h3 | h3 | h3
                                        · exact e13 (h3.trans h30.symm)
                                        · rcases key (col 27) with h27 | h27 | h27
                                          · exact e61 (h27.trans h30.symm)
                                          · exact e42 (h14.trans h27.symm)
                                          · rcases key (col 2) with h2 | h2 | h2
                                            · exact e9 (h2.trans h20.symm)
                                            · exact e8 (h2.trans h3.symm)
                                            · exact e10 (h2.trans h27.symm)
                                        · exact e12 (h3.trans h23.symm)
                                      · exact e46 (h15.trans h30.symm)
                                      · exact e48 (h16.trans h30.symm)
                                    · exact e45 (h15.trans h23.symm)
                                · exact e4 (h1.trans h6.symm)
                            · exact e33 (h11.trans h19.symm)
                            · exact e32 (h11.trans h12.symm)
                          · exact e54 (h19.trans h26.symm)
                        · exact e50 (h17.trans h26.symm)
                  · exact e38 (h13.trans h14.symm)
              · exact e35 (h12.trans h18.symm)
          · exact e16 (h4.trans h25.symm)
      · exact e37 (h12.trans h21.symm)
  · exact e0 (h0.trans h7.symm)
  · rcases key (col 19) with h19 | h19 | h19
    · exact e53 (h19.trans h20.symm)
    · rcases key (col 12) with h12 | h12 | h12
      · exact e36 (h12.trans h20.symm)
      · rcases key (col 21) with h21 | h21 | h21
        · rcases key (col 22) with h22 | h22 | h22
          · exact e56 (h21.trans h22.symm)
          · exact e23 (h7.trans h22.symm)
          · rcases key (col 18) with h18 | h18 | h18
            · rcases key (col 9) with h9 | h9 | h9
              · exact e26 (h9.trans h20.symm)
              · rcases key (col 31) with h31 | h31 | h31
                · exact e52 (h18.trans h31.symm)
                · exact e28 (h9.trans h31.symm)
                · rcases key (col 10) with h10 | h10 | h10
                  · exact e29 (h10.trans h20.symm)
                  · rcases key (col 14) with h14 | h14 | h14
                    · rcases key (col 27) with h27 | h27 | h27
                      · exact e42 (h14.trans h27.symm)
                      · exact e30 (h10.trans h27.symm)
                      · rcases key (col 2) with h2 | h2 | h2
                        · exact e9 (h2.trans h20.symm)
                        · rcases key (col 3) with h3 | h3 | h3
                          · rcases key (col 30) with h30 | h30 | h30
                            · exact e13 (h3.trans h30.symm)
                            · rcases key (col 15) with h15 | h15 | h15
                              · exact e44 (h15.trans h20.symm)
                              · exact e46 (h15.trans h30.symm)
                              · rcases key (col 23) with h23 | h23 | h23
                                · exact e12 (h3.trans h23.symm)
                                · rcases key (col 6) with h6 | h6 | h6
                                  · exact e20 (h6.trans h20.symm)
                                  · exact e21 (h6.trans h23.symm)
                                  · rcases key (col 16) with h16 | h16 | h16
                                    · exact e41 (h14.trans h16.symm)
                                    · exact e48 (h16.trans h30.symm)
                                    · rcases key (col 1) with h1 | h1 | h1
                                      · rcases key (col 24) with h24 | h24 | h24
                                        · exact e6 (h1.trans h24.symm)
                                        · exact e57 (h23.trans h24.symm)
                                        · rcases key (col 28) with h28 | h28 | h28
                                          · exact e55 (h20.trans h28.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · exact e7 (h1.trans h29.symm)
                                            · exact e62 (h28.trans h29.symm)
                                            · rcases key (col 26) with h26 | h26 | h26
                                              · rcases key (col 25) with h25 | h25 | h25
                                                · exact e59 (h25.trans h26.symm)
                                                · rcases key (col 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h20.symm)
                                                  · exact e18 (h5.trans h25.symm)
                                                  · exact e19 (h5.trans h29.symm)
                                                · exact e3 (h0.trans h25.symm)
                                              · exact e54 (h19.trans h26.symm)
                                              · exact e60 (h26.trans h29.symm)
                                          · exact e58 (h24.trans h28.symm)
                                      · rcases key (col 17) with h17 | h17 | h17
                                        · exact e49 (h17.trans h20.symm)
                                        · exact e5 (h1.trans h17.symm)
                                        · rcases key (col 26) with h26 | h26 | h26
                                          · rcases key (col 25) with h25 | h25 | h25
                                            · exact e59 (h25.trans h26.symm)
                                            · rcases key (col 29) with h29 | h29 | h29
                                              · exact e60 (h26.trans h29.symm)
                                              · exact e7 (h1.trans h29.symm)
                                              · rcases key (col 5) with h5 | h5 | h5
                                                · exact e17 (h5.trans h20.symm)
                                                · exact e18 (h5.trans h25.symm)
                                                · exact e19 (h5.trans h29.symm)
                                            · exact e3 (h0.trans h25.symm)
                                          · exact e54 (h19.trans h26.symm)
                                          · exact e50 (h17.trans h26.symm)
                                      · exact e4 (h1.trans h6.symm)
                                · exact e45 (h15.trans h23.symm)
                            · exact e61 (h27.trans h30.symm)
                          · exact e8 (h2.trans h3.symm)
                          · rcases key (col 8) with h8 | h8 | h8
                            · exact e24 (h8.trans h20.symm)
                            · rcases key (col 23) with h23 | h23 | h23
                              · rcases key (col 24) with h24 | h24 | h24
                                · exact e57 (h23.trans h24.symm)
                                · exact e25 (h8.trans h24.symm)
                                · rcases key (col 28) with h28 | h28 | h28
                                  · exact e55 (h20.trans h28.symm)
                                  · rcases key (col 1) with h1 | h1 | h1
                                    · rcases key (col 29) with h29 | h29 | h29
                                      · exact e7 (h1.trans h29.symm)
                                      · exact e62 (h28.trans h29.symm)
                                      · rcases key (col 26) with h26 | h26 | h26
                                        · rcases key (col 25) with h25 | h25 | h25
                                          · exact e59 (h25.trans h26.symm)
                                          · rcases key (col 5) with h5 | h5 | h5
                                            · exact e17 (h5.trans h20.symm)
                                            · exact e18 (h5.trans h25.symm)
                                            · exact e19 (h5.trans h29.symm)
                                          · exact e3 (h0.trans h25.symm)
                                        · exact e54 (h19.trans h26.symm)
                                        · exact e60 (h26.trans h29.symm)
                                    · rcases key (col 17) with h17 | h17 | h17
                                      · exact e49 (h17.trans h20.symm)
                                      · exact e5 (h1.trans h17.symm)
                                      · rcases key (col 26) with h26 | h26 | h26
                                        · rcases key (col 25) with h25 | h25 | h25
                                          · exact e59 (h25.trans h26.symm)
                                          · rcases key (col 5) with h5 | h5 | h5
                                            · exact e17 (h5.trans h20.symm)
                                            · exact e18 (h5.trans h25.symm)
                                            · rcases key (col 29) with h29 | h29 | h29
                                              · exact e60 (h26.trans h29.symm)
                                              · exact e7 (h1.trans h29.symm)
                                              · exact e19 (h5.trans h29.symm)
                                          · exact e3 (h0.trans h25.symm)
                                        · exact e54 (h19.trans h26.symm)
                                        · exact e50 (h17.trans h26.symm)
                                    · exact e6 (h1.trans h24.symm)
                                  · exact e58 (h24.trans h28.symm)
                              · rcases key (col 6) with h6 | h6 | h6
                                · exact e20 (h6.trans h20.symm)
                                · exact e21 (h6.trans h23.symm)
                                · rcases key (col 15) with h15 | h15 | h15
                                  · exact e44 (h15.trans h20.symm)
                                  · exact e45 (h15.trans h23.symm)
                                  · rcases key (col 1) with h1 | h1 | h1
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e6 (h1.trans h24.symm)
                                      · exact e25 (h8.trans h24.symm)
                                      · rcases key (col 28) with h28 | h28 | h28
                                        · exact e55 (h20.trans h28.symm)
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · exact e7 (h1.trans h29.symm)
                                          · exact e62 (h28.trans h29.symm)
                                          · rcases key (col 26) with h26 | h26 | h26
                                            · rcases key (col 25) with h25 | h25 | h25
                                              · exact e59 (h25.trans h26.symm)
                                              · rcases key (col 5) with h5 | h5 | h5
                                                · exact e17 (h5.trans h20.symm)
                                                · exact e18 (h5.trans h25.symm)
                                                · exact e19 (h5.trans h29.symm)
                                              · exact e3 (h0.trans h25.symm)
                                            · exact e54 (h19.trans h26.symm)
                                            · exact e60 (h26.trans h29.symm)
                                        · exact e58 (h24.trans h28.symm)
                                    · rcases key (col 17) with h17 | h17 | h17
                                      · exact e49 (h17.trans h20.symm)
                                      · exact e5 (h1.trans h17.symm)
                                      · rcases key (col 26) with h26 | h26 | h26
                                        · rcases key (col 25) with h25 | h25 | h25
                                          · exact e59 (h25.trans h26.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · exact e60 (h26.trans h29.symm)
                                            · exact e7 (h1.trans h29.symm)
                                            · rcases key (col 5) with h5 | h5 | h5
                                              · exact e17 (h5.trans h20.symm)
                                              · exact e18 (h5.trans h25.symm)
                                              · exact e19 (h5.trans h29.symm)
                                          · exact e3 (h0.trans h25.symm)
                                        · exact e54 (h19.trans h26.symm)
                                        · exact e50 (h17.trans h26.symm)
                                    · exact e4 (h1.trans h6.symm)
                              · exact e12 (h3.trans h23.symm)
                            · exact e11 (h3.trans h8.symm)
                        · exact e10 (h2.trans h27.symm)
                    · rcases key (col 16) with h16 | h16 | h16
                      · exact e47 (h16.trans h20.symm)
                      · exact e41 (h14.trans h16.symm)
                      · rcases key (col 13) with h13 | h13 | h13
                        · exact e39 (h13.trans h18.symm)
                        · exact e38 (h13.trans h14.symm)
                        · rcases key (col 25) with h25 | h25 | h25
                          · rcases key (col 26) with h26 | h26 | h26
                            · exact e59 (h25.trans h26.symm)
                            · exact e54 (h19.trans h26.symm)
                            · rcases key (col 17) with h17 | h17 | h17
                              · exact e49 (h17.trans h20.symm)
                              · rcases key (col 1) with h1 | h1 | h1
                                · rcases key (col 29) with h29 | h29 | h29
                                  · exact e7 (h1.trans h29.symm)
                                  · rcases key (col 28) with h28 | h28 | h28
                                    · exact e55 (h20.trans h28.symm)
                                    · exact e62 (h28.trans h29.symm)
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e6 (h1.trans h24.symm)
                                      · rcases key (col 8) with h8 | h8 | h8
                                        · exact e24 (h8.trans h20.symm)
                                        · exact e25 (h8.trans h24.symm)
                                        · rcases key (col 5) with h5 | h5 | h5
                                          · exact e17 (h5.trans h20.symm)
                                          · exact e19 (h5.trans h29.symm)
                                          · rcases key (col 11) with h11 | h11 | h11
                                            · rcases key (col 3) with h3 | h3 | h3
                                              · rcases key (col 23) with h23 | h23 | h23
                                                · exact e12 (h3.trans h23.symm)
                                                · exact e57 (h23.trans h24.symm)
                                                · rcases key (col 30) with h30 | h30 | h30
                                                  · exact e13 (h3.trans h30.symm)
                                                  · rcases key (col 15) with h15 | h15 | h15
                                                    · exact e44 (h15.trans h20.symm)
                                                    · exact e46 (h15.trans h30.symm)
                                                    · exact e45 (h15.trans h23.symm)
                                                  · exact e48 (h16.trans h30.symm)
                                              · rcases key (col 30) with h30 | h30 | h30
                                                · rcases key (col 2) with h2 | h2 | h2
                                                  · exact e9 (h2.trans h20.symm)
                                                  · exact e8 (h2.trans h3.symm)
                                                  · rcases key (col 27) with h27 | h27 | h27
                                                    · exact e61 (h27.trans h30.symm)
                                                    · exact e30 (h10.trans h27.symm)
                                                    · exact e10 (h2.trans h27.symm)
                                                · exact e13 (h3.trans h30.symm)
                                                · exact e48 (h16.trans h30.symm)
                                              · exact e11 (h3.trans h8.symm)
                                            · exact e32 (h11.trans h12.symm)
                                            · exact e34 (h11.trans h28.symm)
                                      · exact e58 (h24.trans h28.symm)
                                  · exact e60 (h26.trans h29.symm)
                                · exact e5 (h1.trans h17.symm)
                                · rcases key (col 6) with h6 | h6 | h6
                                  · exact e20 (h6.trans h20.symm)
                                  · rcases key (col 23) with h23 | h23 | h23
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e57 (h23.trans h24.symm)
                                      · rcases key (col 28) with h28 | h28 | h28
                                        · exact e55 (h20.trans h28.symm)
                                        · exact e58 (h24.trans h28.symm)
                                        · rcases key (col 8) with h8 | h8 | h8
                                          · exact e24 (h8.trans h20.symm)
                                          · exact e25 (h8.trans h24.symm)
                                          · rcases key (col 3) with h3 | h3 | h3
                                            · exact e12 (h3.trans h23.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · rcases key (col 2) with h2 | h2 | h2
                                                · exact e9 (h2.trans h20.symm)
                                                · exact e8 (h2.trans h3.symm)
                                                · rcases key (col 27) with h27 | h27 | h27
                                                  · exact e61 (h27.trans h30.symm)
                                                  · exact e30 (h10.trans h27.symm)
                                                  · exact e10 (h2.trans h27.symm)
                                              · exact e13 (h3.trans h30.symm)
                                              · exact e48 (h16.trans h30.symm)
                                            · exact e11 (h3.trans h8.symm)
                                      · exact e6 (h1.trans h24.symm)
                                    · exact e21 (h6.trans h23.symm)
                                    · rcases key (col 15) with h15 | h15 | h15
                                      · exact e44 (h15.trans h20.symm)
                                      · rcases key (col 30) with h30 | h30 | h30
                                        · rcases key (col 3) with h3 | h3 | h3
                                          · exact e13 (h3.trans h30.symm)
                                          · rcases key (col 2) with h2 | h2 | h2
                                            · exact e9 (h2.trans h20.symm)
                                            · exact e8 (h2.trans h3.symm)
                                            · rcases key (col 27) with h27 | h27 | h27
                                              · exact e61 (h27.trans h30.symm)
                                              · exact e30 (h10.trans h27.symm)
                                              · exact e10 (h2.trans h27.symm)
                                          · exact e12 (h3.trans h23.symm)
                                        · exact e46 (h15.trans h30.symm)
                                        · exact e48 (h16.trans h30.symm)
                                      · exact e45 (h15.trans h23.symm)
                                  · exact e4 (h1.trans h6.symm)
                              · exact e50 (h17.trans h26.symm)
                          · rcases key (col 5) with h5 | h5 | h5
                            · exact e17 (h5.trans h20.symm)
                            · exact e18 (h5.trans h25.symm)
                            · rcases key (col 4) with h4 | h4 | h4
                              · exact e14 (h4.trans h20.symm)
                              · exact e16 (h4.trans h25.symm)
                              · rcases key (col 28) with h28 | h28 | h28
                                · exact e55 (h20.trans h28.symm)
                                · rcases key (col 29) with h29 | h29 | h29
                                  · rcases key (col 26) with h26 | h26 | h26
                                    · exact e60 (h26.trans h29.symm)
                                    · exact e54 (h19.trans h26.symm)
                                    · rcases key (col 17) with h17 | h17 | h17
                                      · exact e49 (h17.trans h20.symm)
                                      · rcases key (col 1) with h1 | h1 | h1
                                        · exact e7 (h1.trans h29.symm)
                                        · exact e5 (h1.trans h17.symm)
                                        · rcases key (col 24) with h24 | h24 | h24
                                          · rcases key (col 6) with h6 | h6 | h6
                                            · exact e20 (h6.trans h20.symm)
                                            · rcases key (col 23) with h23 | h23 | h23
                                              · exact e57 (h23.trans h24.symm)
                                              · exact e21 (h6.trans h23.symm)
                                              · rcases key (col 15) with h15 | h15 | h15
                                                · exact e44 (h15.trans h20.symm)
                                                · rcases key (col 30) with h30 | h30 | h30
                                                  · rcases key (col 3) with h3 | h3 | h3
                                                    · exact e13 (h3.trans h30.symm)
                                                    · rcases key (col 2) with h2 | h2 | h2
                                                      · exact e9 (h2.trans h20.symm)
                                                      · exact e8 (h2.trans h3.symm)
                                                      · rcases key (col 27) with h27 | h27 | h27
                                                        · exact e61 (h27.trans h30.symm)
                                                        · exact e30 (h10.trans h27.symm)
                                                        · exact e10 (h2.trans h27.symm)
                                                    · exact e12 (h3.trans h23.symm)
                                                  · exact e46 (h15.trans h30.symm)
                                                  · exact e48 (h16.trans h30.symm)
                                                · exact e45 (h15.trans h23.symm)
                                            · exact e4 (h1.trans h6.symm)
                                          · exact e58 (h24.trans h28.symm)
                                          · exact e6 (h1.trans h24.symm)
                                      · exact e50 (h17.trans h26.symm)
                                  · exact e62 (h28.trans h29.symm)
                                  · exact e19 (h5.trans h29.symm)
                                · rcases key (col 11) with h11 | h11 | h11
                                  · rcases key (col 24) with h24 | h24 | h24
                                    · rcases key (col 1) with h1 | h1 | h1
                                      · exact e6 (h1.trans h24.symm)
                                      · rcases key (col 6) with h6 | h6 | h6
                                        · exact e20 (h6.trans h20.symm)
                                        · exact e4 (h1.trans h6.symm)
                                        · rcases key (col 23) with h23 | h23 | h23
                                          · exact e57 (h23.trans h24.symm)
                                          · rcases key (col 15) with h15 | h15 | h15
                                            · exact e44 (h15.trans h20.symm)
                                            · exact e45 (h15.trans h23.symm)
                                            · rcases key (col 17) with h17 | h17 | h17
                                              · exact e49 (h17.trans h20.symm)
                                              · exact e5 (h1.trans h17.symm)
                                              · rcases key (col 26) with h26 | h26 | h26
                                                · rcases key (col 29) with h29 | h29 | h29
                                                  · exact e60 (h26.trans h29.symm)
                                                  · exact e7 (h1.trans h29.symm)
                                                  · exact e19 (h5.trans h29.symm)
                                                · exact e54 (h19.trans h26.symm)
                                                · exact e50 (h17.trans h26.symm)
                                          · exact e21 (h6.trans h23.symm)
                                      · rcases key (col 6) with h6 | h6 | h6
                                        · exact e20 (h6.trans h20.symm)
                                        · rcases key (col 23) with h23 | h23 | h23
                                          · exact e57 (h23.trans h24.symm)
                                          · exact e21 (h6.trans h23.symm)
                                          · rcases key (col 15) with h15 | h15 | h15
                                            · exact e44 (h15.trans h20.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · rcases key (col 3) with h3 | h3 | h3
                                                · exact e13 (h3.trans h30.symm)
                                                · rcases key (col 2) with h2 | h2 | h2
                                                  · exact e9 (h2.trans h20.symm)
                                                  · exact e8 (h2.trans h3.symm)
                                                  · rcases key (col 27) with h27 | h27 | h27
                                                    · exact e61 (h27.trans h30.symm)
                                                    · exact e30 (h10.trans h27.symm)
                                                    · exact e10 (h2.trans h27.symm)
                                                · exact e12 (h3.trans h23.symm)
                                              · exact e46 (h15.trans h30.symm)
                                              · exact e48 (h16.trans h30.symm)
                                            · exact e45 (h15.trans h23.symm)
                                        · exact e4 (h1.trans h6.symm)
                                    · rcases key (col 8) with h8 | h8 | h8
                                      · exact e24 (h8.trans h20.symm)
                                      · exact e25 (h8.trans h24.symm)
                                      · rcases key (col 1) with h1 | h1 | h1
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · exact e7 (h1.trans h29.symm)
                                          · rcases key (col 3) with h3 | h3 | h3
                                            · rcases key (col 23) with h23 | h23 | h23
                                              · exact e12 (h3.trans h23.symm)
                                              · exact e57 (h23.trans h24.symm)
                                              · rcases key (col 30) with h30 | h30 | h30
                                                · exact e13 (h3.trans h30.symm)
                                                · rcases key (col 15) with h15 | h15 | h15
                                                  · exact e44 (h15.trans h20.symm)
                                                  · exact e46 (h15.trans h30.symm)
                                                  · exact e45 (h15.trans h23.symm)
                                                · exact e48 (h16.trans h30.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · rcases key (col 2) with h2 | h2 | h2
                                                · exact e9 (h2.trans h20.symm)
                                                · exact e8 (h2.trans h3.symm)
                                                · rcases key (col 27) with h27 | h27 | h27
                                                  · exact e61 (h27.trans h30.symm)
                                                  · exact e30 (h10.trans h27.symm)
                                                  · exact e10 (h2.trans h27.symm)
                                              · exact e13 (h3.trans h30.symm)
                                              · exact e48 (h16.trans h30.symm)
                                            · exact e11 (h3.trans h8.symm)
                                          · exact e19 (h5.trans h29.symm)
                                        · exact e6 (h1.trans h24.symm)
                                        · rcases key (col 6) with h6 | h6 | h6
                                          · exact e20 (h6.trans h20.symm)
                                          · rcases key (col 17) with h17 | h17 | h17
                                            · exact e49 (h17.trans h20.symm)
                                            · rcases key (col 3) with h3 | h3 | h3
                                              · rcases key (col 30) with h30 | h30 | h30
                                                · exact e13 (h3.trans h30.symm)
                                                · rcases key (col 15) with h15 | h15 | h15
                                                  · exact e44 (h15.trans h20.symm)
                                                  · exact e46 (h15.trans h30.symm)
                                                  · rcases key (col 23) with h23 | h23 | h23
                                                    · exact e12 (h3.trans h23.symm)
                                                    · exact e21 (h6.trans h23.symm)
                                                    · exact e45 (h15.trans h23.symm)
                                                · exact e48 (h16.trans h30.symm)
                                              · rcases key (col 30) with h30 | h30 | h30
                                                · rcases key (col 2) with h2 | h2 | h2
                                                  · exact e9 (h2.trans h20.symm)
                                                  · exact e8 (h2.trans h3.symm)
                                                  · rcases key (col 27) with h27 | h27 | h27
                                                    · exact e61 (h27.trans h30.symm)
                                                    · exact e30 (h10.trans h27.symm)
                                                    · exact e10 (h2.trans h27.symm)
                                                · exact e13 (h3.trans h30.symm)
                                                · exact e48 (h16.trans h30.symm)
                                              · exact e11 (h3.trans h8.symm)
                                            · exact e5 (h1.trans h17.symm)
                                          · exact e4 (h1.trans h6.symm)
                                    · exact e58 (h24.trans h28.symm)
                                  · exact e32 (h11.trans h12.symm)
                                  · exact e34 (h11.trans h28.symm)
                          · exact e3 (h0.trans h25.symm)
                    · exact e43 (h14.trans h31.symm)
                  · exact e31 (h10.trans h31.symm)
              · exact e27 (h9.trans h22.symm)
            · exact e35 (h12.trans h18.symm)
            · exact e51 (h18.trans h22.symm)
        · exact e37 (h12.trans h21.symm)
        · exact e2 (h0.trans h21.symm)
      · rcases key (col 11) with h11 | h11 | h11
        · rcases key (col 18) with h18 | h18 | h18
          · rcases key (col 22) with h22 | h22 | h22
            · exact e51 (h18.trans h22.symm)
            · exact e23 (h7.trans h22.symm)
            · rcases key (col 9) with h9 | h9 | h9
              · exact e26 (h9.trans h20.symm)
              · rcases key (col 31) with h31 | h31 | h31
                · exact e52 (h18.trans h31.symm)
                · exact e28 (h9.trans h31.symm)
                · rcases key (col 10) with h10 | h10 | h10
                  · exact e29 (h10.trans h20.symm)
                  · rcases key (col 14) with h14 | h14 | h14
                    · rcases key (col 27) with h27 | h27 | h27
                      · exact e42 (h14.trans h27.symm)
                      · exact e30 (h10.trans h27.symm)
                      · rcases key (col 2) with h2 | h2 | h2
                        · exact e9 (h2.trans h20.symm)
                        · rcases key (col 3) with h3 | h3 | h3
                          · rcases key (col 30) with h30 | h30 | h30
                            · exact e13 (h3.trans h30.symm)
                            · rcases key (col 15) with h15 | h15 | h15
                              · exact e44 (h15.trans h20.symm)
                              · exact e46 (h15.trans h30.symm)
                              · rcases key (col 23) with h23 | h23 | h23
                                · exact e12 (h3.trans h23.symm)
                                · rcases key (col 6) with h6 | h6 | h6
                                  · exact e20 (h6.trans h20.symm)
                                  · exact e21 (h6.trans h23.symm)
                                  · rcases key (col 16) with h16 | h16 | h16
                                    · exact e41 (h14.trans h16.symm)
                                    · exact e48 (h16.trans h30.symm)
                                    · rcases key (col 1) with h1 | h1 | h1
                                      · rcases key (col 24) with h24 | h24 | h24
                                        · exact e6 (h1.trans h24.symm)
                                        · exact e57 (h23.trans h24.symm)
                                        · rcases key (col 28) with h28 | h28 | h28
                                          · exact e34 (h11.trans h28.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · exact e7 (h1.trans h29.symm)
                                            · exact e62 (h28.trans h29.symm)
                                            · rcases key (col 26) with h26 | h26 | h26
                                              · rcases key (col 25) with h25 | h25 | h25
                                                · exact e59 (h25.trans h26.symm)
                                                · rcases key (col 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h20.symm)
                                                  · exact e18 (h5.trans h25.symm)
                                                  · exact e19 (h5.trans h29.symm)
                                                · exact e3 (h0.trans h25.symm)
                                              · exact e54 (h19.trans h26.symm)
                                              · exact e60 (h26.trans h29.symm)
                                          · exact e58 (h24.trans h28.symm)
                                      · rcases key (col 17) with h17 | h17 | h17
                                        · exact e49 (h17.trans h20.symm)
                                        · exact e5 (h1.trans h17.symm)
                                        · rcases key (col 26) with h26 | h26 | h26
                                          · rcases key (col 25) with h25 | h25 | h25
                                            · exact e59 (h25.trans h26.symm)
                                            · rcases key (col 29) with h29 | h29 | h29
                                              · exact e60 (h26.trans h29.symm)
                                              · exact e7 (h1.trans h29.symm)
                                              · rcases key (col 5) with h5 | h5 | h5
                                                · exact e17 (h5.trans h20.symm)
                                                · exact e18 (h5.trans h25.symm)
                                                · exact e19 (h5.trans h29.symm)
                                            · exact e3 (h0.trans h25.symm)
                                          · exact e54 (h19.trans h26.symm)
                                          · exact e50 (h17.trans h26.symm)
                                      · exact e4 (h1.trans h6.symm)
                                · exact e45 (h15.trans h23.symm)
                            · exact e61 (h27.trans h30.symm)
                          · exact e8 (h2.trans h3.symm)
                          · rcases key (col 8) with h8 | h8 | h8
                            · exact e24 (h8.trans h20.symm)
                            · rcases key (col 23) with h23 | h23 | h23
                              · rcases key (col 24) with h24 | h24 | h24
                                · exact e57 (h23.trans h24.symm)
                                · exact e25 (h8.trans h24.symm)
                                · rcases key (col 28) with h28 | h28 | h28
                                  · exact e34 (h11.trans h28.symm)
                                  · rcases key (col 1) with h1 | h1 | h1
                                    · rcases key (col 29) with h29 | h29 | h29
                                      · exact e7 (h1.trans h29.symm)
                                      · exact e62 (h28.trans h29.symm)
                                      · rcases key (col 26) with h26 | h26 | h26
                                        · rcases key (col 25) with h25 | h25 | h25
                                          · exact e59 (h25.trans h26.symm)
                                          · rcases key (col 5) with h5 | h5 | h5
                                            · exact e17 (h5.trans h20.symm)
                                            · exact e18 (h5.trans h25.symm)
                                            · exact e19 (h5.trans h29.symm)
                                          · exact e3 (h0.trans h25.symm)
                                        · exact e54 (h19.trans h26.symm)
                                        · exact e60 (h26.trans h29.symm)
                                    · rcases key (col 17) with h17 | h17 | h17
                                      · exact e49 (h17.trans h20.symm)
                                      · exact e5 (h1.trans h17.symm)
                                      · rcases key (col 26) with h26 | h26 | h26
                                        · rcases key (col 25) with h25 | h25 | h25
                                          · exact e59 (h25.trans h26.symm)
                                          · rcases key (col 4) with h4 | h4 | h4
                                            · exact e14 (h4.trans h20.symm)
                                            · exact e16 (h4.trans h25.symm)
                                            · rcases key (col 5) with h5 | h5 | h5
                                              · exact e17 (h5.trans h20.symm)
                                              · exact e18 (h5.trans h25.symm)
                                              · rcases key (col 29) with h29 | h29 | h29
                                                · exact e60 (h26.trans h29.symm)
                                                · exact e7 (h1.trans h29.symm)
                                                · exact e19 (h5.trans h29.symm)
                                          · exact e3 (h0.trans h25.symm)
                                        · exact e54 (h19.trans h26.symm)
                                        · exact e50 (h17.trans h26.symm)
                                    · exact e6 (h1.trans h24.symm)
                                  · exact e58 (h24.trans h28.symm)
                              · rcases key (col 6) with h6 | h6 | h6
                                · exact e20 (h6.trans h20.symm)
                                · exact e21 (h6.trans h23.symm)
                                · rcases key (col 15) with h15 | h15 | h15
                                  · exact e44 (h15.trans h20.symm)
                                  · exact e45 (h15.trans h23.symm)
                                  · rcases key (col 1) with h1 | h1 | h1
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e6 (h1.trans h24.symm)
                                      · exact e25 (h8.trans h24.symm)
                                      · rcases key (col 28) with h28 | h28 | h28
                                        · exact e34 (h11.trans h28.symm)
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · exact e7 (h1.trans h29.symm)
                                          · exact e62 (h28.trans h29.symm)
                                          · rcases key (col 26) with h26 | h26 | h26
                                            · rcases key (col 25) with h25 | h25 | h25
                                              · exact e59 (h25.trans h26.symm)
                                              · rcases key (col 5) with h5 | h5 | h5
                                                · exact e17 (h5.trans h20.symm)
                                                · exact e18 (h5.trans h25.symm)
                                                · exact e19 (h5.trans h29.symm)
                                              · exact e3 (h0.trans h25.symm)
                                            · exact e54 (h19.trans h26.symm)
                                            · exact e60 (h26.trans h29.symm)
                                        · exact e58 (h24.trans h28.symm)
                                    · rcases key (col 17) with h17 | h17 | h17
                                      · exact e49 (h17.trans h20.symm)
                                      · exact e5 (h1.trans h17.symm)
                                      · rcases key (col 26) with h26 | h26 | h26
                                        · rcases key (col 25) with h25 | h25 | h25
                                          · exact e59 (h25.trans h26.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · exact e60 (h26.trans h29.symm)
                                            · exact e7 (h1.trans h29.symm)
                                            · rcases key (col 5) with h5 | h5 | h5
                                              · exact e17 (h5.trans h20.symm)
                                              · exact e18 (h5.trans h25.symm)
                                              · exact e19 (h5.trans h29.symm)
                                          · exact e3 (h0.trans h25.symm)
                                        · exact e54 (h19.trans h26.symm)
                                        · exact e50 (h17.trans h26.symm)
                                    · exact e4 (h1.trans h6.symm)
                              · exact e12 (h3.trans h23.symm)
                            · exact e11 (h3.trans h8.symm)
                        · exact e10 (h2.trans h27.symm)
                    · rcases key (col 16) with h16 | h16 | h16
                      · exact e47 (h16.trans h20.symm)
                      · exact e41 (h14.trans h16.symm)
                      · rcases key (col 13) with h13 | h13 | h13
                        · exact e39 (h13.trans h18.symm)
                        · exact e38 (h13.trans h14.symm)
                        · rcases key (col 25) with h25 | h25 | h25
                          · rcases key (col 26) with h26 | h26 | h26
                            · exact e59 (h25.trans h26.symm)
                            · exact e54 (h19.trans h26.symm)
                            · rcases key (col 17) with h17 | h17 | h17
                              · exact e49 (h17.trans h20.symm)
                              · rcases key (col 1) with h1 | h1 | h1
                                · rcases key (col 29) with h29 | h29 | h29
                                  · exact e7 (h1.trans h29.symm)
                                  · rcases key (col 28) with h28 | h28 | h28
                                    · exact e34 (h11.trans h28.symm)
                                    · exact e62 (h28.trans h29.symm)
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e6 (h1.trans h24.symm)
                                      · rcases key (col 8) with h8 | h8 | h8
                                        · exact e24 (h8.trans h20.symm)
                                        · exact e25 (h8.trans h24.symm)
                                        · rcases key (col 5) with h5 | h5 | h5
                                          · exact e17 (h5.trans h20.symm)
                                          · exact e19 (h5.trans h29.symm)
                                          · rcases key (col 3) with h3 | h3 | h3
                                            · rcases key (col 23) with h23 | h23 | h23
                                              · exact e12 (h3.trans h23.symm)
                                              · exact e57 (h23.trans h24.symm)
                                              · rcases key (col 30) with h30 | h30 | h30
                                                · exact e13 (h3.trans h30.symm)
                                                · rcases key (col 15) with h15 | h15 | h15
                                                  · exact e44 (h15.trans h20.symm)
                                                  · exact e46 (h15.trans h30.symm)
                                                  · exact e45 (h15.trans h23.symm)
                                                · exact e48 (h16.trans h30.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · rcases key (col 2) with h2 | h2 | h2
                                                · exact e9 (h2.trans h20.symm)
                                                · exact e8 (h2.trans h3.symm)
                                                · rcases key (col 27) with h27 | h27 | h27
                                                  · exact e61 (h27.trans h30.symm)
                                                  · exact e30 (h10.trans h27.symm)
                                                  · exact e10 (h2.trans h27.symm)
                                              · exact e13 (h3.trans h30.symm)
                                              · exact e48 (h16.trans h30.symm)
                                            · exact e11 (h3.trans h8.symm)
                                      · exact e58 (h24.trans h28.symm)
                                  · exact e60 (h26.trans h29.symm)
                                · exact e5 (h1.trans h17.symm)
                                · rcases key (col 6) with h6 | h6 | h6
                                  · exact e20 (h6.trans h20.symm)
                                  · rcases key (col 23) with h23 | h23 | h23
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e57 (h23.trans h24.symm)
                                      · rcases key (col 8) with h8 | h8 | h8
                                        · exact e24 (h8.trans h20.symm)
                                        · exact e25 (h8.trans h24.symm)
                                        · rcases key (col 3) with h3 | h3 | h3
                                          · exact e12 (h3.trans h23.symm)
                                          · rcases key (col 30) with h30 | h30 | h30
                                            · rcases key (col 2) with h2 | h2 | h2
                                              · exact e9 (h2.trans h20.symm)
                                              · exact e8 (h2.trans h3.symm)
                                              · rcases key (col 27) with h27 | h27 | h27
                                                · exact e61 (h27.trans h30.symm)
                                                · exact e30 (h10.trans h27.symm)
                                                · exact e10 (h2.trans h27.symm)
                                            · exact e13 (h3.trans h30.symm)
                                            · exact e48 (h16.trans h30.symm)
                                          · exact e11 (h3.trans h8.symm)
                                      · exact e6 (h1.trans h24.symm)
                                    · exact e21 (h6.trans h23.symm)
                                    · rcases key (col 15) with h15 | h15 | h15
                                      · exact e44 (h15.trans h20.symm)
                                      · rcases key (col 30) with h30 | h30 | h30
                                        · rcases key (col 3) with h3 | h3 | h3
                                          · exact e13 (h3.trans h30.symm)
                                          · rcases key (col 2) with h2 | h2 | h2
                                            · exact e9 (h2.trans h20.symm)
                                            · exact e8 (h2.trans h3.symm)
                                            · rcases key (col 27) with h27 | h27 | h27
                                              · exact e61 (h27.trans h30.symm)
                                              · exact e30 (h10.trans h27.symm)
                                              · exact e10 (h2.trans h27.symm)
                                          · exact e12 (h3.trans h23.symm)
                                        · exact e46 (h15.trans h30.symm)
                                        · exact e48 (h16.trans h30.symm)
                                      · exact e45 (h15.trans h23.symm)
                                  · exact e4 (h1.trans h6.symm)
                              · exact e50 (h17.trans h26.symm)
                          · rcases key (col 4) with h4 | h4 | h4
                            · exact e14 (h4.trans h20.symm)
                            · exact e16 (h4.trans h25.symm)
                            · rcases key (col 5) with h5 | h5 | h5
                              · exact e17 (h5.trans h20.symm)
                              · exact e18 (h5.trans h25.symm)
                              · rcases key (col 29) with h29 | h29 | h29
                                · rcases key (col 26) with h26 | h26 | h26
                                  · exact e60 (h26.trans h29.symm)
                                  · exact e54 (h19.trans h26.symm)
                                  · rcases key (col 17) with h17 | h17 | h17
                                    · exact e49 (h17.trans h20.symm)
                                    · rcases key (col 1) with h1 | h1 | h1
                                      · exact e7 (h1.trans h29.symm)
                                      · exact e5 (h1.trans h17.symm)
                                      · rcases key (col 6) with h6 | h6 | h6
                                        · exact e20 (h6.trans h20.symm)
                                        · rcases key (col 23) with h23 | h23 | h23
                                          · rcases key (col 24) with h24 | h24 | h24
                                            · exact e57 (h23.trans h24.symm)
                                            · rcases key (col 8) with h8 | h8 | h8
                                              · exact e24 (h8.trans h20.symm)
                                              · exact e25 (h8.trans h24.symm)
                                              · rcases key (col 3) with h3 | h3 | h3
                                                · exact e12 (h3.trans h23.symm)
                                                · rcases key (col 30) with h30 | h30 | h30
                                                  · rcases key (col 2) with h2 | h2 | h2
                                                    · exact e9 (h2.trans h20.symm)
                                                    · exact e8 (h2.trans h3.symm)
                                                    · rcases key (col 27) with h27 | h27 | h27
                                                      · exact e61 (h27.trans h30.symm)
                                                      · exact e30 (h10.trans h27.symm)
                                                      · exact e10 (h2.trans h27.symm)
                                                  · exact e13 (h3.trans h30.symm)
                                                  · exact e48 (h16.trans h30.symm)
                                                · exact e11 (h3.trans h8.symm)
                                            · exact e6 (h1.trans h24.symm)
                                          · exact e21 (h6.trans h23.symm)
                                          · rcases key (col 15) with h15 | h15 | h15
                                            · exact e44 (h15.trans h20.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · rcases key (col 3) with h3 | h3 | h3
                                                · exact e13 (h3.trans h30.symm)
                                                · rcases key (col 2) with h2 | h2 | h2
                                                  · exact e9 (h2.trans h20.symm)
                                                  · exact e8 (h2.trans h3.symm)
                                                  · rcases key (col 27) with h27 | h27 | h27
                                                    · exact e61 (h27.trans h30.symm)
                                                    · exact e30 (h10.trans h27.symm)
                                                    · exact e10 (h2.trans h27.symm)
                                                · exact e12 (h3.trans h23.symm)
                                              · exact e46 (h15.trans h30.symm)
                                              · exact e48 (h16.trans h30.symm)
                                            · exact e45 (h15.trans h23.symm)
                                        · exact e4 (h1.trans h6.symm)
                                    · exact e50 (h17.trans h26.symm)
                                · rcases key (col 28) with h28 | h28 | h28
                                  · exact e34 (h11.trans h28.symm)
                                  · exact e62 (h28.trans h29.symm)
                                  · rcases key (col 1) with h1 | h1 | h1
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e6 (h1.trans h24.symm)
                                      · rcases key (col 8) with h8 | h8 | h8
                                        · exact e24 (h8.trans h20.symm)
                                        · exact e25 (h8.trans h24.symm)
                                        · rcases key (col 3) with h3 | h3 | h3
                                          · rcases key (col 23) with h23 | h23 | h23
                                            · exact e12 (h3.trans h23.symm)
                                            · exact e57 (h23.trans h24.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · exact e13 (h3.trans h30.symm)
                                              · rcases key (col 15) with h15 | h15 | h15
                                                · exact e44 (h15.trans h20.symm)
                                                · exact e46 (h15.trans h30.symm)
                                                · exact e45 (h15.trans h23.symm)
                                              · exact e48 (h16.trans h30.symm)
                                          · rcases key (col 30) with h30 | h30 | h30
                                            · rcases key (col 2) with h2 | h2 | h2
                                              · exact e9 (h2.trans h20.symm)
                                              · exact e8 (h2.trans h3.symm)
                                              · rcases key (col 27) with h27 | h27 | h27
                                                · exact e61 (h27.trans h30.symm)
                                                · exact e30 (h10.trans h27.symm)
                                                · exact e10 (h2.trans h27.symm)
                                            · exact e13 (h3.trans h30.symm)
                                            · exact e48 (h16.trans h30.symm)
                                          · exact e11 (h3.trans h8.symm)
                                      · exact e58 (h24.trans h28.symm)
                                    · exact e7 (h1.trans h29.symm)
                                    · rcases key (col 6) with h6 | h6 | h6
                                      · exact e20 (h6.trans h20.symm)
                                      · rcases key (col 17) with h17 | h17 | h17
                                        · exact e49 (h17.trans h20.symm)
                                        · rcases key (col 23) with h23 | h23 | h23
                                          · rcases key (col 24) with h24 | h24 | h24
                                            · exact e57 (h23.trans h24.symm)
                                            · rcases key (col 8) with h8 | h8 | h8
                                              · exact e24 (h8.trans h20.symm)
                                              · exact e25 (h8.trans h24.symm)
                                              · rcases key (col 3) with h3 | h3 | h3
                                                · exact e12 (h3.trans h23.symm)
                                                · rcases key (col 30) with h30 | h30 | h30
                                                  · rcases key (col 2) with h2 | h2 | h2
                                                    · exact e9 (h2.trans h20.symm)
                                                    · exact e8 (h2.trans h3.symm)
                                                    · rcases key (col 27) with h27 | h27 | h27
                                                      · exact e61 (h27.trans h30.symm)
                                                      · exact e30 (h10.trans h27.symm)
                                                      · exact e10 (h2.trans h27.symm)
                                                  · exact e13 (h3.trans h30.symm)
                                                  · exact e48 (h16.trans h30.symm)
                                                · exact e11 (h3.trans h8.symm)
                                            · exact e6 (h1.trans h24.symm)
                                          · exact e21 (h6.trans h23.symm)
                                          · rcases key (col 15) with h15 | h15 | h15
                                            · exact e44 (h15.trans h20.symm)
                                            · rcases key (col 30) with h30 | h30 | h30
                                              · rcases key (col 3) with h3 | h3 | h3
                                                · exact e13 (h3.trans h30.symm)
                                                · rcases key (col 2) with h2 | h2 | h2
                                                  · exact e9 (h2.trans h20.symm)
                                                  · exact e8 (h2.trans h3.symm)
                                                  · rcases key (col 27) with h27 | h27 | h27
                                                    · exact e61 (h27.trans h30.symm)
                                                    · exact e30 (h10.trans h27.symm)
                                                    · exact e10 (h2.trans h27.symm)
                                                · exact e12 (h3.trans h23.symm)
                                              · exact e46 (h15.trans h30.symm)
                                              · exact e48 (h16.trans h30.symm)
                                            · exact e45 (h15.trans h23.symm)
                                        · exact e5 (h1.trans h17.symm)
                                      · exact e4 (h1.trans h6.symm)
                                · exact e19 (h5.trans h29.symm)
                          · exact e3 (h0.trans h25.symm)
                    · exact e43 (h14.trans h31.symm)
                  · exact e31 (h10.trans h31.symm)
              · exact e27 (h9.trans h22.symm)
          · rcases key (col 13) with h13 | h13 | h13
            · exact e40 (h13.trans h20.symm)
            · exact e39 (h13.trans h18.symm)
            · rcases key (col 14) with h14 | h14 | h14
              · rcases key (col 31) with h31 | h31 | h31
                · exact e43 (h14.trans h31.symm)
                · exact e52 (h18.trans h31.symm)
                · rcases key (col 9) with h9 | h9 | h9
                  · exact e26 (h9.trans h20.symm)
                  · rcases key (col 10) with h10 | h10 | h10
                    · exact e29 (h10.trans h20.symm)
                    · rcases key (col 27) with h27 | h27 | h27
                      · exact e42 (h14.trans h27.symm)
                      · exact e30 (h10.trans h27.symm)
                      · rcases key (col 2) with h2 | h2 | h2
                        · exact e9 (h2.trans h20.symm)
                        · rcases key (col 3) with h3 | h3 | h3
                          · rcases key (col 30) with h30 | h30 | h30
                            · exact e13 (h3.trans h30.symm)
                            · rcases key (col 15) with h15 | h15 | h15
                              · exact e44 (h15.trans h20.symm)
                              · exact e46 (h15.trans h30.symm)
                              · rcases key (col 23) with h23 | h23 | h23
                                · exact e12 (h3.trans h23.symm)
                                · rcases key (col 6) with h6 | h6 | h6
                                  · exact e20 (h6.trans h20.symm)
                                  · exact e21 (h6.trans h23.symm)
                                  · rcases key (col 16) with h16 | h16 | h16
                                    · exact e41 (h14.trans h16.symm)
                                    · exact e48 (h16.trans h30.symm)
                                    · rcases key (col 1) with h1 | h1 | h1
                                      · rcases key (col 24) with h24 | h24 | h24
                                        · exact e6 (h1.trans h24.symm)
                                        · exact e57 (h23.trans h24.symm)
                                        · rcases key (col 28) with h28 | h28 | h28
                                          · exact e34 (h11.trans h28.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · exact e7 (h1.trans h29.symm)
                                            · exact e62 (h28.trans h29.symm)
                                            · rcases key (col 26) with h26 | h26 | h26
                                              · rcases key (col 25) with h25 | h25 | h25
                                                · exact e59 (h25.trans h26.symm)
                                                · rcases key (col 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h20.symm)
                                                  · exact e18 (h5.trans h25.symm)
                                                  · exact e19 (h5.trans h29.symm)
                                                · exact e3 (h0.trans h25.symm)
                                              · exact e54 (h19.trans h26.symm)
                                              · exact e60 (h26.trans h29.symm)
                                          · exact e58 (h24.trans h28.symm)
                                      · rcases key (col 17) with h17 | h17 | h17
                                        · exact e49 (h17.trans h20.symm)
                                        · exact e5 (h1.trans h17.symm)
                                        · rcases key (col 26) with h26 | h26 | h26
                                          · rcases key (col 25) with h25 | h25 | h25
                                            · exact e59 (h25.trans h26.symm)
                                            · rcases key (col 29) with h29 | h29 | h29
                                              · exact e60 (h26.trans h29.symm)
                                              · exact e7 (h1.trans h29.symm)
                                              · rcases key (col 5) with h5 | h5 | h5
                                                · exact e17 (h5.trans h20.symm)
                                                · exact e18 (h5.trans h25.symm)
                                                · exact e19 (h5.trans h29.symm)
                                            · exact e3 (h0.trans h25.symm)
                                          · exact e54 (h19.trans h26.symm)
                                          · exact e50 (h17.trans h26.symm)
                                      · exact e4 (h1.trans h6.symm)
                                · exact e45 (h15.trans h23.symm)
                            · exact e61 (h27.trans h30.symm)
                          · exact e8 (h2.trans h3.symm)
                          · rcases key (col 8) with h8 | h8 | h8
                            · exact e24 (h8.trans h20.symm)
                            · rcases key (col 23) with h23 | h23 | h23
                              · rcases key (col 24) with h24 | h24 | h24
                                · exact e57 (h23.trans h24.symm)
                                · exact e25 (h8.trans h24.symm)
                                · rcases key (col 28) with h28 | h28 | h28
                                  · exact e34 (h11.trans h28.symm)
                                  · rcases key (col 1) with h1 | h1 | h1
                                    · rcases key (col 29) with h29 | h29 | h29
                                      · exact e7 (h1.trans h29.symm)
                                      · exact e62 (h28.trans h29.symm)
                                      · rcases key (col 26) with h26 | h26 | h26
                                        · rcases key (col 25) with h25 | h25 | h25
                                          · exact e59 (h25.trans h26.symm)
                                          · rcases key (col 5) with h5 | h5 | h5
                                            · exact e17 (h5.trans h20.symm)
                                            · exact e18 (h5.trans h25.symm)
                                            · exact e19 (h5.trans h29.symm)
                                          · exact e3 (h0.trans h25.symm)
                                        · exact e54 (h19.trans h26.symm)
                                        · exact e60 (h26.trans h29.symm)
                                    · rcases key (col 17) with h17 | h17 | h17
                                      · exact e49 (h17.trans h20.symm)
                                      · exact e5 (h1.trans h17.symm)
                                      · rcases key (col 26) with h26 | h26 | h26
                                        · rcases key (col 25) with h25 | h25 | h25
                                          · exact e59 (h25.trans h26.symm)
                                          · rcases key (col 4) with h4 | h4 | h4
                                            · exact e14 (h4.trans h20.symm)
                                            · exact e16 (h4.trans h25.symm)
                                            · rcases key (col 5) with h5 | h5 | h5
                                              · exact e17 (h5.trans h20.symm)
                                              · exact e18 (h5.trans h25.symm)
                                              · rcases key (col 29) with h29 | h29 | h29
                                                · exact e60 (h26.trans h29.symm)
                                                · exact e7 (h1.trans h29.symm)
                                                · exact e19 (h5.trans h29.symm)
                                          · exact e3 (h0.trans h25.symm)
                                        · exact e54 (h19.trans h26.symm)
                                        · exact e50 (h17.trans h26.symm)
                                    · exact e6 (h1.trans h24.symm)
                                  · exact e58 (h24.trans h28.symm)
                              · rcases key (col 6) with h6 | h6 | h6
                                · exact e20 (h6.trans h20.symm)
                                · exact e21 (h6.trans h23.symm)
                                · rcases key (col 15) with h15 | h15 | h15
                                  · exact e44 (h15.trans h20.symm)
                                  · exact e45 (h15.trans h23.symm)
                                  · rcases key (col 1) with h1 | h1 | h1
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e6 (h1.trans h24.symm)
                                      · exact e25 (h8.trans h24.symm)
                                      · rcases key (col 28) with h28 | h28 | h28
                                        · exact e34 (h11.trans h28.symm)
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · exact e7 (h1.trans h29.symm)
                                          · exact e62 (h28.trans h29.symm)
                                          · rcases key (col 26) with h26 | h26 | h26
                                            · rcases key (col 25) with h25 | h25 | h25
                                              · exact e59 (h25.trans h26.symm)
                                              · rcases key (col 5) with h5 | h5 | h5
                                                · exact e17 (h5.trans h20.symm)
                                                · exact e18 (h5.trans h25.symm)
                                                · exact e19 (h5.trans h29.symm)
                                              · exact e3 (h0.trans h25.symm)
                                            · exact e54 (h19.trans h26.symm)
                                            · exact e60 (h26.trans h29.symm)
                                        · exact e58 (h24.trans h28.symm)
                                    · rcases key (col 17) with h17 | h17 | h17
                                      · exact e49 (h17.trans h20.symm)
                                      · exact e5 (h1.trans h17.symm)
                                      · rcases key (col 26) with h26 | h26 | h26
                                        · rcases key (col 25) with h25 | h25 | h25
                                          · exact e59 (h25.trans h26.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · exact e60 (h26.trans h29.symm)
                                            · exact e7 (h1.trans h29.symm)
                                            · rcases key (col 5) with h5 | h5 | h5
                                              · exact e17 (h5.trans h20.symm)
                                              · exact e18 (h5.trans h25.symm)
                                              · exact e19 (h5.trans h29.symm)
                                          · exact e3 (h0.trans h25.symm)
                                        · exact e54 (h19.trans h26.symm)
                                        · exact e50 (h17.trans h26.symm)
                                    · exact e4 (h1.trans h6.symm)
                              · exact e12 (h3.trans h23.symm)
                            · exact e11 (h3.trans h8.symm)
                        · exact e10 (h2.trans h27.symm)
                    · exact e31 (h10.trans h31.symm)
                  · exact e28 (h9.trans h31.symm)
              · rcases key (col 16) with h16 | h16 | h16
                · exact e47 (h16.trans h20.symm)
                · exact e41 (h14.trans h16.symm)
                · rcases key (col 25) with h25 | h25 | h25
                  · rcases key (col 26) with h26 | h26 | h26
                    · exact e59 (h25.trans h26.symm)
                    · exact e54 (h19.trans h26.symm)
                    · rcases key (col 17) with h17 | h17 | h17
                      · exact e49 (h17.trans h20.symm)
                      · rcases key (col 1) with h1 | h1 | h1
                        · rcases key (col 29) with h29 | h29 | h29
                          · exact e7 (h1.trans h29.symm)
                          · rcases key (col 28) with h28 | h28 | h28
                            · exact e34 (h11.trans h28.symm)
                            · exact e62 (h28.trans h29.symm)
                            · rcases key (col 24) with h24 | h24 | h24
                              · exact e6 (h1.trans h24.symm)
                              · rcases key (col 8) with h8 | h8 | h8
                                · exact e24 (h8.trans h20.symm)
                                · exact e25 (h8.trans h24.symm)
                                · rcases key (col 5) with h5 | h5 | h5
                                  · exact e17 (h5.trans h20.symm)
                                  · exact e19 (h5.trans h29.symm)
                                  · rcases key (col 3) with h3 | h3 | h3
                                    · rcases key (col 23) with h23 | h23 | h23
                                      · exact e12 (h3.trans h23.symm)
                                      · exact e57 (h23.trans h24.symm)
                                      · rcases key (col 30) with h30 | h30 | h30
                                        · exact e13 (h3.trans h30.symm)
                                        · rcases key (col 15) with h15 | h15 | h15
                                          · exact e44 (h15.trans h20.symm)
                                          · exact e46 (h15.trans h30.symm)
                                          · exact e45 (h15.trans h23.symm)
                                        · exact e48 (h16.trans h30.symm)
                                    · rcases key (col 30) with h30 | h30 | h30
                                      · rcases key (col 27) with h27 | h27 | h27
                                        · exact e61 (h27.trans h30.symm)
                                        · exact e42 (h14.trans h27.symm)
                                        · rcases key (col 2) with h2 | h2 | h2
                                          · exact e9 (h2.trans h20.symm)
                                          · exact e8 (h2.trans h3.symm)
                                          · exact e10 (h2.trans h27.symm)
                                      · exact e13 (h3.trans h30.symm)
                                      · exact e48 (h16.trans h30.symm)
                                    · exact e11 (h3.trans h8.symm)
                              · exact e58 (h24.trans h28.symm)
                          · exact e60 (h26.trans h29.symm)
                        · exact e5 (h1.trans h17.symm)
                        · rcases key (col 6) with h6 | h6 | h6
                          · exact e20 (h6.trans h20.symm)
                          · rcases key (col 23) with h23 | h23 | h23
                            · rcases key (col 24) with h24 | h24 | h24
                              · exact e57 (h23.trans h24.symm)
                              · rcases key (col 8) with h8 | h8 | h8
                                · exact e24 (h8.trans h20.symm)
                                · exact e25 (h8.trans h24.symm)
                                · rcases key (col 3) with h3 | h3 | h3
                                  · exact e12 (h3.trans h23.symm)
                                  · rcases key (col 30) with h30 | h30 | h30
                                    · rcases key (col 27) with h27 | h27 | h27
                                      · exact e61 (h27.trans h30.symm)
                                      · exact e42 (h14.trans h27.symm)
                                      · rcases key (col 2) with h2 | h2 | h2
                                        · exact e9 (h2.trans h20.symm)
                                        · exact e8 (h2.trans h3.symm)
                                        · exact e10 (h2.trans h27.symm)
                                    · exact e13 (h3.trans h30.symm)
                                    · exact e48 (h16.trans h30.symm)
                                  · exact e11 (h3.trans h8.symm)
                              · exact e6 (h1.trans h24.symm)
                            · exact e21 (h6.trans h23.symm)
                            · rcases key (col 15) with h15 | h15 | h15
                              · exact e44 (h15.trans h20.symm)
                              · rcases key (col 30) with h30 | h30 | h30
                                · rcases key (col 3) with h3 | h3 | h3
                                  · exact e13 (h3.trans h30.symm)
                                  · rcases key (col 27) with h27 | h27 | h27
                                    · exact e61 (h27.trans h30.symm)
                                    · exact e42 (h14.trans h27.symm)
                                    · rcases key (col 2) with h2 | h2 | h2
                                      · exact e9 (h2.trans h20.symm)
                                      · exact e8 (h2.trans h3.symm)
                                      · exact e10 (h2.trans h27.symm)
                                  · exact e12 (h3.trans h23.symm)
                                · exact e46 (h15.trans h30.symm)
                                · exact e48 (h16.trans h30.symm)
                              · exact e45 (h15.trans h23.symm)
                          · exact e4 (h1.trans h6.symm)
                      · exact e50 (h17.trans h26.symm)
                  · rcases key (col 4) with h4 | h4 | h4
                    · exact e14 (h4.trans h20.symm)
                    · exact e16 (h4.trans h25.symm)
                    · rcases key (col 5) with h5 | h5 | h5
                      · exact e17 (h5.trans h20.symm)
                      · exact e18 (h5.trans h25.symm)
                      · rcases key (col 27) with h27 | h27 | h27
                        · rcases key (col 30) with h30 | h30 | h30
                          · exact e61 (h27.trans h30.symm)
                          · rcases key (col 15) with h15 | h15 | h15
                            · exact e44 (h15.trans h20.symm)
                            · exact e46 (h15.trans h30.symm)
                            · rcases key (col 3) with h3 | h3 | h3
                              · rcases key (col 23) with h23 | h23 | h23
                                · exact e12 (h3.trans h23.symm)
                                · rcases key (col 6) with h6 | h6 | h6
                                  · exact e20 (h6.trans h20.symm)
                                  · exact e21 (h6.trans h23.symm)
                                  · rcases key (col 1) with h1 | h1 | h1
                                    · rcases key (col 24) with h24 | h24 | h24
                                      · exact e6 (h1.trans h24.symm)
                                      · exact e57 (h23.trans h24.symm)
                                      · rcases key (col 29) with h29 | h29 | h29
                                        · exact e7 (h1.trans h29.symm)
                                        · rcases key (col 28) with h28 | h28 | h28
                                          · exact e34 (h11.trans h28.symm)
                                          · exact e62 (h28.trans h29.symm)
                                          · exact e58 (h24.trans h28.symm)
                                        · exact e19 (h5.trans h29.symm)
                                    · rcases key (col 29) with h29 | h29 | h29
                                      · rcases key (col 17) with h17 | h17 | h17
                                        · exact e49 (h17.trans h20.symm)
                                        · exact e5 (h1.trans h17.symm)
                                        · rcases key (col 26) with h26 | h26 | h26
                                          · exact e60 (h26.trans h29.symm)
                                          · exact e54 (h19.trans h26.symm)
                                          · exact e50 (h17.trans h26.symm)
                                      · exact e7 (h1.trans h29.symm)
                                      · exact e19 (h5.trans h29.symm)
                                    · exact e4 (h1.trans h6.symm)
                                · exact e45 (h15.trans h23.symm)
                              · exact e13 (h3.trans h30.symm)
                              · rcases key (col 8) with h8 | h8 | h8
                                · exact e24 (h8.trans h20.symm)
                                · rcases key (col 2) with h2 | h2 | h2
                                  · exact e9 (h2.trans h20.symm)
                                  · rcases key (col 24) with h24 | h24 | h24
                                    · rcases key (col 23) with h23 | h23 | h23
                                      · exact e57 (h23.trans h24.symm)
                                      · rcases key (col 6) with h6 | h6 | h6
                                        · exact e20 (h6.trans h20.symm)
                                        · exact e21 (h6.trans h23.symm)
                                        · rcases key (col 1) with h1 | h1 | h1
                                          · exact e6 (h1.trans h24.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · rcases key (col 17) with h17 | h17 | h17
                                              · exact e49 (h17.trans h20.symm)
                                              · exact e5 (h1.trans h17.symm)
                                              · rcases key (col 26) with h26 | h26 | h26
                                                · exact e60 (h26.trans h29.symm)
                                                · exact e54 (h19.trans h26.symm)
                                                · exact e50 (h17.trans h26.symm)
                                            · exact e7 (h1.trans h29.symm)
                                            · exact e19 (h5.trans h29.symm)
                                          · exact e4 (h1.trans h6.symm)
                                      · exact e12 (h3.trans h23.symm)
                                    · exact e25 (h8.trans h24.symm)
                                    · rcases key (col 28) with h28 | h28 | h28
                                      · exact e34 (h11.trans h28.symm)
                                      · rcases key (col 29) with h29 | h29 | h29
                                        · rcases key (col 1) with h1 | h1 | h1
                                          · exact e7 (h1.trans h29.symm)
                                          · rcases key (col 6) with h6 | h6 | h6
                                            · exact e20 (h6.trans h20.symm)
                                            · exact e4 (h1.trans h6.symm)
                                            · rcases key (col 17) with h17 | h17 | h17
                                              · exact e49 (h17.trans h20.symm)
                                              · exact e5 (h1.trans h17.symm)
                                              · rcases key (col 26) with h26 | h26 | h26
                                                · exact e60 (h26.trans h29.symm)
                                                · exact e54 (h19.trans h26.symm)
                                                · exact e50 (h17.trans h26.symm)
                                          · exact e6 (h1.trans h24.symm)
                                        · exact e62 (h28.trans h29.symm)
                                        · exact e19 (h5.trans h29.symm)
                                      · exact e58 (h24.trans h28.symm)
                                  · exact e8 (h2.trans h3.symm)
                                · exact e11 (h3.trans h8.symm)
                          · exact e48 (h16.trans h30.symm)
                        · exact e42 (h14.trans h27.symm)
                        · rcases key (col 2) with h2 | h2 | h2
                          · exact e9 (h2.trans h20.symm)
                          · rcases key (col 10) with h10 | h10 | h10
                            · exact e29 (h10.trans h20.symm)
                            · rcases key (col 3) with h3 | h3 | h3
                              · rcases key (col 30) with h30 | h30 | h30
                                · exact e13 (h3.trans h30.symm)
                                · rcases key (col 15) with h15 | h15 | h15
                                  · exact e44 (h15.trans h20.symm)
                                  · exact e46 (h15.trans h30.symm)
                                  · rcases key (col 23) with h23 | h23 | h23
                                    · exact e12 (h3.trans h23.symm)
                                    · rcases key (col 6) with h6 | h6 | h6
                                      · exact e20 (h6.trans h20.symm)
                                      · exact e21 (h6.trans h23.symm)
                                      · rcases key (col 1) with h1 | h1 | h1
                                        · rcases key (col 24) with h24 | h24 | h24
                                          · exact e6 (h1.trans h24.symm)
                                          · exact e57 (h23.trans h24.symm)
                                          · rcases key (col 29) with h29 | h29 | h29
                                            · exact e7 (h1.trans h29.symm)
                                            · rcases key (col 28) with h28 | h28 | h28
                                              · exact e34 (h11.trans h28.symm)
                                              · exact e62 (h28.trans h29.symm)
                                              · exact e58 (h24.trans h28.symm)
                                            · exact e19 (h5.trans h29.symm)
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · rcases key (col 17) with h17 | h17 | h17
                                            · exact e49 (h17.trans h20.symm)
                                            · exact e5 (h1.trans h17.symm)
                                            · rcases key (col 26) with h26 | h26 | h26
                                              · exact e60 (h26.trans h29.symm)
                                              · exact e54 (h19.trans h26.symm)
                                              · exact e50 (h17.trans h26.symm)
                                          · exact e7 (h1.trans h29.symm)
                                          · exact e19 (h5.trans h29.symm)
                                        · exact e4 (h1.trans h6.symm)
                                    · exact e45 (h15.trans h23.symm)
                                · exact e48 (h16.trans h30.symm)
                              · exact e8 (h2.trans h3.symm)
                              · rcases key (col 8) with h8 | h8 | h8
                                · exact e24 (h8.trans h20.symm)
                                · rcases key (col 23) with h23 | h23 | h23
                                  · rcases key (col 24) with h24 | h24 | h24
                                    · exact e57 (h23.trans h24.symm)
                                    · exact e25 (h8.trans h24.symm)
                                    · rcases key (col 28) with h28 | h28 | h28
                                      · exact e34 (h11.trans h28.symm)
                                      · rcases key (col 29) with h29 | h29 | h29
                                        · rcases key (col 1) with h1 | h1 | h1
                                          · exact e7 (h1.trans h29.symm)
                                          · rcases key (col 17) with h17 | h17 | h17
                                            · exact e49 (h17.trans h20.symm)
                                            · exact e5 (h1.trans h17.symm)
                                            · rcases key (col 26) with h26 | h26 | h26
                                              · exact e60 (h26.trans h29.symm)
                                              · exact e54 (h19.trans h26.symm)
                                              · exact e50 (h17.trans h26.symm)
                                          · exact e6 (h1.trans h24.symm)
                                        · exact e62 (h28.trans h29.symm)
                                        · exact e19 (h5.trans h29.symm)
                                      · exact e58 (h24.trans h28.symm)
                                  · rcases key (col 6) with h6 | h6 | h6
                                    · exact e20 (h6.trans h20.symm)
                                    · exact e21 (h6.trans h23.symm)
                                    · rcases key (col 15) with h15 | h15 | h15
                                      · exact e44 (h15.trans h20.symm)
                                      · exact e45 (h15.trans h23.symm)
                                      · rcases key (col 1) with h1 | h1 | h1
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · exact e7 (h1.trans h29.symm)
                                          · rcases key (col 24) with h24 | h24 | h24
                                            · exact e6 (h1.trans h24.symm)
                                            · exact e25 (h8.trans h24.symm)
                                            · rcases key (col 28) with h28 | h28 | h28
                                              · exact e34 (h11.trans h28.symm)
                                              · exact e62 (h28.trans h29.symm)
                                              · exact e58 (h24.trans h28.symm)
                                          · exact e19 (h5.trans h29.symm)
                                        · rcases key (col 29) with h29 | h29 | h29
                                          · rcases key (col 17) with h17 | h17 | h17
                                            · exact e49 (h17.trans h20.symm)
                                            · exact e5 (h1.trans h17.symm)
                                            · rcases key (col 26) with h26 | h26 | h26
                                              · exact e60 (h26.trans h29.symm)
                                              · exact e54 (h19.trans h26.symm)
                                              · exact e50 (h17.trans h26.symm)
                                          · exact e7 (h1.trans h29.symm)
                                          · exact e19 (h5.trans h29.symm)
                                        · exact e4 (h1.trans h6.symm)
                                  · exact e12 (h3.trans h23.symm)
                                · exact e11 (h3.trans h8.symm)
                            · exact e30 (h10.trans h27.symm)
                          · exact e10 (h2.trans h27.symm)
                  · exact e3 (h0.trans h25.symm)
              · exact e38 (h13.trans h14.symm)
          · exact e35 (h12.trans h18.symm)
        · exact e33 (h11.trans h19.symm)
        · exact e32 (h11.trans h12.symm)
    · exact e1 (h0.trans h19.symm)

end PEqualNP.Outside.L_lib_27382_aux

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27382 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 7), (0, 19), (0, 21), (0, 25), (1, 6), (1, 17), (1, 24), (1, 29), (2, 3), (2, 20), (2, 27), (3, 8), (3, 23), (3, 30), (4, 20), (4, 21), (4, 25), (5, 20), (5, 25), (5, 29), (6, 20), (6, 23), (7, 20), (7, 22), (8, 20), (8, 24), (9, 20), (9, 22), (9, 31), (10, 20), (10, 27), (10, 31), (11, 12), (11, 19), (11, 28), (12, 18), (12, 20), (12, 21), (13, 14), (13, 18), (13, 20), (14, 16), (14, 27), (14, 31), (15, 20), (15, 23), (15, 30), (16, 20), (16, 30), (17, 20), (17, 26), (18, 22), (18, 31), (19, 20), (19, 26), (20, 28), (21, 22), (23, 24), (24, 28), (25, 26), (26, 29), (27, 30), (28, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases key (col 20) with h20 | h20 | h20 <;> rcases key (col 7) with h7 | h7 | h7
  · exact hcol (7, 20) (by simp) (h7.trans h20.symm)
  · exact PEqualNP.Outside.L_lib_27382_aux.aux (fun v => ![0, 1, 2] (col v))
      (by show ![0, 1, 2] (col 20) = 0; rw [h20]; rfl)
      (by show ![0, 1, 2] (col 7) = 1; rw [h7]; rfl)
      (fun e he h => hcol e he (by
        revert h; generalize col e.1 = x; generalize col e.2 = y; revert x y; decide))
  · exact PEqualNP.Outside.L_lib_27382_aux.aux (fun v => ![0, 2, 1] (col v))
      (by show ![0, 2, 1] (col 20) = 0; rw [h20]; rfl)
      (by show ![0, 2, 1] (col 7) = 1; rw [h7]; rfl)
      (fun e he h => hcol e he (by
        revert h; generalize col e.1 = x; generalize col e.2 = y; revert x y; decide))
  · exact PEqualNP.Outside.L_lib_27382_aux.aux (fun v => ![1, 0, 2] (col v))
      (by show ![1, 0, 2] (col 20) = 0; rw [h20]; rfl)
      (by show ![1, 0, 2] (col 7) = 1; rw [h7]; rfl)
      (fun e he h => hcol e he (by
        revert h; generalize col e.1 = x; generalize col e.2 = y; revert x y; decide))
  · exact hcol (7, 20) (by simp) (h7.trans h20.symm)
  · exact PEqualNP.Outside.L_lib_27382_aux.aux (fun v => ![2, 0, 1] (col v))
      (by show ![2, 0, 1] (col 20) = 0; rw [h20]; rfl)
      (by show ![2, 0, 1] (col 7) = 1; rw [h7]; rfl)
      (fun e he h => hcol e he (by
        revert h; generalize col e.1 = x; generalize col e.2 = y; revert x y; decide))
  · exact PEqualNP.Outside.L_lib_27382_aux.aux (fun v => ![1, 2, 0] (col v))
      (by show ![1, 2, 0] (col 20) = 0; rw [h20]; rfl)
      (by show ![1, 2, 0] (col 7) = 1; rw [h7]; rfl)
      (fun e he h => hcol e he (by
        revert h; generalize col e.1 = x; generalize col e.2 = y; revert x y; decide))
  · exact PEqualNP.Outside.L_lib_27382_aux.aux (fun v => ![2, 1, 0] (col v))
      (by show ![2, 1, 0] (col 20) = 0; rw [h20]; rfl)
      (by show ![2, 1, 0] (col 7) = 1; rw [h7]; rfl)
      (fun e he h => hcol e he (by
        revert h; generalize col e.1 = x; generalize col e.2 = y; revert x y; decide))
  · exact hcol (7, 20) (by simp) (h7.trans h20.symm)
