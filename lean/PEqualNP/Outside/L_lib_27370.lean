import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27370_aux
theorem f3 (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega

set_option maxHeartbeats 0 in
theorem key (col : ℕ → Fin 3) (hc : ∀ e ∈ [(0, 6), (0, 8), (0, 9), (0, 14), (1, 15), (1, 18), (1, 28), (2, 18), (2, 24), (2, 28), (2, 30), (3, 6), (3, 10), (3, 24), (3, 25), (4, 17), (4, 20), (4, 22), (4, 30), (5, 11), (5, 12), (5, 16), (5, 26), (5, 29), (6, 19), (6, 21), (7, 8), (7, 11), (7, 16), (7, 19), (8, 21), (8, 27), (9, 12), (9, 26), (9, 27), (10, 15), (10, 28), (11, 14), (12, 23), (13, 17), (13, 23), (13, 24), (13, 30), (14, 19), (14, 26), (15, 17), (15, 20), (15, 23), (16, 21), (18, 20), (18, 22), (19, 27), (21, 29), (22, 24), (22, 25), (23, 27), (23, 29), (25, 28), (25, 30)], col e.1 ≠ col e.2)
    (h0 : col 0 = 0) (h6 : col 6 = 1) : False := by
  have e0_6 : col 0 ≠ col 6 := hc (0, 6) (by simp)
  have e0_8 : col 0 ≠ col 8 := hc (0, 8) (by simp)
  have e0_9 : col 0 ≠ col 9 := hc (0, 9) (by simp)
  have e0_14 : col 0 ≠ col 14 := hc (0, 14) (by simp)
  have e1_15 : col 1 ≠ col 15 := hc (1, 15) (by simp)
  have e1_18 : col 1 ≠ col 18 := hc (1, 18) (by simp)
  have e1_28 : col 1 ≠ col 28 := hc (1, 28) (by simp)
  have e2_18 : col 2 ≠ col 18 := hc (2, 18) (by simp)
  have e2_24 : col 2 ≠ col 24 := hc (2, 24) (by simp)
  have e2_28 : col 2 ≠ col 28 := hc (2, 28) (by simp)
  have e2_30 : col 2 ≠ col 30 := hc (2, 30) (by simp)
  have e3_6 : col 3 ≠ col 6 := hc (3, 6) (by simp)
  have e3_10 : col 3 ≠ col 10 := hc (3, 10) (by simp)
  have e3_24 : col 3 ≠ col 24 := hc (3, 24) (by simp)
  have e3_25 : col 3 ≠ col 25 := hc (3, 25) (by simp)
  have e4_17 : col 4 ≠ col 17 := hc (4, 17) (by simp)
  have e4_20 : col 4 ≠ col 20 := hc (4, 20) (by simp)
  have e4_22 : col 4 ≠ col 22 := hc (4, 22) (by simp)
  have e4_30 : col 4 ≠ col 30 := hc (4, 30) (by simp)
  have e5_11 : col 5 ≠ col 11 := hc (5, 11) (by simp)
  have e5_12 : col 5 ≠ col 12 := hc (5, 12) (by simp)
  have e5_16 : col 5 ≠ col 16 := hc (5, 16) (by simp)
  have e5_26 : col 5 ≠ col 26 := hc (5, 26) (by simp)
  have e5_29 : col 5 ≠ col 29 := hc (5, 29) (by simp)
  have e6_19 : col 6 ≠ col 19 := hc (6, 19) (by simp)
  have e6_21 : col 6 ≠ col 21 := hc (6, 21) (by simp)
  have e7_8 : col 7 ≠ col 8 := hc (7, 8) (by simp)
  have e7_11 : col 7 ≠ col 11 := hc (7, 11) (by simp)
  have e7_16 : col 7 ≠ col 16 := hc (7, 16) (by simp)
  have e7_19 : col 7 ≠ col 19 := hc (7, 19) (by simp)
  have e8_21 : col 8 ≠ col 21 := hc (8, 21) (by simp)
  have e8_27 : col 8 ≠ col 27 := hc (8, 27) (by simp)
  have e9_12 : col 9 ≠ col 12 := hc (9, 12) (by simp)
  have e9_26 : col 9 ≠ col 26 := hc (9, 26) (by simp)
  have e9_27 : col 9 ≠ col 27 := hc (9, 27) (by simp)
  have e10_15 : col 10 ≠ col 15 := hc (10, 15) (by simp)
  have e10_28 : col 10 ≠ col 28 := hc (10, 28) (by simp)
  have e11_14 : col 11 ≠ col 14 := hc (11, 14) (by simp)
  have e12_23 : col 12 ≠ col 23 := hc (12, 23) (by simp)
  have e13_17 : col 13 ≠ col 17 := hc (13, 17) (by simp)
  have e13_23 : col 13 ≠ col 23 := hc (13, 23) (by simp)
  have e13_24 : col 13 ≠ col 24 := hc (13, 24) (by simp)
  have e13_30 : col 13 ≠ col 30 := hc (13, 30) (by simp)
  have e14_19 : col 14 ≠ col 19 := hc (14, 19) (by simp)
  have e14_26 : col 14 ≠ col 26 := hc (14, 26) (by simp)
  have e15_17 : col 15 ≠ col 17 := hc (15, 17) (by simp)
  have e15_20 : col 15 ≠ col 20 := hc (15, 20) (by simp)
  have e15_23 : col 15 ≠ col 23 := hc (15, 23) (by simp)
  have e16_21 : col 16 ≠ col 21 := hc (16, 21) (by simp)
  have e18_20 : col 18 ≠ col 20 := hc (18, 20) (by simp)
  have e18_22 : col 18 ≠ col 22 := hc (18, 22) (by simp)
  have e19_27 : col 19 ≠ col 27 := hc (19, 27) (by simp)
  have e21_29 : col 21 ≠ col 29 := hc (21, 29) (by simp)
  have e22_24 : col 22 ≠ col 24 := hc (22, 24) (by simp)
  have e22_25 : col 22 ≠ col 25 := hc (22, 25) (by simp)
  have e23_27 : col 23 ≠ col 27 := hc (23, 27) (by simp)
  have e23_29 : col 23 ≠ col 29 := hc (23, 29) (by simp)
  have e25_28 : col 25 ≠ col 28 := hc (25, 28) (by simp)
  have e25_30 : col 25 ≠ col 30 := hc (25, 30) (by simp)
  rcases f3 (col 19) with h19 | h19 | h19
  · rcases f3 (col 7) with h7 | h7 | h7
    · exact e7_19 (h7.trans h19.symm)
    · rcases f3 (col 8) with h8 | h8 | h8
      · exact e0_8 (h0.trans h8.symm)
      · exact e7_8 (h7.trans h8.symm)
      · rcases f3 (col 21) with h21 | h21 | h21
        · rcases f3 (col 27) with h27 | h27 | h27
          · exact e19_27 (h19.trans h27.symm)
          · rcases f3 (col 9) with h9 | h9 | h9
            · exact e0_9 (h0.trans h9.symm)
            · exact e9_27 (h9.trans h27.symm)
            · rcases f3 (col 16) with h16 | h16 | h16
              · exact e16_21 (h16.trans h21.symm)
              · exact e7_16 (h7.trans h16.symm)
              · rcases f3 (col 5) with h5 | h5 | h5
                · rcases f3 (col 11) with h11 | h11 | h11
                  · exact e5_11 (h5.trans h11.symm)
                  · exact e7_11 (h7.trans h11.symm)
                  · rcases f3 (col 12) with h12 | h12 | h12
                    · exact e5_12 (h5.trans h12.symm)
                    · rcases f3 (col 14) with h14 | h14 | h14
                      · exact e0_14 (h0.trans h14.symm)
                      · rcases f3 (col 26) with h26 | h26 | h26
                        · exact e5_26 (h5.trans h26.symm)
                        · exact e14_26 (h14.trans h26.symm)
                        · exact e9_26 (h9.trans h26.symm)
                      · exact e11_14 (h11.trans h14.symm)
                    · exact e9_12 (h9.trans h12.symm)
                · rcases f3 (col 12) with h12 | h12 | h12
                  · rcases f3 (col 23) with h23 | h23 | h23
                    · exact e12_23 (h12.trans h23.symm)
                    · exact e23_27 (h23.trans h27.symm)
                    · rcases f3 (col 29) with h29 | h29 | h29
                      · exact e21_29 (h21.trans h29.symm)
                      · exact e5_29 (h5.trans h29.symm)
                      · exact e23_29 (h23.trans h29.symm)
                  · exact e5_12 (h5.trans h12.symm)
                  · exact e9_12 (h9.trans h12.symm)
                · exact e5_16 (h5.trans h16.symm)
          · exact e8_27 (h8.trans h27.symm)
        · exact e6_21 (h6.trans h21.symm)
        · exact e8_21 (h8.trans h21.symm)
    · rcases f3 (col 8) with h8 | h8 | h8
      · exact e0_8 (h0.trans h8.symm)
      · rcases f3 (col 27) with h27 | h27 | h27
        · exact e19_27 (h19.trans h27.symm)
        · exact e8_27 (h8.trans h27.symm)
        · rcases f3 (col 9) with h9 | h9 | h9
          · exact e0_9 (h0.trans h9.symm)
          · rcases f3 (col 23) with h23 | h23 | h23
            · rcases f3 (col 12) with h12 | h12 | h12
              · exact e12_23 (h12.trans h23.symm)
              · exact e9_12 (h9.trans h12.symm)
              · rcases f3 (col 5) with h5 | h5 | h5
                · rcases f3 (col 11) with h11 | h11 | h11
                  · exact e5_11 (h5.trans h11.symm)
                  · rcases f3 (col 14) with h14 | h14 | h14
                    · exact e0_14 (h0.trans h14.symm)
                    · exact e11_14 (h11.trans h14.symm)
                    · rcases f3 (col 26) with h26 | h26 | h26
                      · exact e5_26 (h5.trans h26.symm)
                      · exact e9_26 (h9.trans h26.symm)
                      · exact e14_26 (h14.trans h26.symm)
                  · exact e7_11 (h7.trans h11.symm)
                · rcases f3 (col 11) with h11 | h11 | h11
                  · rcases f3 (col 16) with h16 | h16 | h16
                    · rcases f3 (col 21) with h21 | h21 | h21
                      · exact e16_21 (h16.trans h21.symm)
                      · exact e6_21 (h6.trans h21.symm)
                      · rcases f3 (col 29) with h29 | h29 | h29
                        · exact e23_29 (h23.trans h29.symm)
                        · exact e5_29 (h5.trans h29.symm)
                        · exact e21_29 (h21.trans h29.symm)
                    · exact e5_16 (h5.trans h16.symm)
                    · exact e7_16 (h7.trans h16.symm)
                  · exact e5_11 (h5.trans h11.symm)
                  · exact e7_11 (h7.trans h11.symm)
                · exact e5_12 (h5.trans h12.symm)
            · rcases f3 (col 15) with h15 | h15 | h15
              · rcases f3 (col 3) with h3 | h3 | h3
                · rcases f3 (col 13) with h13 | h13 | h13
                  · rcases f3 (col 25) with h25 | h25 | h25
                    · exact e3_25 (h3.trans h25.symm)
                    · rcases f3 (col 30) with h30 | h30 | h30
                      · exact e13_30 (h13.trans h30.symm)
                      · exact e25_30 (h25.trans h30.symm)
                      · rcases f3 (col 2) with h2 | h2 | h2
                        · rcases f3 (col 28) with h28 | h28 | h28
                          · exact e2_28 (h2.trans h28.symm)
                          · exact e25_28 (h25.trans h28.symm)
                          · rcases f3 (col 1) with h1 | h1 | h1
                            · exact e1_15 (h1.trans h15.symm)
                            · rcases f3 (col 18) with h18 | h18 | h18
                              · exact e2_18 (h2.trans h18.symm)
                              · exact e1_18 (h1.trans h18.symm)
                              · rcases f3 (col 22) with h22 | h22 | h22
                                · rcases f3 (col 4) with h4 | h4 | h4
                                  · exact e4_22 (h4.trans h22.symm)
                                  · rcases f3 (col 20) with h20 | h20 | h20
                                    · exact e15_20 (h15.trans h20.symm)
                                    · exact e4_20 (h4.trans h20.symm)
                                    · exact e18_20 (h18.trans h20.symm)
                                  · exact e4_30 (h4.trans h30.symm)
                                · exact e22_25 (h22.trans h25.symm)
                                · exact e18_22 (h18.trans h22.symm)
                            · exact e1_28 (h1.trans h28.symm)
                        · rcases f3 (col 24) with h24 | h24 | h24
                          · exact e3_24 (h3.trans h24.symm)
                          · exact e2_24 (h2.trans h24.symm)
                          · rcases f3 (col 22) with h22 | h22 | h22
                            · rcases f3 (col 4) with h4 | h4 | h4
                              · exact e4_22 (h4.trans h22.symm)
                              · rcases f3 (col 18) with h18 | h18 | h18
                                · exact e18_22 (h18.trans h22.symm)
                                · exact e2_18 (h2.trans h18.symm)
                                · rcases f3 (col 20) with h20 | h20 | h20
                                  · exact e15_20 (h15.trans h20.symm)
                                  · exact e4_20 (h4.trans h20.symm)
                                  · exact e18_20 (h18.trans h20.symm)
                              · exact e4_30 (h4.trans h30.symm)
                            · exact e22_25 (h22.trans h25.symm)
                            · exact e22_24 (h22.trans h24.symm)
                        · exact e2_30 (h2.trans h30.symm)
                    · rcases f3 (col 30) with h30 | h30 | h30
                      · exact e13_30 (h13.trans h30.symm)
                      · rcases f3 (col 2) with h2 | h2 | h2
                        · rcases f3 (col 28) with h28 | h28 | h28
                          · exact e2_28 (h2.trans h28.symm)
                          · rcases f3 (col 1) with h1 | h1 | h1
                            · exact e1_15 (h1.trans h15.symm)
                            · exact e1_28 (h1.trans h28.symm)
                            · rcases f3 (col 18) with h18 | h18 | h18
                              · exact e2_18 (h2.trans h18.symm)
                              · rcases f3 (col 22) with h22 | h22 | h22
                                · rcases f3 (col 4) with h4 | h4 | h4
                                  · exact e4_22 (h4.trans h22.symm)
                                  · exact e4_30 (h4.trans h30.symm)
                                  · rcases f3 (col 20) with h20 | h20 | h20
                                    · exact e15_20 (h15.trans h20.symm)
                                    · exact e18_20 (h18.trans h20.symm)
                                    · exact e4_20 (h4.trans h20.symm)
                                · exact e18_22 (h18.trans h22.symm)
                                · exact e22_25 (h22.trans h25.symm)
                              · exact e1_18 (h1.trans h18.symm)
                          · exact e25_28 (h25.trans h28.symm)
                        · exact e2_30 (h2.trans h30.symm)
                        · rcases f3 (col 24) with h24 | h24 | h24
                          · exact e3_24 (h3.trans h24.symm)
                          · rcases f3 (col 22) with h22 | h22 | h22
                            · rcases f3 (col 4) with h4 | h4 | h4
                              · exact e4_22 (h4.trans h22.symm)
                              · exact e4_30 (h4.trans h30.symm)
                              · rcases f3 (col 18) with h18 | h18 | h18
                                · exact e18_22 (h18.trans h22.symm)
                                · rcases f3 (col 20) with h20 | h20 | h20
                                  · exact e15_20 (h15.trans h20.symm)
                                  · exact e18_20 (h18.trans h20.symm)
                                  · exact e4_20 (h4.trans h20.symm)
                                · exact e2_18 (h2.trans h18.symm)
                            · exact e22_24 (h22.trans h24.symm)
                            · exact e22_25 (h22.trans h25.symm)
                          · exact e2_24 (h2.trans h24.symm)
                      · exact e25_30 (h25.trans h30.symm)
                  · exact e13_23 (h13.trans h23.symm)
                  · rcases f3 (col 24) with h24 | h24 | h24
                    · exact e3_24 (h3.trans h24.symm)
                    · rcases f3 (col 17) with h17 | h17 | h17
                      · exact e15_17 (h15.trans h17.symm)
                      · rcases f3 (col 2) with h2 | h2 | h2
                        · rcases f3 (col 30) with h30 | h30 | h30
                          · exact e2_30 (h2.trans h30.symm)
                          · rcases f3 (col 25) with h25 | h25 | h25
                            · exact e3_25 (h3.trans h25.symm)
                            · exact e25_30 (h25.trans h30.symm)
                            · rcases f3 (col 22) with h22 | h22 | h22
                              · rcases f3 (col 28) with h28 | h28 | h28
                                · exact e2_28 (h2.trans h28.symm)
                                · rcases f3 (col 1) with h1 | h1 | h1
                                  · exact e1_15 (h1.trans h15.symm)
                                  · exact e1_28 (h1.trans h28.symm)
                                  · rcases f3 (col 4) with h4 | h4 | h4
                                    · exact e4_22 (h4.trans h22.symm)
                                    · exact e4_17 (h4.trans h17.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e2_18 (h2.trans h18.symm)
                                      · rcases f3 (col 20) with h20 | h20 | h20
                                        · exact e15_20 (h15.trans h20.symm)
                                        · exact e18_20 (h18.trans h20.symm)
                                        · exact e4_20 (h4.trans h20.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                · exact e25_28 (h25.trans h28.symm)
                              · exact e22_24 (h22.trans h24.symm)
                              · exact e22_25 (h22.trans h25.symm)
                          · exact e13_30 (h13.trans h30.symm)
                        · exact e2_24 (h2.trans h24.symm)
                        · rcases f3 (col 4) with h4 | h4 | h4
                          · rcases f3 (col 22) with h22 | h22 | h22
                            · exact e4_22 (h4.trans h22.symm)
                            · exact e22_24 (h22.trans h24.symm)
                            · rcases f3 (col 25) with h25 | h25 | h25
                              · exact e3_25 (h3.trans h25.symm)
                              · rcases f3 (col 30) with h30 | h30 | h30
                                · exact e4_30 (h4.trans h30.symm)
                                · exact e25_30 (h25.trans h30.symm)
                                · exact e2_30 (h2.trans h30.symm)
                              · exact e22_25 (h22.trans h25.symm)
                          · exact e4_17 (h4.trans h17.symm)
                          · rcases f3 (col 22) with h22 | h22 | h22
                            · rcases f3 (col 18) with h18 | h18 | h18
                              · exact e18_22 (h18.trans h22.symm)
                              · rcases f3 (col 20) with h20 | h20 | h20
                                · exact e15_20 (h15.trans h20.symm)
                                · exact e18_20 (h18.trans h20.symm)
                                · exact e4_20 (h4.trans h20.symm)
                              · exact e2_18 (h2.trans h18.symm)
                            · exact e22_24 (h22.trans h24.symm)
                            · exact e4_22 (h4.trans h22.symm)
                      · exact e13_17 (h13.trans h17.symm)
                    · exact e13_24 (h13.trans h24.symm)
                · exact e3_6 (h3.trans h6.symm)
                · rcases f3 (col 10) with h10 | h10 | h10
                  · exact e10_15 (h10.trans h15.symm)
                  · rcases f3 (col 13) with h13 | h13 | h13
                    · rcases f3 (col 24) with h24 | h24 | h24
                      · exact e13_24 (h13.trans h24.symm)
                      · rcases f3 (col 2) with h2 | h2 | h2
                        · rcases f3 (col 28) with h28 | h28 | h28
                          · exact e2_28 (h2.trans h28.symm)
                          · exact e10_28 (h10.trans h28.symm)
                          · rcases f3 (col 1) with h1 | h1 | h1
                            · exact e1_15 (h1.trans h15.symm)
                            · rcases f3 (col 18) with h18 | h18 | h18
                              · exact e2_18 (h2.trans h18.symm)
                              · exact e1_18 (h1.trans h18.symm)
                              · rcases f3 (col 22) with h22 | h22 | h22
                                · rcases f3 (col 20) with h20 | h20 | h20
                                  · exact e15_20 (h15.trans h20.symm)
                                  · rcases f3 (col 4) with h4 | h4 | h4
                                    · exact e4_22 (h4.trans h22.symm)
                                    · exact e4_20 (h4.trans h20.symm)
                                    · rcases f3 (col 25) with h25 | h25 | h25
                                      · exact e22_25 (h22.trans h25.symm)
                                      · rcases f3 (col 30) with h30 | h30 | h30
                                        · exact e2_30 (h2.trans h30.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e4_30 (h4.trans h30.symm)
                                      · exact e3_25 (h3.trans h25.symm)
                                  · exact e18_20 (h18.trans h20.symm)
                                · exact e22_24 (h22.trans h24.symm)
                                · exact e18_22 (h18.trans h22.symm)
                            · exact e1_28 (h1.trans h28.symm)
                        · exact e2_24 (h2.trans h24.symm)
                        · rcases f3 (col 28) with h28 | h28 | h28
                          · rcases f3 (col 25) with h25 | h25 | h25
                            · exact e25_28 (h25.trans h28.symm)
                            · rcases f3 (col 30) with h30 | h30 | h30
                              · exact e13_30 (h13.trans h30.symm)
                              · exact e25_30 (h25.trans h30.symm)
                              · exact e2_30 (h2.trans h30.symm)
                            · exact e3_25 (h3.trans h25.symm)
                          · exact e10_28 (h10.trans h28.symm)
                          · exact e2_28 (h2.trans h28.symm)
                      · exact e3_24 (h3.trans h24.symm)
                    · exact e13_23 (h13.trans h23.symm)
                    · rcases f3 (col 17) with h17 | h17 | h17
                      · exact e15_17 (h15.trans h17.symm)
                      · rcases f3 (col 4) with h4 | h4 | h4
                        · rcases f3 (col 30) with h30 | h30 | h30
                          · exact e4_30 (h4.trans h30.symm)
                          · rcases f3 (col 25) with h25 | h25 | h25
                            · rcases f3 (col 28) with h28 | h28 | h28
                              · exact e25_28 (h25.trans h28.symm)
                              · exact e10_28 (h10.trans h28.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 1) with h1 | h1 | h1
                                  · exact e1_15 (h1.trans h15.symm)
                                  · rcases f3 (col 18) with h18 | h18 | h18
                                    · exact e2_18 (h2.trans h18.symm)
                                    · exact e1_18 (h1.trans h18.symm)
                                    · rcases f3 (col 22) with h22 | h22 | h22
                                      · exact e4_22 (h4.trans h22.symm)
                                      · rcases f3 (col 24) with h24 | h24 | h24
                                        · exact e2_24 (h2.trans h24.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · exact e3_24 (h3.trans h24.symm)
                                      · exact e18_22 (h18.trans h22.symm)
                                  · exact e1_28 (h1.trans h28.symm)
                                · exact e2_30 (h2.trans h30.symm)
                                · exact e2_28 (h2.trans h28.symm)
                            · exact e25_30 (h25.trans h30.symm)
                            · exact e3_25 (h3.trans h25.symm)
                          · exact e13_30 (h13.trans h30.symm)
                        · exact e4_17 (h4.trans h17.symm)
                        · rcases f3 (col 20) with h20 | h20 | h20
                          · exact e15_20 (h15.trans h20.symm)
                          · rcases f3 (col 18) with h18 | h18 | h18
                            · rcases f3 (col 22) with h22 | h22 | h22
                              · exact e18_22 (h18.trans h22.symm)
                              · rcases f3 (col 25) with h25 | h25 | h25
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e25_28 (h25.trans h28.symm)
                                  · exact e10_28 (h10.trans h28.symm)
                                  · rcases f3 (col 2) with h2 | h2 | h2
                                    · exact e2_18 (h2.trans h18.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e25_30 (h25.trans h30.symm)
                                      · exact e2_30 (h2.trans h30.symm)
                                      · exact e4_30 (h4.trans h30.symm)
                                    · exact e2_28 (h2.trans h28.symm)
                                · exact e22_25 (h22.trans h25.symm)
                                · exact e3_25 (h3.trans h25.symm)
                              · exact e4_22 (h4.trans h22.symm)
                            · exact e18_20 (h18.trans h20.symm)
                            · rcases f3 (col 1) with h1 | h1 | h1
                              · exact e1_15 (h1.trans h15.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e2_24 (h2.trans h24.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · rcases f3 (col 25) with h25 | h25 | h25
                                      · exact e22_25 (h22.trans h25.symm)
                                      · rcases f3 (col 30) with h30 | h30 | h30
                                        · exact e2_30 (h2.trans h30.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e4_30 (h4.trans h30.symm)
                                      · exact e3_25 (h3.trans h25.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · exact e4_22 (h4.trans h22.symm)
                                  · exact e3_24 (h3.trans h24.symm)
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e22_24 (h22.trans h24.symm)
                                    · rcases f3 (col 25) with h25 | h25 | h25
                                      · rcases f3 (col 30) with h30 | h30 | h30
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                        · exact e4_30 (h4.trans h30.symm)
                                      · exact e22_25 (h22.trans h25.symm)
                                      · exact e3_25 (h3.trans h25.symm)
                                    · exact e4_22 (h4.trans h22.symm)
                                  · exact e2_24 (h2.trans h24.symm)
                                  · exact e3_24 (h3.trans h24.symm)
                                · exact e2_18 (h2.trans h18.symm)
                              · exact e1_18 (h1.trans h18.symm)
                          · exact e4_20 (h4.trans h20.symm)
                      · exact e13_17 (h13.trans h17.symm)
                  · exact e3_10 (h3.trans h10.symm)
              · exact e15_23 (h15.trans h23.symm)
              · rcases f3 (col 3) with h3 | h3 | h3
                · rcases f3 (col 10) with h10 | h10 | h10
                  · exact e3_10 (h3.trans h10.symm)
                  · rcases f3 (col 13) with h13 | h13 | h13
                    · rcases f3 (col 17) with h17 | h17 | h17
                      · exact e13_17 (h13.trans h17.symm)
                      · rcases f3 (col 4) with h4 | h4 | h4
                        · rcases f3 (col 20) with h20 | h20 | h20
                          · exact e4_20 (h4.trans h20.symm)
                          · rcases f3 (col 18) with h18 | h18 | h18
                            · rcases f3 (col 1) with h1 | h1 | h1
                              · exact e1_18 (h1.trans h18.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · exact e2_18 (h2.trans h18.symm)
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e3_24 (h3.trans h24.symm)
                                  · exact e2_24 (h2.trans h24.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e4_22 (h4.trans h22.symm)
                                    · rcases f3 (col 25) with h25 | h25 | h25
                                      · exact e3_25 (h3.trans h25.symm)
                                      · exact e22_25 (h22.trans h25.symm)
                                      · rcases f3 (col 30) with h30 | h30 | h30
                                        · exact e4_30 (h4.trans h30.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e3_24 (h3.trans h24.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e4_22 (h4.trans h22.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · rcases f3 (col 25) with h25 | h25 | h25
                                      · exact e3_25 (h3.trans h25.symm)
                                      · rcases f3 (col 30) with h30 | h30 | h30
                                        · exact e4_30 (h4.trans h30.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                      · exact e22_25 (h22.trans h25.symm)
                                  · exact e2_24 (h2.trans h24.symm)
                              · exact e1_15 (h1.trans h15.symm)
                            · exact e18_20 (h18.trans h20.symm)
                            · rcases f3 (col 22) with h22 | h22 | h22
                              · exact e4_22 (h4.trans h22.symm)
                              · rcases f3 (col 25) with h25 | h25 | h25
                                · exact e3_25 (h3.trans h25.symm)
                                · exact e22_25 (h22.trans h25.symm)
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · rcases f3 (col 2) with h2 | h2 | h2
                                    · exact e2_28 (h2.trans h28.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e4_30 (h4.trans h30.symm)
                                      · exact e2_30 (h2.trans h30.symm)
                                      · exact e25_30 (h25.trans h30.symm)
                                    · exact e2_18 (h2.trans h18.symm)
                                  · exact e10_28 (h10.trans h28.symm)
                                  · exact e25_28 (h25.trans h28.symm)
                              · exact e18_22 (h18.trans h22.symm)
                          · exact e15_20 (h15.trans h20.symm)
                        · exact e4_17 (h4.trans h17.symm)
                        · rcases f3 (col 30) with h30 | h30 | h30
                          · exact e13_30 (h13.trans h30.symm)
                          · rcases f3 (col 25) with h25 | h25 | h25
                            · exact e3_25 (h3.trans h25.symm)
                            · exact e25_30 (h25.trans h30.symm)
                            · rcases f3 (col 28) with h28 | h28 | h28
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · exact e2_28 (h2.trans h28.symm)
                                · exact e2_30 (h2.trans h30.symm)
                                · rcases f3 (col 1) with h1 | h1 | h1
                                  · exact e1_28 (h1.trans h28.symm)
                                  · rcases f3 (col 18) with h18 | h18 | h18
                                    · rcases f3 (col 22) with h22 | h22 | h22
                                      · exact e18_22 (h18.trans h22.symm)
                                      · rcases f3 (col 24) with h24 | h24 | h24
                                        · exact e3_24 (h3.trans h24.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · exact e2_24 (h2.trans h24.symm)
                                      · exact e4_22 (h4.trans h22.symm)
                                    · exact e1_18 (h1.trans h18.symm)
                                    · exact e2_18 (h2.trans h18.symm)
                                  · exact e1_15 (h1.trans h15.symm)
                              · exact e10_28 (h10.trans h28.symm)
                              · exact e25_28 (h25.trans h28.symm)
                          · exact e4_30 (h4.trans h30.symm)
                      · exact e15_17 (h15.trans h17.symm)
                    · exact e13_23 (h13.trans h23.symm)
                    · rcases f3 (col 24) with h24 | h24 | h24
                      · exact e3_24 (h3.trans h24.symm)
                      · rcases f3 (col 2) with h2 | h2 | h2
                        · rcases f3 (col 28) with h28 | h28 | h28
                          · exact e2_28 (h2.trans h28.symm)
                          · exact e10_28 (h10.trans h28.symm)
                          · rcases f3 (col 25) with h25 | h25 | h25
                            · exact e3_25 (h3.trans h25.symm)
                            · rcases f3 (col 30) with h30 | h30 | h30
                              · exact e2_30 (h2.trans h30.symm)
                              · exact e25_30 (h25.trans h30.symm)
                              · exact e13_30 (h13.trans h30.symm)
                            · exact e25_28 (h25.trans h28.symm)
                        · exact e2_24 (h2.trans h24.symm)
                        · rcases f3 (col 28) with h28 | h28 | h28
                          · rcases f3 (col 1) with h1 | h1 | h1
                            · exact e1_28 (h1.trans h28.symm)
                            · rcases f3 (col 18) with h18 | h18 | h18
                              · rcases f3 (col 22) with h22 | h22 | h22
                                · exact e18_22 (h18.trans h22.symm)
                                · exact e22_24 (h22.trans h24.symm)
                                · rcases f3 (col 20) with h20 | h20 | h20
                                  · exact e18_20 (h18.trans h20.symm)
                                  · rcases f3 (col 4) with h4 | h4 | h4
                                    · rcases f3 (col 25) with h25 | h25 | h25
                                      · exact e3_25 (h3.trans h25.symm)
                                      · rcases f3 (col 30) with h30 | h30 | h30
                                        · exact e4_30 (h4.trans h30.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                      · exact e22_25 (h22.trans h25.symm)
                                    · exact e4_20 (h4.trans h20.symm)
                                    · exact e4_22 (h4.trans h22.symm)
                                  · exact e15_20 (h15.trans h20.symm)
                              · exact e1_18 (h1.trans h18.symm)
                              · exact e2_18 (h2.trans h18.symm)
                            · exact e1_15 (h1.trans h15.symm)
                          · exact e10_28 (h10.trans h28.symm)
                          · exact e2_28 (h2.trans h28.symm)
                      · exact e13_24 (h13.trans h24.symm)
                  · exact e10_15 (h10.trans h15.symm)
                · exact e3_6 (h3.trans h6.symm)
                · rcases f3 (col 13) with h13 | h13 | h13
                  · rcases f3 (col 24) with h24 | h24 | h24
                    · exact e13_24 (h13.trans h24.symm)
                    · rcases f3 (col 17) with h17 | h17 | h17
                      · exact e13_17 (h13.trans h17.symm)
                      · rcases f3 (col 2) with h2 | h2 | h2
                        · rcases f3 (col 4) with h4 | h4 | h4
                          · rcases f3 (col 22) with h22 | h22 | h22
                            · exact e4_22 (h4.trans h22.symm)
                            · exact e22_24 (h22.trans h24.symm)
                            · rcases f3 (col 18) with h18 | h18 | h18
                              · exact e2_18 (h2.trans h18.symm)
                              · rcases f3 (col 20) with h20 | h20 | h20
                                · exact e4_20 (h4.trans h20.symm)
                                · exact e18_20 (h18.trans h20.symm)
                                · exact e15_20 (h15.trans h20.symm)
                              · exact e18_22 (h18.trans h22.symm)
                          · exact e4_17 (h4.trans h17.symm)
                          · rcases f3 (col 22) with h22 | h22 | h22
                            · rcases f3 (col 25) with h25 | h25 | h25
                              · exact e22_25 (h22.trans h25.symm)
                              · rcases f3 (col 30) with h30 | h30 | h30
                                · exact e2_30 (h2.trans h30.symm)
                                · exact e25_30 (h25.trans h30.symm)
                                · exact e4_30 (h4.trans h30.symm)
                              · exact e3_25 (h3.trans h25.symm)
                            · exact e22_24 (h22.trans h24.symm)
                            · exact e4_22 (h4.trans h22.symm)
                        · exact e2_24 (h2.trans h24.symm)
                        · rcases f3 (col 30) with h30 | h30 | h30
                          · exact e13_30 (h13.trans h30.symm)
                          · rcases f3 (col 25) with h25 | h25 | h25
                            · rcases f3 (col 22) with h22 | h22 | h22
                              · exact e22_25 (h22.trans h25.symm)
                              · exact e22_24 (h22.trans h24.symm)
                              · rcases f3 (col 28) with h28 | h28 | h28
                                · exact e25_28 (h25.trans h28.symm)
                                · rcases f3 (col 1) with h1 | h1 | h1
                                  · rcases f3 (col 4) with h4 | h4 | h4
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e1_18 (h1.trans h18.symm)
                                      · rcases f3 (col 20) with h20 | h20 | h20
                                        · exact e4_20 (h4.trans h20.symm)
                                        · exact e18_20 (h18.trans h20.symm)
                                        · exact e15_20 (h15.trans h20.symm)
                                      · exact e2_18 (h2.trans h18.symm)
                                    · exact e4_17 (h4.trans h17.symm)
                                    · exact e4_22 (h4.trans h22.symm)
                                  · exact e1_28 (h1.trans h28.symm)
                                  · exact e1_15 (h1.trans h15.symm)
                                · exact e2_28 (h2.trans h28.symm)
                            · exact e25_30 (h25.trans h30.symm)
                            · exact e3_25 (h3.trans h25.symm)
                          · exact e2_30 (h2.trans h30.symm)
                      · exact e15_17 (h15.trans h17.symm)
                    · exact e3_24 (h3.trans h24.symm)
                  · exact e13_23 (h13.trans h23.symm)
                  · rcases f3 (col 25) with h25 | h25 | h25
                    · rcases f3 (col 30) with h30 | h30 | h30
                      · exact e25_30 (h25.trans h30.symm)
                      · rcases f3 (col 2) with h2 | h2 | h2
                        · rcases f3 (col 24) with h24 | h24 | h24
                          · exact e2_24 (h2.trans h24.symm)
                          · rcases f3 (col 22) with h22 | h22 | h22
                            · exact e22_25 (h22.trans h25.symm)
                            · exact e22_24 (h22.trans h24.symm)
                            · rcases f3 (col 4) with h4 | h4 | h4
                              · rcases f3 (col 18) with h18 | h18 | h18
                                · exact e2_18 (h2.trans h18.symm)
                                · rcases f3 (col 20) with h20 | h20 | h20
                                  · exact e4_20 (h4.trans h20.symm)
                                  · exact e18_20 (h18.trans h20.symm)
                                  · exact e15_20 (h15.trans h20.symm)
                                · exact e18_22 (h18.trans h22.symm)
                              · exact e4_30 (h4.trans h30.symm)
                              · exact e4_22 (h4.trans h22.symm)
                          · exact e3_24 (h3.trans h24.symm)
                        · exact e2_30 (h2.trans h30.symm)
                        · rcases f3 (col 28) with h28 | h28 | h28
                          · exact e25_28 (h25.trans h28.symm)
                          · rcases f3 (col 1) with h1 | h1 | h1
                            · rcases f3 (col 18) with h18 | h18 | h18
                              · exact e1_18 (h1.trans h18.symm)
                              · rcases f3 (col 22) with h22 | h22 | h22
                                · exact e22_25 (h22.trans h25.symm)
                                · exact e18_22 (h18.trans h22.symm)
                                · rcases f3 (col 4) with h4 | h4 | h4
                                  · rcases f3 (col 20) with h20 | h20 | h20
                                    · exact e4_20 (h4.trans h20.symm)
                                    · exact e18_20 (h18.trans h20.symm)
                                    · exact e15_20 (h15.trans h20.symm)
                                  · exact e4_30 (h4.trans h30.symm)
                                  · exact e4_22 (h4.trans h22.symm)
                              · exact e2_18 (h2.trans h18.symm)
                            · exact e1_28 (h1.trans h28.symm)
                            · exact e1_15 (h1.trans h15.symm)
                          · exact e2_28 (h2.trans h28.symm)
                      · exact e13_30 (h13.trans h30.symm)
                    · rcases f3 (col 30) with h30 | h30 | h30
                      · rcases f3 (col 2) with h2 | h2 | h2
                        · exact e2_30 (h2.trans h30.symm)
                        · rcases f3 (col 24) with h24 | h24 | h24
                          · rcases f3 (col 22) with h22 | h22 | h22
                            · exact e22_24 (h22.trans h24.symm)
                            · exact e22_25 (h22.trans h25.symm)
                            · rcases f3 (col 4) with h4 | h4 | h4
                              · exact e4_30 (h4.trans h30.symm)
                              · rcases f3 (col 18) with h18 | h18 | h18
                                · rcases f3 (col 20) with h20 | h20 | h20
                                  · exact e18_20 (h18.trans h20.symm)
                                  · exact e4_20 (h4.trans h20.symm)
                                  · exact e15_20 (h15.trans h20.symm)
                                · exact e2_18 (h2.trans h18.symm)
                                · exact e18_22 (h18.trans h22.symm)
                              · exact e4_22 (h4.trans h22.symm)
                          · exact e2_24 (h2.trans h24.symm)
                          · exact e3_24 (h3.trans h24.symm)
                        · rcases f3 (col 28) with h28 | h28 | h28
                          · rcases f3 (col 1) with h1 | h1 | h1
                            · exact e1_28 (h1.trans h28.symm)
                            · rcases f3 (col 18) with h18 | h18 | h18
                              · rcases f3 (col 22) with h22 | h22 | h22
                                · exact e18_22 (h18.trans h22.symm)
                                · exact e22_25 (h22.trans h25.symm)
                                · rcases f3 (col 4) with h4 | h4 | h4
                                  · exact e4_30 (h4.trans h30.symm)
                                  · rcases f3 (col 20) with h20 | h20 | h20
                                    · exact e18_20 (h18.trans h20.symm)
                                    · exact e4_20 (h4.trans h20.symm)
                                    · exact e15_20 (h15.trans h20.symm)
                                  · exact e4_22 (h4.trans h22.symm)
                              · exact e1_18 (h1.trans h18.symm)
                              · exact e2_18 (h2.trans h18.symm)
                            · exact e1_15 (h1.trans h15.symm)
                          · exact e25_28 (h25.trans h28.symm)
                          · exact e2_28 (h2.trans h28.symm)
                      · exact e25_30 (h25.trans h30.symm)
                      · exact e13_30 (h13.trans h30.symm)
                    · exact e3_25 (h3.trans h25.symm)
            · exact e23_27 (h23.trans h27.symm)
          · exact e9_27 (h9.trans h27.symm)
      · exact e7_8 (h7.trans h8.symm)
  · exact e6_19 (h6.trans h19.symm)
  · rcases f3 (col 7) with h7 | h7 | h7
    · rcases f3 (col 14) with h14 | h14 | h14
      · exact e0_14 (h0.trans h14.symm)
      · rcases f3 (col 11) with h11 | h11 | h11
        · exact e7_11 (h7.trans h11.symm)
        · exact e11_14 (h11.trans h14.symm)
        · rcases f3 (col 5) with h5 | h5 | h5
          · rcases f3 (col 26) with h26 | h26 | h26
            · exact e5_26 (h5.trans h26.symm)
            · exact e14_26 (h14.trans h26.symm)
            · rcases f3 (col 9) with h9 | h9 | h9
              · exact e0_9 (h0.trans h9.symm)
              · rcases f3 (col 27) with h27 | h27 | h27
                · rcases f3 (col 12) with h12 | h12 | h12
                  · exact e5_12 (h5.trans h12.symm)
                  · exact e9_12 (h9.trans h12.symm)
                  · rcases f3 (col 23) with h23 | h23 | h23
                    · exact e23_27 (h23.trans h27.symm)
                    · rcases f3 (col 29) with h29 | h29 | h29
                      · exact e5_29 (h5.trans h29.symm)
                      · exact e23_29 (h23.trans h29.symm)
                      · rcases f3 (col 21) with h21 | h21 | h21
                        · rcases f3 (col 15) with h15 | h15 | h15
                          · rcases f3 (col 3) with h3 | h3 | h3
                            · rcases f3 (col 13) with h13 | h13 | h13
                              · rcases f3 (col 25) with h25 | h25 | h25
                                · exact e3_25 (h3.trans h25.symm)
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e13_30 (h13.trans h30.symm)
                                  · exact e25_30 (h25.trans h30.symm)
                                  · rcases f3 (col 2) with h2 | h2 | h2
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · exact e2_28 (h2.trans h28.symm)
                                      · exact e25_28 (h25.trans h28.symm)
                                      · rcases f3 (col 1) with h1 | h1 | h1
                                        · exact e1_15 (h1.trans h15.symm)
                                        · rcases f3 (col 18) with h18 | h18 | h18
                                          · exact e2_18 (h2.trans h18.symm)
                                          · exact e1_18 (h1.trans h18.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · rcases f3 (col 4) with h4 | h4 | h4
                                              · exact e4_22 (h4.trans h22.symm)
                                              · rcases f3 (col 20) with h20 | h20 | h20
                                                · exact e15_20 (h15.trans h20.symm)
                                                · exact e4_20 (h4.trans h20.symm)
                                                · exact e18_20 (h18.trans h20.symm)
                                              · exact e4_30 (h4.trans h30.symm)
                                            · exact e22_25 (h22.trans h25.symm)
                                            · exact e18_22 (h18.trans h22.symm)
                                        · exact e1_28 (h1.trans h28.symm)
                                    · rcases f3 (col 24) with h24 | h24 | h24
                                      · exact e3_24 (h3.trans h24.symm)
                                      · exact e2_24 (h2.trans h24.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · exact e4_22 (h4.trans h22.symm)
                                          · rcases f3 (col 18) with h18 | h18 | h18
                                            · exact e18_22 (h18.trans h22.symm)
                                            · exact e2_18 (h2.trans h18.symm)
                                            · rcases f3 (col 20) with h20 | h20 | h20
                                              · exact e15_20 (h15.trans h20.symm)
                                              · exact e4_20 (h4.trans h20.symm)
                                              · exact e18_20 (h18.trans h20.symm)
                                          · exact e4_30 (h4.trans h30.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                    · exact e2_30 (h2.trans h30.symm)
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e13_30 (h13.trans h30.symm)
                                  · rcases f3 (col 2) with h2 | h2 | h2
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · exact e2_28 (h2.trans h28.symm)
                                      · rcases f3 (col 1) with h1 | h1 | h1
                                        · exact e1_15 (h1.trans h15.symm)
                                        · exact e1_28 (h1.trans h28.symm)
                                        · rcases f3 (col 18) with h18 | h18 | h18
                                          · exact e2_18 (h2.trans h18.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · rcases f3 (col 4) with h4 | h4 | h4
                                              · exact e4_22 (h4.trans h22.symm)
                                              · exact e4_30 (h4.trans h30.symm)
                                              · rcases f3 (col 20) with h20 | h20 | h20
                                                · exact e15_20 (h15.trans h20.symm)
                                                · exact e18_20 (h18.trans h20.symm)
                                                · exact e4_20 (h4.trans h20.symm)
                                            · exact e18_22 (h18.trans h22.symm)
                                            · exact e22_25 (h22.trans h25.symm)
                                          · exact e1_18 (h1.trans h18.symm)
                                      · exact e25_28 (h25.trans h28.symm)
                                    · exact e2_30 (h2.trans h30.symm)
                                    · rcases f3 (col 24) with h24 | h24 | h24
                                      · exact e3_24 (h3.trans h24.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · exact e4_22 (h4.trans h22.symm)
                                          · exact e4_30 (h4.trans h30.symm)
                                          · rcases f3 (col 18) with h18 | h18 | h18
                                            · exact e18_22 (h18.trans h22.symm)
                                            · rcases f3 (col 20) with h20 | h20 | h20
                                              · exact e15_20 (h15.trans h20.symm)
                                              · exact e18_20 (h18.trans h20.symm)
                                              · exact e4_20 (h4.trans h20.symm)
                                            · exact e2_18 (h2.trans h18.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                      · exact e2_24 (h2.trans h24.symm)
                                  · exact e25_30 (h25.trans h30.symm)
                              · exact e13_23 (h13.trans h23.symm)
                              · rcases f3 (col 24) with h24 | h24 | h24
                                · exact e3_24 (h3.trans h24.symm)
                                · rcases f3 (col 17) with h17 | h17 | h17
                                  · exact e15_17 (h15.trans h17.symm)
                                  · rcases f3 (col 2) with h2 | h2 | h2
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e2_30 (h2.trans h30.symm)
                                      · rcases f3 (col 25) with h25 | h25 | h25
                                        · exact e3_25 (h3.trans h25.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · rcases f3 (col 22) with h22 | h22 | h22
                                          · rcases f3 (col 28) with h28 | h28 | h28
                                            · exact e2_28 (h2.trans h28.symm)
                                            · rcases f3 (col 1) with h1 | h1 | h1
                                              · exact e1_15 (h1.trans h15.symm)
                                              · exact e1_28 (h1.trans h28.symm)
                                              · rcases f3 (col 4) with h4 | h4 | h4
                                                · exact e4_22 (h4.trans h22.symm)
                                                · exact e4_17 (h4.trans h17.symm)
                                                · rcases f3 (col 18) with h18 | h18 | h18
                                                  · exact e2_18 (h2.trans h18.symm)
                                                  · rcases f3 (col 20) with h20 | h20 | h20
                                                    · exact e15_20 (h15.trans h20.symm)
                                                    · exact e18_20 (h18.trans h20.symm)
                                                    · exact e4_20 (h4.trans h20.symm)
                                                  · exact e1_18 (h1.trans h18.symm)
                                            · exact e25_28 (h25.trans h28.symm)
                                          · exact e22_24 (h22.trans h24.symm)
                                          · exact e22_25 (h22.trans h25.symm)
                                      · exact e13_30 (h13.trans h30.symm)
                                    · exact e2_24 (h2.trans h24.symm)
                                    · rcases f3 (col 4) with h4 | h4 | h4
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · exact e4_22 (h4.trans h22.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · rcases f3 (col 25) with h25 | h25 | h25
                                          · exact e3_25 (h3.trans h25.symm)
                                          · rcases f3 (col 30) with h30 | h30 | h30
                                            · exact e4_30 (h4.trans h30.symm)
                                            · exact e25_30 (h25.trans h30.symm)
                                            · exact e2_30 (h2.trans h30.symm)
                                          · exact e22_25 (h22.trans h25.symm)
                                      · exact e4_17 (h4.trans h17.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · rcases f3 (col 18) with h18 | h18 | h18
                                          · exact e18_22 (h18.trans h22.symm)
                                          · rcases f3 (col 20) with h20 | h20 | h20
                                            · exact e15_20 (h15.trans h20.symm)
                                            · exact e18_20 (h18.trans h20.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                          · exact e2_18 (h2.trans h18.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · exact e4_22 (h4.trans h22.symm)
                                  · exact e13_17 (h13.trans h17.symm)
                                · exact e13_24 (h13.trans h24.symm)
                            · exact e3_6 (h3.trans h6.symm)
                            · rcases f3 (col 10) with h10 | h10 | h10
                              · exact e10_15 (h10.trans h15.symm)
                              · rcases f3 (col 13) with h13 | h13 | h13
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e13_24 (h13.trans h24.symm)
                                  · rcases f3 (col 2) with h2 | h2 | h2
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · exact e2_28 (h2.trans h28.symm)
                                      · exact e10_28 (h10.trans h28.symm)
                                      · rcases f3 (col 1) with h1 | h1 | h1
                                        · exact e1_15 (h1.trans h15.symm)
                                        · rcases f3 (col 18) with h18 | h18 | h18
                                          · exact e2_18 (h2.trans h18.symm)
                                          · exact e1_18 (h1.trans h18.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · rcases f3 (col 20) with h20 | h20 | h20
                                              · exact e15_20 (h15.trans h20.symm)
                                              · rcases f3 (col 4) with h4 | h4 | h4
                                                · exact e4_22 (h4.trans h22.symm)
                                                · exact e4_20 (h4.trans h20.symm)
                                                · rcases f3 (col 25) with h25 | h25 | h25
                                                  · exact e22_25 (h22.trans h25.symm)
                                                  · rcases f3 (col 30) with h30 | h30 | h30
                                                    · exact e2_30 (h2.trans h30.symm)
                                                    · exact e25_30 (h25.trans h30.symm)
                                                    · exact e4_30 (h4.trans h30.symm)
                                                  · exact e3_25 (h3.trans h25.symm)
                                              · exact e18_20 (h18.trans h20.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · exact e18_22 (h18.trans h22.symm)
                                        · exact e1_28 (h1.trans h28.symm)
                                    · exact e2_24 (h2.trans h24.symm)
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · rcases f3 (col 25) with h25 | h25 | h25
                                        · exact e25_28 (h25.trans h28.symm)
                                        · rcases f3 (col 30) with h30 | h30 | h30
                                          · exact e13_30 (h13.trans h30.symm)
                                          · exact e25_30 (h25.trans h30.symm)
                                          · exact e2_30 (h2.trans h30.symm)
                                        · exact e3_25 (h3.trans h25.symm)
                                      · exact e10_28 (h10.trans h28.symm)
                                      · exact e2_28 (h2.trans h28.symm)
                                  · exact e3_24 (h3.trans h24.symm)
                                · exact e13_23 (h13.trans h23.symm)
                                · rcases f3 (col 17) with h17 | h17 | h17
                                  · exact e15_17 (h15.trans h17.symm)
                                  · rcases f3 (col 4) with h4 | h4 | h4
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e4_30 (h4.trans h30.symm)
                                      · rcases f3 (col 25) with h25 | h25 | h25
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · exact e25_28 (h25.trans h28.symm)
                                          · exact e10_28 (h10.trans h28.symm)
                                          · rcases f3 (col 2) with h2 | h2 | h2
                                            · rcases f3 (col 1) with h1 | h1 | h1
                                              · exact e1_15 (h1.trans h15.symm)
                                              · rcases f3 (col 18) with h18 | h18 | h18
                                                · exact e2_18 (h2.trans h18.symm)
                                                · exact e1_18 (h1.trans h18.symm)
                                                · rcases f3 (col 22) with h22 | h22 | h22
                                                  · exact e4_22 (h4.trans h22.symm)
                                                  · rcases f3 (col 24) with h24 | h24 | h24
                                                    · exact e2_24 (h2.trans h24.symm)
                                                    · exact e22_24 (h22.trans h24.symm)
                                                    · exact e3_24 (h3.trans h24.symm)
                                                  · exact e18_22 (h18.trans h22.symm)
                                              · exact e1_28 (h1.trans h28.symm)
                                            · exact e2_30 (h2.trans h30.symm)
                                            · exact e2_28 (h2.trans h28.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e3_25 (h3.trans h25.symm)
                                      · exact e13_30 (h13.trans h30.symm)
                                    · exact e4_17 (h4.trans h17.symm)
                                    · rcases f3 (col 20) with h20 | h20 | h20
                                      · exact e15_20 (h15.trans h20.symm)
                                      · rcases f3 (col 18) with h18 | h18 | h18
                                        · rcases f3 (col 22) with h22 | h22 | h22
                                          · exact e18_22 (h18.trans h22.symm)
                                          · rcases f3 (col 25) with h25 | h25 | h25
                                            · rcases f3 (col 28) with h28 | h28 | h28
                                              · exact e25_28 (h25.trans h28.symm)
                                              · exact e10_28 (h10.trans h28.symm)
                                              · rcases f3 (col 2) with h2 | h2 | h2
                                                · exact e2_18 (h2.trans h18.symm)
                                                · rcases f3 (col 30) with h30 | h30 | h30
                                                  · exact e25_30 (h25.trans h30.symm)
                                                  · exact e2_30 (h2.trans h30.symm)
                                                  · exact e4_30 (h4.trans h30.symm)
                                                · exact e2_28 (h2.trans h28.symm)
                                            · exact e22_25 (h22.trans h25.symm)
                                            · exact e3_25 (h3.trans h25.symm)
                                          · exact e4_22 (h4.trans h22.symm)
                                        · exact e18_20 (h18.trans h20.symm)
                                        · rcases f3 (col 1) with h1 | h1 | h1
                                          · exact e1_15 (h1.trans h15.symm)
                                          · rcases f3 (col 2) with h2 | h2 | h2
                                            · rcases f3 (col 24) with h24 | h24 | h24
                                              · exact e2_24 (h2.trans h24.symm)
                                              · rcases f3 (col 22) with h22 | h22 | h22
                                                · rcases f3 (col 25) with h25 | h25 | h25
                                                  · exact e22_25 (h22.trans h25.symm)
                                                  · rcases f3 (col 30) with h30 | h30 | h30
                                                    · exact e2_30 (h2.trans h30.symm)
                                                    · exact e25_30 (h25.trans h30.symm)
                                                    · exact e4_30 (h4.trans h30.symm)
                                                  · exact e3_25 (h3.trans h25.symm)
                                                · exact e22_24 (h22.trans h24.symm)
                                                · exact e4_22 (h4.trans h22.symm)
                                              · exact e3_24 (h3.trans h24.symm)
                                            · rcases f3 (col 24) with h24 | h24 | h24
                                              · rcases f3 (col 22) with h22 | h22 | h22
                                                · exact e22_24 (h22.trans h24.symm)
                                                · rcases f3 (col 25) with h25 | h25 | h25
                                                  · rcases f3 (col 30) with h30 | h30 | h30
                                                    · exact e25_30 (h25.trans h30.symm)
                                                    · exact e2_30 (h2.trans h30.symm)
                                                    · exact e4_30 (h4.trans h30.symm)
                                                  · exact e22_25 (h22.trans h25.symm)
                                                  · exact e3_25 (h3.trans h25.symm)
                                                · exact e4_22 (h4.trans h22.symm)
                                              · exact e2_24 (h2.trans h24.symm)
                                              · exact e3_24 (h3.trans h24.symm)
                                            · exact e2_18 (h2.trans h18.symm)
                                          · exact e1_18 (h1.trans h18.symm)
                                      · exact e4_20 (h4.trans h20.symm)
                                  · exact e13_17 (h13.trans h17.symm)
                              · exact e3_10 (h3.trans h10.symm)
                          · exact e15_23 (h15.trans h23.symm)
                          · rcases f3 (col 3) with h3 | h3 | h3
                            · rcases f3 (col 10) with h10 | h10 | h10
                              · exact e3_10 (h3.trans h10.symm)
                              · rcases f3 (col 13) with h13 | h13 | h13
                                · rcases f3 (col 17) with h17 | h17 | h17
                                  · exact e13_17 (h13.trans h17.symm)
                                  · rcases f3 (col 4) with h4 | h4 | h4
                                    · rcases f3 (col 20) with h20 | h20 | h20
                                      · exact e4_20 (h4.trans h20.symm)
                                      · rcases f3 (col 18) with h18 | h18 | h18
                                        · rcases f3 (col 1) with h1 | h1 | h1
                                          · exact e1_18 (h1.trans h18.symm)
                                          · rcases f3 (col 2) with h2 | h2 | h2
                                            · exact e2_18 (h2.trans h18.symm)
                                            · rcases f3 (col 24) with h24 | h24 | h24
                                              · exact e3_24 (h3.trans h24.symm)
                                              · exact e2_24 (h2.trans h24.symm)
                                              · rcases f3 (col 22) with h22 | h22 | h22
                                                · exact e4_22 (h4.trans h22.symm)
                                                · rcases f3 (col 25) with h25 | h25 | h25
                                                  · exact e3_25 (h3.trans h25.symm)
                                                  · exact e22_25 (h22.trans h25.symm)
                                                  · rcases f3 (col 30) with h30 | h30 | h30
                                                    · exact e4_30 (h4.trans h30.symm)
                                                    · exact e2_30 (h2.trans h30.symm)
                                                    · exact e25_30 (h25.trans h30.symm)
                                                · exact e22_24 (h22.trans h24.symm)
                                            · rcases f3 (col 24) with h24 | h24 | h24
                                              · exact e3_24 (h3.trans h24.symm)
                                              · rcases f3 (col 22) with h22 | h22 | h22
                                                · exact e4_22 (h4.trans h22.symm)
                                                · exact e22_24 (h22.trans h24.symm)
                                                · rcases f3 (col 25) with h25 | h25 | h25
                                                  · exact e3_25 (h3.trans h25.symm)
                                                  · rcases f3 (col 30) with h30 | h30 | h30
                                                    · exact e4_30 (h4.trans h30.symm)
                                                    · exact e25_30 (h25.trans h30.symm)
                                                    · exact e2_30 (h2.trans h30.symm)
                                                  · exact e22_25 (h22.trans h25.symm)
                                              · exact e2_24 (h2.trans h24.symm)
                                          · exact e1_15 (h1.trans h15.symm)
                                        · exact e18_20 (h18.trans h20.symm)
                                        · rcases f3 (col 22) with h22 | h22 | h22
                                          · exact e4_22 (h4.trans h22.symm)
                                          · rcases f3 (col 25) with h25 | h25 | h25
                                            · exact e3_25 (h3.trans h25.symm)
                                            · exact e22_25 (h22.trans h25.symm)
                                            · rcases f3 (col 28) with h28 | h28 | h28
                                              · rcases f3 (col 2) with h2 | h2 | h2
                                                · exact e2_28 (h2.trans h28.symm)
                                                · rcases f3 (col 30) with h30 | h30 | h30
                                                  · exact e4_30 (h4.trans h30.symm)
                                                  · exact e2_30 (h2.trans h30.symm)
                                                  · exact e25_30 (h25.trans h30.symm)
                                                · exact e2_18 (h2.trans h18.symm)
                                              · exact e10_28 (h10.trans h28.symm)
                                              · exact e25_28 (h25.trans h28.symm)
                                          · exact e18_22 (h18.trans h22.symm)
                                      · exact e15_20 (h15.trans h20.symm)
                                    · exact e4_17 (h4.trans h17.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e13_30 (h13.trans h30.symm)
                                      · rcases f3 (col 25) with h25 | h25 | h25
                                        · exact e3_25 (h3.trans h25.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · rcases f3 (col 2) with h2 | h2 | h2
                                            · exact e2_28 (h2.trans h28.symm)
                                            · exact e2_30 (h2.trans h30.symm)
                                            · rcases f3 (col 1) with h1 | h1 | h1
                                              · exact e1_28 (h1.trans h28.symm)
                                              · rcases f3 (col 18) with h18 | h18 | h18
                                                · rcases f3 (col 22) with h22 | h22 | h22
                                                  · exact e18_22 (h18.trans h22.symm)
                                                  · rcases f3 (col 24) with h24 | h24 | h24
                                                    · exact e3_24 (h3.trans h24.symm)
                                                    · exact e22_24 (h22.trans h24.symm)
                                                    · exact e2_24 (h2.trans h24.symm)
                                                  · exact e4_22 (h4.trans h22.symm)
                                                · exact e1_18 (h1.trans h18.symm)
                                                · exact e2_18 (h2.trans h18.symm)
                                              · exact e1_15 (h1.trans h15.symm)
                                          · exact e10_28 (h10.trans h28.symm)
                                          · exact e25_28 (h25.trans h28.symm)
                                      · exact e4_30 (h4.trans h30.symm)
                                  · exact e15_17 (h15.trans h17.symm)
                                · exact e13_23 (h13.trans h23.symm)
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e3_24 (h3.trans h24.symm)
                                  · rcases f3 (col 2) with h2 | h2 | h2
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · exact e2_28 (h2.trans h28.symm)
                                      · exact e10_28 (h10.trans h28.symm)
                                      · rcases f3 (col 25) with h25 | h25 | h25
                                        · exact e3_25 (h3.trans h25.symm)
                                        · rcases f3 (col 30) with h30 | h30 | h30
                                          · exact e2_30 (h2.trans h30.symm)
                                          · exact e25_30 (h25.trans h30.symm)
                                          · exact e13_30 (h13.trans h30.symm)
                                        · exact e25_28 (h25.trans h28.symm)
                                    · exact e2_24 (h2.trans h24.symm)
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · rcases f3 (col 1) with h1 | h1 | h1
                                        · exact e1_28 (h1.trans h28.symm)
                                        · rcases f3 (col 18) with h18 | h18 | h18
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e18_22 (h18.trans h22.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · rcases f3 (col 20) with h20 | h20 | h20
                                              · exact e18_20 (h18.trans h20.symm)
                                              · rcases f3 (col 4) with h4 | h4 | h4
                                                · rcases f3 (col 25) with h25 | h25 | h25
                                                  · exact e3_25 (h3.trans h25.symm)
                                                  · rcases f3 (col 30) with h30 | h30 | h30
                                                    · exact e4_30 (h4.trans h30.symm)
                                                    · exact e25_30 (h25.trans h30.symm)
                                                    · exact e2_30 (h2.trans h30.symm)
                                                  · exact e22_25 (h22.trans h25.symm)
                                                · exact e4_20 (h4.trans h20.symm)
                                                · exact e4_22 (h4.trans h22.symm)
                                              · exact e15_20 (h15.trans h20.symm)
                                          · exact e1_18 (h1.trans h18.symm)
                                          · exact e2_18 (h2.trans h18.symm)
                                        · exact e1_15 (h1.trans h15.symm)
                                      · exact e10_28 (h10.trans h28.symm)
                                      · exact e2_28 (h2.trans h28.symm)
                                  · exact e13_24 (h13.trans h24.symm)
                              · exact e10_15 (h10.trans h15.symm)
                            · exact e3_6 (h3.trans h6.symm)
                            · rcases f3 (col 13) with h13 | h13 | h13
                              · rcases f3 (col 24) with h24 | h24 | h24
                                · exact e13_24 (h13.trans h24.symm)
                                · rcases f3 (col 17) with h17 | h17 | h17
                                  · exact e13_17 (h13.trans h17.symm)
                                  · rcases f3 (col 2) with h2 | h2 | h2
                                    · rcases f3 (col 4) with h4 | h4 | h4
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · exact e4_22 (h4.trans h22.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · rcases f3 (col 18) with h18 | h18 | h18
                                          · exact e2_18 (h2.trans h18.symm)
                                          · rcases f3 (col 20) with h20 | h20 | h20
                                            · exact e4_20 (h4.trans h20.symm)
                                            · exact e18_20 (h18.trans h20.symm)
                                            · exact e15_20 (h15.trans h20.symm)
                                          · exact e18_22 (h18.trans h22.symm)
                                      · exact e4_17 (h4.trans h17.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · rcases f3 (col 25) with h25 | h25 | h25
                                          · exact e22_25 (h22.trans h25.symm)
                                          · rcases f3 (col 30) with h30 | h30 | h30
                                            · exact e2_30 (h2.trans h30.symm)
                                            · exact e25_30 (h25.trans h30.symm)
                                            · exact e4_30 (h4.trans h30.symm)
                                          · exact e3_25 (h3.trans h25.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · exact e4_22 (h4.trans h22.symm)
                                    · exact e2_24 (h2.trans h24.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e13_30 (h13.trans h30.symm)
                                      · rcases f3 (col 25) with h25 | h25 | h25
                                        · rcases f3 (col 22) with h22 | h22 | h22
                                          · exact e22_25 (h22.trans h25.symm)
                                          · exact e22_24 (h22.trans h24.symm)
                                          · rcases f3 (col 28) with h28 | h28 | h28
                                            · exact e25_28 (h25.trans h28.symm)
                                            · rcases f3 (col 1) with h1 | h1 | h1
                                              · rcases f3 (col 4) with h4 | h4 | h4
                                                · rcases f3 (col 18) with h18 | h18 | h18
                                                  · exact e1_18 (h1.trans h18.symm)
                                                  · rcases f3 (col 20) with h20 | h20 | h20
                                                    · exact e4_20 (h4.trans h20.symm)
                                                    · exact e18_20 (h18.trans h20.symm)
                                                    · exact e15_20 (h15.trans h20.symm)
                                                  · exact e2_18 (h2.trans h18.symm)
                                                · exact e4_17 (h4.trans h17.symm)
                                                · exact e4_22 (h4.trans h22.symm)
                                              · exact e1_28 (h1.trans h28.symm)
                                              · exact e1_15 (h1.trans h15.symm)
                                            · exact e2_28 (h2.trans h28.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e3_25 (h3.trans h25.symm)
                                      · exact e2_30 (h2.trans h30.symm)
                                  · exact e15_17 (h15.trans h17.symm)
                                · exact e3_24 (h3.trans h24.symm)
                              · exact e13_23 (h13.trans h23.symm)
                              · rcases f3 (col 25) with h25 | h25 | h25
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e25_30 (h25.trans h30.symm)
                                  · rcases f3 (col 2) with h2 | h2 | h2
                                    · rcases f3 (col 24) with h24 | h24 | h24
                                      · exact e2_24 (h2.trans h24.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · exact e22_25 (h22.trans h25.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · rcases f3 (col 18) with h18 | h18 | h18
                                            · exact e2_18 (h2.trans h18.symm)
                                            · rcases f3 (col 20) with h20 | h20 | h20
                                              · exact e4_20 (h4.trans h20.symm)
                                              · exact e18_20 (h18.trans h20.symm)
                                              · exact e15_20 (h15.trans h20.symm)
                                            · exact e18_22 (h18.trans h22.symm)
                                          · exact e4_30 (h4.trans h30.symm)
                                          · exact e4_22 (h4.trans h22.symm)
                                      · exact e3_24 (h3.trans h24.symm)
                                    · exact e2_30 (h2.trans h30.symm)
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · exact e25_28 (h25.trans h28.symm)
                                      · rcases f3 (col 1) with h1 | h1 | h1
                                        · rcases f3 (col 18) with h18 | h18 | h18
                                          · exact e1_18 (h1.trans h18.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e22_25 (h22.trans h25.symm)
                                            · exact e18_22 (h18.trans h22.symm)
                                            · rcases f3 (col 4) with h4 | h4 | h4
                                              · rcases f3 (col 20) with h20 | h20 | h20
                                                · exact e4_20 (h4.trans h20.symm)
                                                · exact e18_20 (h18.trans h20.symm)
                                                · exact e15_20 (h15.trans h20.symm)
                                              · exact e4_30 (h4.trans h30.symm)
                                              · exact e4_22 (h4.trans h22.symm)
                                          · exact e2_18 (h2.trans h18.symm)
                                        · exact e1_28 (h1.trans h28.symm)
                                        · exact e1_15 (h1.trans h15.symm)
                                      · exact e2_28 (h2.trans h28.symm)
                                  · exact e13_30 (h13.trans h30.symm)
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · rcases f3 (col 2) with h2 | h2 | h2
                                    · exact e2_30 (h2.trans h30.symm)
                                    · rcases f3 (col 24) with h24 | h24 | h24
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · exact e22_24 (h22.trans h24.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · exact e4_30 (h4.trans h30.symm)
                                          · rcases f3 (col 18) with h18 | h18 | h18
                                            · rcases f3 (col 20) with h20 | h20 | h20
                                              · exact e18_20 (h18.trans h20.symm)
                                              · exact e4_20 (h4.trans h20.symm)
                                              · exact e15_20 (h15.trans h20.symm)
                                            · exact e2_18 (h2.trans h18.symm)
                                            · exact e18_22 (h18.trans h22.symm)
                                          · exact e4_22 (h4.trans h22.symm)
                                      · exact e2_24 (h2.trans h24.symm)
                                      · exact e3_24 (h3.trans h24.symm)
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · rcases f3 (col 1) with h1 | h1 | h1
                                        · exact e1_28 (h1.trans h28.symm)
                                        · rcases f3 (col 18) with h18 | h18 | h18
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e18_22 (h18.trans h22.symm)
                                            · exact e22_25 (h22.trans h25.symm)
                                            · rcases f3 (col 4) with h4 | h4 | h4
                                              · exact e4_30 (h4.trans h30.symm)
                                              · rcases f3 (col 20) with h20 | h20 | h20
                                                · exact e18_20 (h18.trans h20.symm)
                                                · exact e4_20 (h4.trans h20.symm)
                                                · exact e15_20 (h15.trans h20.symm)
                                              · exact e4_22 (h4.trans h22.symm)
                                          · exact e1_18 (h1.trans h18.symm)
                                          · exact e2_18 (h2.trans h18.symm)
                                        · exact e1_15 (h1.trans h15.symm)
                                      · exact e25_28 (h25.trans h28.symm)
                                      · exact e2_28 (h2.trans h28.symm)
                                  · exact e25_30 (h25.trans h30.symm)
                                  · exact e13_30 (h13.trans h30.symm)
                                · exact e3_25 (h3.trans h25.symm)
                        · exact e6_21 (h6.trans h21.symm)
                        · exact e21_29 (h21.trans h29.symm)
                    · exact e12_23 (h12.trans h23.symm)
                · exact e9_27 (h9.trans h27.symm)
                · exact e19_27 (h19.trans h27.symm)
              · exact e9_26 (h9.trans h26.symm)
          · rcases f3 (col 16) with h16 | h16 | h16
            · exact e7_16 (h7.trans h16.symm)
            · exact e5_16 (h5.trans h16.symm)
            · rcases f3 (col 21) with h21 | h21 | h21
              · rcases f3 (col 29) with h29 | h29 | h29
                · exact e21_29 (h21.trans h29.symm)
                · exact e5_29 (h5.trans h29.symm)
                · rcases f3 (col 23) with h23 | h23 | h23
                  · rcases f3 (col 27) with h27 | h27 | h27
                    · exact e23_27 (h23.trans h27.symm)
                    · rcases f3 (col 9) with h9 | h9 | h9
                      · exact e0_9 (h0.trans h9.symm)
                      · exact e9_27 (h9.trans h27.symm)
                      · rcases f3 (col 12) with h12 | h12 | h12
                        · exact e12_23 (h12.trans h23.symm)
                        · exact e5_12 (h5.trans h12.symm)
                        · exact e9_12 (h9.trans h12.symm)
                    · exact e19_27 (h19.trans h27.symm)
                  · rcases f3 (col 27) with h27 | h27 | h27
                    · rcases f3 (col 15) with h15 | h15 | h15
                      · rcases f3 (col 3) with h3 | h3 | h3
                        · rcases f3 (col 13) with h13 | h13 | h13
                          · rcases f3 (col 25) with h25 | h25 | h25
                            · exact e3_25 (h3.trans h25.symm)
                            · rcases f3 (col 30) with h30 | h30 | h30
                              · exact e13_30 (h13.trans h30.symm)
                              · exact e25_30 (h25.trans h30.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e2_28 (h2.trans h28.symm)
                                  · exact e25_28 (h25.trans h28.symm)
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · exact e1_15 (h1.trans h15.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e2_18 (h2.trans h18.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · exact e4_22 (h4.trans h22.symm)
                                          · rcases f3 (col 20) with h20 | h20 | h20
                                            · exact e15_20 (h15.trans h20.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                            · exact e18_20 (h18.trans h20.symm)
                                          · exact e4_30 (h4.trans h30.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                    · exact e1_28 (h1.trans h28.symm)
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e3_24 (h3.trans h24.symm)
                                  · exact e2_24 (h2.trans h24.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · rcases f3 (col 4) with h4 | h4 | h4
                                      · exact e4_22 (h4.trans h22.symm)
                                      · rcases f3 (col 18) with h18 | h18 | h18
                                        · exact e18_22 (h18.trans h22.symm)
                                        · exact e2_18 (h2.trans h18.symm)
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e15_20 (h15.trans h20.symm)
                                          · exact e4_20 (h4.trans h20.symm)
                                          · exact e18_20 (h18.trans h20.symm)
                                      · exact e4_30 (h4.trans h30.symm)
                                    · exact e22_25 (h22.trans h25.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                · exact e2_30 (h2.trans h30.symm)
                            · rcases f3 (col 30) with h30 | h30 | h30
                              · exact e13_30 (h13.trans h30.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e2_28 (h2.trans h28.symm)
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · exact e1_15 (h1.trans h15.symm)
                                    · exact e1_28 (h1.trans h28.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e2_18 (h2.trans h18.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · exact e4_22 (h4.trans h22.symm)
                                          · exact e4_30 (h4.trans h30.symm)
                                          · rcases f3 (col 20) with h20 | h20 | h20
                                            · exact e15_20 (h15.trans h20.symm)
                                            · exact e18_20 (h18.trans h20.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                  · exact e25_28 (h25.trans h28.symm)
                                · exact e2_30 (h2.trans h30.symm)
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e3_24 (h3.trans h24.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · rcases f3 (col 4) with h4 | h4 | h4
                                      · exact e4_22 (h4.trans h22.symm)
                                      · exact e4_30 (h4.trans h30.symm)
                                      · rcases f3 (col 18) with h18 | h18 | h18
                                        · exact e18_22 (h18.trans h22.symm)
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e15_20 (h15.trans h20.symm)
                                          · exact e18_20 (h18.trans h20.symm)
                                          · exact e4_20 (h4.trans h20.symm)
                                        · exact e2_18 (h2.trans h18.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · exact e22_25 (h22.trans h25.symm)
                                  · exact e2_24 (h2.trans h24.symm)
                              · exact e25_30 (h25.trans h30.symm)
                          · exact e13_23 (h13.trans h23.symm)
                          · rcases f3 (col 24) with h24 | h24 | h24
                            · exact e3_24 (h3.trans h24.symm)
                            · rcases f3 (col 17) with h17 | h17 | h17
                              · exact e15_17 (h15.trans h17.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e2_30 (h2.trans h30.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · exact e3_25 (h3.trans h25.symm)
                                    · exact e25_30 (h25.trans h30.symm)
                                    · rcases f3 (col 22) with h22 | h22 | h22
                                      · rcases f3 (col 28) with h28 | h28 | h28
                                        · exact e2_28 (h2.trans h28.symm)
                                        · rcases f3 (col 1) with h1 | h1 | h1
                                          · exact e1_15 (h1.trans h15.symm)
                                          · exact e1_28 (h1.trans h28.symm)
                                          · rcases f3 (col 4) with h4 | h4 | h4
                                            · exact e4_22 (h4.trans h22.symm)
                                            · exact e4_17 (h4.trans h17.symm)
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · exact e2_18 (h2.trans h18.symm)
                                              · rcases f3 (col 20) with h20 | h20 | h20
                                                · exact e15_20 (h15.trans h20.symm)
                                                · exact e18_20 (h18.trans h20.symm)
                                                · exact e4_20 (h4.trans h20.symm)
                                              · exact e1_18 (h1.trans h18.symm)
                                        · exact e25_28 (h25.trans h28.symm)
                                      · exact e22_24 (h22.trans h24.symm)
                                      · exact e22_25 (h22.trans h25.symm)
                                  · exact e13_30 (h13.trans h30.symm)
                                · exact e2_24 (h2.trans h24.symm)
                                · rcases f3 (col 4) with h4 | h4 | h4
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e4_22 (h4.trans h22.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · rcases f3 (col 25) with h25 | h25 | h25
                                      · exact e3_25 (h3.trans h25.symm)
                                      · rcases f3 (col 30) with h30 | h30 | h30
                                        · exact e4_30 (h4.trans h30.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                      · exact e22_25 (h22.trans h25.symm)
                                  · exact e4_17 (h4.trans h17.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e18_22 (h18.trans h22.symm)
                                      · rcases f3 (col 20) with h20 | h20 | h20
                                        · exact e15_20 (h15.trans h20.symm)
                                        · exact e18_20 (h18.trans h20.symm)
                                        · exact e4_20 (h4.trans h20.symm)
                                      · exact e2_18 (h2.trans h18.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · exact e4_22 (h4.trans h22.symm)
                              · exact e13_17 (h13.trans h17.symm)
                            · exact e13_24 (h13.trans h24.symm)
                        · exact e3_6 (h3.trans h6.symm)
                        · rcases f3 (col 10) with h10 | h10 | h10
                          · exact e10_15 (h10.trans h15.symm)
                          · rcases f3 (col 13) with h13 | h13 | h13
                            · rcases f3 (col 24) with h24 | h24 | h24
                              · exact e13_24 (h13.trans h24.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e2_28 (h2.trans h28.symm)
                                  · exact e10_28 (h10.trans h28.symm)
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · exact e1_15 (h1.trans h15.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e2_18 (h2.trans h18.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e15_20 (h15.trans h20.symm)
                                          · rcases f3 (col 4) with h4 | h4 | h4
                                            · exact e4_22 (h4.trans h22.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e22_25 (h22.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e2_30 (h2.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e4_30 (h4.trans h30.symm)
                                              · exact e3_25 (h3.trans h25.symm)
                                          · exact e18_20 (h18.trans h20.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                    · exact e1_28 (h1.trans h28.symm)
                                · exact e2_24 (h2.trans h24.symm)
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · exact e25_28 (h25.trans h28.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e13_30 (h13.trans h30.symm)
                                      · exact e25_30 (h25.trans h30.symm)
                                      · exact e2_30 (h2.trans h30.symm)
                                    · exact e3_25 (h3.trans h25.symm)
                                  · exact e10_28 (h10.trans h28.symm)
                                  · exact e2_28 (h2.trans h28.symm)
                              · exact e3_24 (h3.trans h24.symm)
                            · exact e13_23 (h13.trans h23.symm)
                            · rcases f3 (col 17) with h17 | h17 | h17
                              · exact e15_17 (h15.trans h17.symm)
                              · rcases f3 (col 4) with h4 | h4 | h4
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e4_30 (h4.trans h30.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · exact e25_28 (h25.trans h28.symm)
                                      · exact e10_28 (h10.trans h28.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 1) with h1 | h1 | h1
                                          · exact e1_15 (h1.trans h15.symm)
                                          · rcases f3 (col 18) with h18 | h18 | h18
                                            · exact e2_18 (h2.trans h18.symm)
                                            · exact e1_18 (h1.trans h18.symm)
                                            · rcases f3 (col 22) with h22 | h22 | h22
                                              · exact e4_22 (h4.trans h22.symm)
                                              · rcases f3 (col 24) with h24 | h24 | h24
                                                · exact e2_24 (h2.trans h24.symm)
                                                · exact e22_24 (h22.trans h24.symm)
                                                · exact e3_24 (h3.trans h24.symm)
                                              · exact e18_22 (h18.trans h22.symm)
                                          · exact e1_28 (h1.trans h28.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                        · exact e2_28 (h2.trans h28.symm)
                                    · exact e25_30 (h25.trans h30.symm)
                                    · exact e3_25 (h3.trans h25.symm)
                                  · exact e13_30 (h13.trans h30.symm)
                                · exact e4_17 (h4.trans h17.symm)
                                · rcases f3 (col 20) with h20 | h20 | h20
                                  · exact e15_20 (h15.trans h20.symm)
                                  · rcases f3 (col 18) with h18 | h18 | h18
                                    · rcases f3 (col 22) with h22 | h22 | h22
                                      · exact e18_22 (h18.trans h22.symm)
                                      · rcases f3 (col 25) with h25 | h25 | h25
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · exact e25_28 (h25.trans h28.symm)
                                          · exact e10_28 (h10.trans h28.symm)
                                          · rcases f3 (col 2) with h2 | h2 | h2
                                            · exact e2_18 (h2.trans h18.symm)
                                            · rcases f3 (col 30) with h30 | h30 | h30
                                              · exact e25_30 (h25.trans h30.symm)
                                              · exact e2_30 (h2.trans h30.symm)
                                              · exact e4_30 (h4.trans h30.symm)
                                            · exact e2_28 (h2.trans h28.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                        · exact e3_25 (h3.trans h25.symm)
                                      · exact e4_22 (h4.trans h22.symm)
                                    · exact e18_20 (h18.trans h20.symm)
                                    · rcases f3 (col 1) with h1 | h1 | h1
                                      · exact e1_15 (h1.trans h15.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · exact e2_24 (h2.trans h24.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e22_25 (h22.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e2_30 (h2.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e4_30 (h4.trans h30.symm)
                                              · exact e3_25 (h3.trans h25.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · exact e4_22 (h4.trans h22.symm)
                                          · exact e3_24 (h3.trans h24.symm)
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e22_24 (h22.trans h24.symm)
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                                · exact e4_30 (h4.trans h30.symm)
                                              · exact e22_25 (h22.trans h25.symm)
                                              · exact e3_25 (h3.trans h25.symm)
                                            · exact e4_22 (h4.trans h22.symm)
                                          · exact e2_24 (h2.trans h24.symm)
                                          · exact e3_24 (h3.trans h24.symm)
                                        · exact e2_18 (h2.trans h18.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                  · exact e4_20 (h4.trans h20.symm)
                              · exact e13_17 (h13.trans h17.symm)
                          · exact e3_10 (h3.trans h10.symm)
                      · exact e15_23 (h15.trans h23.symm)
                      · rcases f3 (col 3) with h3 | h3 | h3
                        · rcases f3 (col 10) with h10 | h10 | h10
                          · exact e3_10 (h3.trans h10.symm)
                          · rcases f3 (col 13) with h13 | h13 | h13
                            · rcases f3 (col 17) with h17 | h17 | h17
                              · exact e13_17 (h13.trans h17.symm)
                              · rcases f3 (col 4) with h4 | h4 | h4
                                · rcases f3 (col 20) with h20 | h20 | h20
                                  · exact e4_20 (h4.trans h20.symm)
                                  · rcases f3 (col 18) with h18 | h18 | h18
                                    · rcases f3 (col 1) with h1 | h1 | h1
                                      · exact e1_18 (h1.trans h18.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · exact e2_18 (h2.trans h18.symm)
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · exact e3_24 (h3.trans h24.symm)
                                          · exact e2_24 (h2.trans h24.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e4_22 (h4.trans h22.symm)
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e3_25 (h3.trans h25.symm)
                                              · exact e22_25 (h22.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e4_30 (h4.trans h30.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · exact e3_24 (h3.trans h24.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e4_22 (h4.trans h22.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e3_25 (h3.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e4_30 (h4.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                              · exact e22_25 (h22.trans h25.symm)
                                          · exact e2_24 (h2.trans h24.symm)
                                      · exact e1_15 (h1.trans h15.symm)
                                    · exact e18_20 (h18.trans h20.symm)
                                    · rcases f3 (col 22) with h22 | h22 | h22
                                      · exact e4_22 (h4.trans h22.symm)
                                      · rcases f3 (col 25) with h25 | h25 | h25
                                        · exact e3_25 (h3.trans h25.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · rcases f3 (col 2) with h2 | h2 | h2
                                            · exact e2_28 (h2.trans h28.symm)
                                            · rcases f3 (col 30) with h30 | h30 | h30
                                              · exact e4_30 (h4.trans h30.symm)
                                              · exact e2_30 (h2.trans h30.symm)
                                              · exact e25_30 (h25.trans h30.symm)
                                            · exact e2_18 (h2.trans h18.symm)
                                          · exact e10_28 (h10.trans h28.symm)
                                          · exact e25_28 (h25.trans h28.symm)
                                      · exact e18_22 (h18.trans h22.symm)
                                  · exact e15_20 (h15.trans h20.symm)
                                · exact e4_17 (h4.trans h17.symm)
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e13_30 (h13.trans h30.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · exact e3_25 (h3.trans h25.symm)
                                    · exact e25_30 (h25.trans h30.symm)
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · exact e2_28 (h2.trans h28.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                        · rcases f3 (col 1) with h1 | h1 | h1
                                          · exact e1_28 (h1.trans h28.symm)
                                          · rcases f3 (col 18) with h18 | h18 | h18
                                            · rcases f3 (col 22) with h22 | h22 | h22
                                              · exact e18_22 (h18.trans h22.symm)
                                              · rcases f3 (col 24) with h24 | h24 | h24
                                                · exact e3_24 (h3.trans h24.symm)
                                                · exact e22_24 (h22.trans h24.symm)
                                                · exact e2_24 (h2.trans h24.symm)
                                              · exact e4_22 (h4.trans h22.symm)
                                            · exact e1_18 (h1.trans h18.symm)
                                            · exact e2_18 (h2.trans h18.symm)
                                          · exact e1_15 (h1.trans h15.symm)
                                      · exact e10_28 (h10.trans h28.symm)
                                      · exact e25_28 (h25.trans h28.symm)
                                  · exact e4_30 (h4.trans h30.symm)
                              · exact e15_17 (h15.trans h17.symm)
                            · exact e13_23 (h13.trans h23.symm)
                            · rcases f3 (col 24) with h24 | h24 | h24
                              · exact e3_24 (h3.trans h24.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e2_28 (h2.trans h28.symm)
                                  · exact e10_28 (h10.trans h28.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · exact e3_25 (h3.trans h25.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e2_30 (h2.trans h30.symm)
                                      · exact e25_30 (h25.trans h30.symm)
                                      · exact e13_30 (h13.trans h30.symm)
                                    · exact e25_28 (h25.trans h28.symm)
                                · exact e2_24 (h2.trans h24.symm)
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · exact e1_28 (h1.trans h28.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · exact e18_22 (h18.trans h22.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e18_20 (h18.trans h20.symm)
                                          · rcases f3 (col 4) with h4 | h4 | h4
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e3_25 (h3.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e4_30 (h4.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                              · exact e22_25 (h22.trans h25.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                            · exact e4_22 (h4.trans h22.symm)
                                          · exact e15_20 (h15.trans h20.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                      · exact e2_18 (h2.trans h18.symm)
                                    · exact e1_15 (h1.trans h15.symm)
                                  · exact e10_28 (h10.trans h28.symm)
                                  · exact e2_28 (h2.trans h28.symm)
                              · exact e13_24 (h13.trans h24.symm)
                          · exact e10_15 (h10.trans h15.symm)
                        · exact e3_6 (h3.trans h6.symm)
                        · rcases f3 (col 13) with h13 | h13 | h13
                          · rcases f3 (col 24) with h24 | h24 | h24
                            · exact e13_24 (h13.trans h24.symm)
                            · rcases f3 (col 17) with h17 | h17 | h17
                              · exact e13_17 (h13.trans h17.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 4) with h4 | h4 | h4
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e4_22 (h4.trans h22.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e2_18 (h2.trans h18.symm)
                                      · rcases f3 (col 20) with h20 | h20 | h20
                                        · exact e4_20 (h4.trans h20.symm)
                                        · exact e18_20 (h18.trans h20.symm)
                                        · exact e15_20 (h15.trans h20.symm)
                                      · exact e18_22 (h18.trans h22.symm)
                                  · exact e4_17 (h4.trans h17.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · rcases f3 (col 25) with h25 | h25 | h25
                                      · exact e22_25 (h22.trans h25.symm)
                                      · rcases f3 (col 30) with h30 | h30 | h30
                                        · exact e2_30 (h2.trans h30.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e4_30 (h4.trans h30.symm)
                                      · exact e3_25 (h3.trans h25.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · exact e4_22 (h4.trans h22.symm)
                                · exact e2_24 (h2.trans h24.symm)
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e13_30 (h13.trans h30.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · rcases f3 (col 22) with h22 | h22 | h22
                                      · exact e22_25 (h22.trans h25.symm)
                                      · exact e22_24 (h22.trans h24.symm)
                                      · rcases f3 (col 28) with h28 | h28 | h28
                                        · exact e25_28 (h25.trans h28.symm)
                                        · rcases f3 (col 1) with h1 | h1 | h1
                                          · rcases f3 (col 4) with h4 | h4 | h4
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · exact e1_18 (h1.trans h18.symm)
                                              · rcases f3 (col 20) with h20 | h20 | h20
                                                · exact e4_20 (h4.trans h20.symm)
                                                · exact e18_20 (h18.trans h20.symm)
                                                · exact e15_20 (h15.trans h20.symm)
                                              · exact e2_18 (h2.trans h18.symm)
                                            · exact e4_17 (h4.trans h17.symm)
                                            · exact e4_22 (h4.trans h22.symm)
                                          · exact e1_28 (h1.trans h28.symm)
                                          · exact e1_15 (h1.trans h15.symm)
                                        · exact e2_28 (h2.trans h28.symm)
                                    · exact e25_30 (h25.trans h30.symm)
                                    · exact e3_25 (h3.trans h25.symm)
                                  · exact e2_30 (h2.trans h30.symm)
                              · exact e15_17 (h15.trans h17.symm)
                            · exact e3_24 (h3.trans h24.symm)
                          · exact e13_23 (h13.trans h23.symm)
                          · rcases f3 (col 25) with h25 | h25 | h25
                            · rcases f3 (col 30) with h30 | h30 | h30
                              · exact e25_30 (h25.trans h30.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e2_24 (h2.trans h24.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e22_25 (h22.trans h25.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · rcases f3 (col 4) with h4 | h4 | h4
                                      · rcases f3 (col 18) with h18 | h18 | h18
                                        · exact e2_18 (h2.trans h18.symm)
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e4_20 (h4.trans h20.symm)
                                          · exact e18_20 (h18.trans h20.symm)
                                          · exact e15_20 (h15.trans h20.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                      · exact e4_30 (h4.trans h30.symm)
                                      · exact e4_22 (h4.trans h22.symm)
                                  · exact e3_24 (h3.trans h24.symm)
                                · exact e2_30 (h2.trans h30.symm)
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e25_28 (h25.trans h28.symm)
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e1_18 (h1.trans h18.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · exact e22_25 (h22.trans h25.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · rcases f3 (col 20) with h20 | h20 | h20
                                            · exact e4_20 (h4.trans h20.symm)
                                            · exact e18_20 (h18.trans h20.symm)
                                            · exact e15_20 (h15.trans h20.symm)
                                          · exact e4_30 (h4.trans h30.symm)
                                          · exact e4_22 (h4.trans h22.symm)
                                      · exact e2_18 (h2.trans h18.symm)
                                    · exact e1_28 (h1.trans h28.symm)
                                    · exact e1_15 (h1.trans h15.symm)
                                  · exact e2_28 (h2.trans h28.symm)
                              · exact e13_30 (h13.trans h30.symm)
                            · rcases f3 (col 30) with h30 | h30 | h30
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · exact e2_30 (h2.trans h30.symm)
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e22_24 (h22.trans h24.symm)
                                    · exact e22_25 (h22.trans h25.symm)
                                    · rcases f3 (col 4) with h4 | h4 | h4
                                      · exact e4_30 (h4.trans h30.symm)
                                      · rcases f3 (col 18) with h18 | h18 | h18
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e18_20 (h18.trans h20.symm)
                                          · exact e4_20 (h4.trans h20.symm)
                                          · exact e15_20 (h15.trans h20.symm)
                                        · exact e2_18 (h2.trans h18.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                      · exact e4_22 (h4.trans h22.symm)
                                  · exact e2_24 (h2.trans h24.symm)
                                  · exact e3_24 (h3.trans h24.symm)
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · exact e1_28 (h1.trans h28.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · exact e18_22 (h18.trans h22.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · exact e4_30 (h4.trans h30.symm)
                                          · rcases f3 (col 20) with h20 | h20 | h20
                                            · exact e18_20 (h18.trans h20.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                            · exact e15_20 (h15.trans h20.symm)
                                          · exact e4_22 (h4.trans h22.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                      · exact e2_18 (h2.trans h18.symm)
                                    · exact e1_15 (h1.trans h15.symm)
                                  · exact e25_28 (h25.trans h28.symm)
                                  · exact e2_28 (h2.trans h28.symm)
                              · exact e25_30 (h25.trans h30.symm)
                              · exact e13_30 (h13.trans h30.symm)
                            · exact e3_25 (h3.trans h25.symm)
                    · exact e23_27 (h23.trans h27.symm)
                    · exact e19_27 (h19.trans h27.symm)
                  · exact e23_29 (h23.trans h29.symm)
              · exact e6_21 (h6.trans h21.symm)
              · exact e16_21 (h16.trans h21.symm)
          · exact e5_11 (h5.trans h11.symm)
      · exact e14_19 (h14.trans h19.symm)
    · rcases f3 (col 8) with h8 | h8 | h8
      · exact e0_8 (h0.trans h8.symm)
      · exact e7_8 (h7.trans h8.symm)
      · rcases f3 (col 14) with h14 | h14 | h14
        · exact e0_14 (h0.trans h14.symm)
        · rcases f3 (col 21) with h21 | h21 | h21
          · rcases f3 (col 16) with h16 | h16 | h16
            · exact e16_21 (h16.trans h21.symm)
            · exact e7_16 (h7.trans h16.symm)
            · rcases f3 (col 5) with h5 | h5 | h5
              · rcases f3 (col 26) with h26 | h26 | h26
                · exact e5_26 (h5.trans h26.symm)
                · exact e14_26 (h14.trans h26.symm)
                · rcases f3 (col 9) with h9 | h9 | h9
                  · exact e0_9 (h0.trans h9.symm)
                  · rcases f3 (col 12) with h12 | h12 | h12
                    · exact e5_12 (h5.trans h12.symm)
                    · exact e9_12 (h9.trans h12.symm)
                    · rcases f3 (col 27) with h27 | h27 | h27
                      · rcases f3 (col 23) with h23 | h23 | h23
                        · exact e23_27 (h23.trans h27.symm)
                        · rcases f3 (col 11) with h11 | h11 | h11
                          · exact e5_11 (h5.trans h11.symm)
                          · exact e7_11 (h7.trans h11.symm)
                          · rcases f3 (col 29) with h29 | h29 | h29
                            · exact e5_29 (h5.trans h29.symm)
                            · exact e23_29 (h23.trans h29.symm)
                            · rcases f3 (col 15) with h15 | h15 | h15
                              · rcases f3 (col 3) with h3 | h3 | h3
                                · rcases f3 (col 13) with h13 | h13 | h13
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · exact e3_25 (h3.trans h25.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e13_30 (h13.trans h30.symm)
                                      · exact e25_30 (h25.trans h30.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · exact e2_28 (h2.trans h28.symm)
                                          · exact e25_28 (h25.trans h28.symm)
                                          · rcases f3 (col 1) with h1 | h1 | h1
                                            · exact e1_15 (h1.trans h15.symm)
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · exact e2_18 (h2.trans h18.symm)
                                              · exact e1_18 (h1.trans h18.symm)
                                              · rcases f3 (col 22) with h22 | h22 | h22
                                                · rcases f3 (col 4) with h4 | h4 | h4
                                                  · exact e4_22 (h4.trans h22.symm)
                                                  · rcases f3 (col 20) with h20 | h20 | h20
                                                    · exact e15_20 (h15.trans h20.symm)
                                                    · exact e4_20 (h4.trans h20.symm)
                                                    · exact e18_20 (h18.trans h20.symm)
                                                  · exact e4_30 (h4.trans h30.symm)
                                                · exact e22_25 (h22.trans h25.symm)
                                                · exact e18_22 (h18.trans h22.symm)
                                            · exact e1_28 (h1.trans h28.symm)
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · exact e3_24 (h3.trans h24.symm)
                                          · exact e2_24 (h2.trans h24.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · rcases f3 (col 4) with h4 | h4 | h4
                                              · exact e4_22 (h4.trans h22.symm)
                                              · rcases f3 (col 18) with h18 | h18 | h18
                                                · exact e18_22 (h18.trans h22.symm)
                                                · exact e2_18 (h2.trans h18.symm)
                                                · rcases f3 (col 20) with h20 | h20 | h20
                                                  · exact e15_20 (h15.trans h20.symm)
                                                  · exact e4_20 (h4.trans h20.symm)
                                                  · exact e18_20 (h18.trans h20.symm)
                                              · exact e4_30 (h4.trans h30.symm)
                                            · exact e22_25 (h22.trans h25.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e13_30 (h13.trans h30.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · exact e2_28 (h2.trans h28.symm)
                                          · rcases f3 (col 1) with h1 | h1 | h1
                                            · exact e1_15 (h1.trans h15.symm)
                                            · exact e1_28 (h1.trans h28.symm)
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · exact e2_18 (h2.trans h18.symm)
                                              · rcases f3 (col 22) with h22 | h22 | h22
                                                · rcases f3 (col 4) with h4 | h4 | h4
                                                  · exact e4_22 (h4.trans h22.symm)
                                                  · exact e4_30 (h4.trans h30.symm)
                                                  · rcases f3 (col 20) with h20 | h20 | h20
                                                    · exact e15_20 (h15.trans h20.symm)
                                                    · exact e18_20 (h18.trans h20.symm)
                                                    · exact e4_20 (h4.trans h20.symm)
                                                · exact e18_22 (h18.trans h22.symm)
                                                · exact e22_25 (h22.trans h25.symm)
                                              · exact e1_18 (h1.trans h18.symm)
                                          · exact e25_28 (h25.trans h28.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · exact e3_24 (h3.trans h24.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · rcases f3 (col 4) with h4 | h4 | h4
                                              · exact e4_22 (h4.trans h22.symm)
                                              · exact e4_30 (h4.trans h30.symm)
                                              · rcases f3 (col 18) with h18 | h18 | h18
                                                · exact e18_22 (h18.trans h22.symm)
                                                · rcases f3 (col 20) with h20 | h20 | h20
                                                  · exact e15_20 (h15.trans h20.symm)
                                                  · exact e18_20 (h18.trans h20.symm)
                                                  · exact e4_20 (h4.trans h20.symm)
                                                · exact e2_18 (h2.trans h18.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · exact e22_25 (h22.trans h25.symm)
                                          · exact e2_24 (h2.trans h24.symm)
                                      · exact e25_30 (h25.trans h30.symm)
                                  · exact e13_23 (h13.trans h23.symm)
                                  · rcases f3 (col 24) with h24 | h24 | h24
                                    · exact e3_24 (h3.trans h24.symm)
                                    · rcases f3 (col 17) with h17 | h17 | h17
                                      · exact e15_17 (h15.trans h17.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 30) with h30 | h30 | h30
                                          · exact e2_30 (h2.trans h30.symm)
                                          · rcases f3 (col 25) with h25 | h25 | h25
                                            · exact e3_25 (h3.trans h25.symm)
                                            · exact e25_30 (h25.trans h30.symm)
                                            · rcases f3 (col 22) with h22 | h22 | h22
                                              · rcases f3 (col 28) with h28 | h28 | h28
                                                · exact e2_28 (h2.trans h28.symm)
                                                · rcases f3 (col 1) with h1 | h1 | h1
                                                  · exact e1_15 (h1.trans h15.symm)
                                                  · exact e1_28 (h1.trans h28.symm)
                                                  · rcases f3 (col 4) with h4 | h4 | h4
                                                    · exact e4_22 (h4.trans h22.symm)
                                                    · exact e4_17 (h4.trans h17.symm)
                                                    · rcases f3 (col 18) with h18 | h18 | h18
                                                      · exact e2_18 (h2.trans h18.symm)
                                                      · rcases f3 (col 20) with h20 | h20 | h20
                                                        · exact e15_20 (h15.trans h20.symm)
                                                        · exact e18_20 (h18.trans h20.symm)
                                                        · exact e4_20 (h4.trans h20.symm)
                                                      · exact e1_18 (h1.trans h18.symm)
                                                · exact e25_28 (h25.trans h28.symm)
                                              · exact e22_24 (h22.trans h24.symm)
                                              · exact e22_25 (h22.trans h25.symm)
                                          · exact e13_30 (h13.trans h30.symm)
                                        · exact e2_24 (h2.trans h24.symm)
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e4_22 (h4.trans h22.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e3_25 (h3.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e4_30 (h4.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                              · exact e22_25 (h22.trans h25.symm)
                                          · exact e4_17 (h4.trans h17.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · exact e18_22 (h18.trans h22.symm)
                                              · rcases f3 (col 20) with h20 | h20 | h20
                                                · exact e15_20 (h15.trans h20.symm)
                                                · exact e18_20 (h18.trans h20.symm)
                                                · exact e4_20 (h4.trans h20.symm)
                                              · exact e2_18 (h2.trans h18.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · exact e4_22 (h4.trans h22.symm)
                                      · exact e13_17 (h13.trans h17.symm)
                                    · exact e13_24 (h13.trans h24.symm)
                                · exact e3_6 (h3.trans h6.symm)
                                · rcases f3 (col 10) with h10 | h10 | h10
                                  · exact e10_15 (h10.trans h15.symm)
                                  · rcases f3 (col 13) with h13 | h13 | h13
                                    · rcases f3 (col 24) with h24 | h24 | h24
                                      · exact e13_24 (h13.trans h24.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · exact e2_28 (h2.trans h28.symm)
                                          · exact e10_28 (h10.trans h28.symm)
                                          · rcases f3 (col 1) with h1 | h1 | h1
                                            · exact e1_15 (h1.trans h15.symm)
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · exact e2_18 (h2.trans h18.symm)
                                              · exact e1_18 (h1.trans h18.symm)
                                              · rcases f3 (col 22) with h22 | h22 | h22
                                                · rcases f3 (col 20) with h20 | h20 | h20
                                                  · exact e15_20 (h15.trans h20.symm)
                                                  · rcases f3 (col 4) with h4 | h4 | h4
                                                    · exact e4_22 (h4.trans h22.symm)
                                                    · exact e4_20 (h4.trans h20.symm)
                                                    · rcases f3 (col 25) with h25 | h25 | h25
                                                      · exact e22_25 (h22.trans h25.symm)
                                                      · rcases f3 (col 30) with h30 | h30 | h30
                                                        · exact e2_30 (h2.trans h30.symm)
                                                        · exact e25_30 (h25.trans h30.symm)
                                                        · exact e4_30 (h4.trans h30.symm)
                                                      · exact e3_25 (h3.trans h25.symm)
                                                  · exact e18_20 (h18.trans h20.symm)
                                                · exact e22_24 (h22.trans h24.symm)
                                                · exact e18_22 (h18.trans h22.symm)
                                            · exact e1_28 (h1.trans h28.symm)
                                        · exact e2_24 (h2.trans h24.symm)
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · rcases f3 (col 25) with h25 | h25 | h25
                                            · exact e25_28 (h25.trans h28.symm)
                                            · rcases f3 (col 30) with h30 | h30 | h30
                                              · exact e13_30 (h13.trans h30.symm)
                                              · exact e25_30 (h25.trans h30.symm)
                                              · exact e2_30 (h2.trans h30.symm)
                                            · exact e3_25 (h3.trans h25.symm)
                                          · exact e10_28 (h10.trans h28.symm)
                                          · exact e2_28 (h2.trans h28.symm)
                                      · exact e3_24 (h3.trans h24.symm)
                                    · exact e13_23 (h13.trans h23.symm)
                                    · rcases f3 (col 17) with h17 | h17 | h17
                                      · exact e15_17 (h15.trans h17.symm)
                                      · rcases f3 (col 4) with h4 | h4 | h4
                                        · rcases f3 (col 30) with h30 | h30 | h30
                                          · exact e4_30 (h4.trans h30.symm)
                                          · rcases f3 (col 25) with h25 | h25 | h25
                                            · rcases f3 (col 28) with h28 | h28 | h28
                                              · exact e25_28 (h25.trans h28.symm)
                                              · exact e10_28 (h10.trans h28.symm)
                                              · rcases f3 (col 2) with h2 | h2 | h2
                                                · rcases f3 (col 1) with h1 | h1 | h1
                                                  · exact e1_15 (h1.trans h15.symm)
                                                  · rcases f3 (col 18) with h18 | h18 | h18
                                                    · exact e2_18 (h2.trans h18.symm)
                                                    · exact e1_18 (h1.trans h18.symm)
                                                    · rcases f3 (col 22) with h22 | h22 | h22
                                                      · exact e4_22 (h4.trans h22.symm)
                                                      · rcases f3 (col 24) with h24 | h24 | h24
                                                        · exact e2_24 (h2.trans h24.symm)
                                                        · exact e22_24 (h22.trans h24.symm)
                                                        · exact e3_24 (h3.trans h24.symm)
                                                      · exact e18_22 (h18.trans h22.symm)
                                                  · exact e1_28 (h1.trans h28.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                                · exact e2_28 (h2.trans h28.symm)
                                            · exact e25_30 (h25.trans h30.symm)
                                            · exact e3_25 (h3.trans h25.symm)
                                          · exact e13_30 (h13.trans h30.symm)
                                        · exact e4_17 (h4.trans h17.symm)
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e15_20 (h15.trans h20.symm)
                                          · rcases f3 (col 18) with h18 | h18 | h18
                                            · rcases f3 (col 22) with h22 | h22 | h22
                                              · exact e18_22 (h18.trans h22.symm)
                                              · rcases f3 (col 25) with h25 | h25 | h25
                                                · rcases f3 (col 28) with h28 | h28 | h28
                                                  · exact e25_28 (h25.trans h28.symm)
                                                  · exact e10_28 (h10.trans h28.symm)
                                                  · rcases f3 (col 2) with h2 | h2 | h2
                                                    · exact e2_18 (h2.trans h18.symm)
                                                    · rcases f3 (col 30) with h30 | h30 | h30
                                                      · exact e25_30 (h25.trans h30.symm)
                                                      · exact e2_30 (h2.trans h30.symm)
                                                      · exact e4_30 (h4.trans h30.symm)
                                                    · exact e2_28 (h2.trans h28.symm)
                                                · exact e22_25 (h22.trans h25.symm)
                                                · exact e3_25 (h3.trans h25.symm)
                                              · exact e4_22 (h4.trans h22.symm)
                                            · exact e18_20 (h18.trans h20.symm)
                                            · rcases f3 (col 1) with h1 | h1 | h1
                                              · exact e1_15 (h1.trans h15.symm)
                                              · rcases f3 (col 2) with h2 | h2 | h2
                                                · rcases f3 (col 24) with h24 | h24 | h24
                                                  · exact e2_24 (h2.trans h24.symm)
                                                  · rcases f3 (col 22) with h22 | h22 | h22
                                                    · rcases f3 (col 25) with h25 | h25 | h25
                                                      · exact e22_25 (h22.trans h25.symm)
                                                      · rcases f3 (col 30) with h30 | h30 | h30
                                                        · exact e2_30 (h2.trans h30.symm)
                                                        · exact e25_30 (h25.trans h30.symm)
                                                        · exact e4_30 (h4.trans h30.symm)
                                                      · exact e3_25 (h3.trans h25.symm)
                                                    · exact e22_24 (h22.trans h24.symm)
                                                    · exact e4_22 (h4.trans h22.symm)
                                                  · exact e3_24 (h3.trans h24.symm)
                                                · rcases f3 (col 24) with h24 | h24 | h24
                                                  · rcases f3 (col 22) with h22 | h22 | h22
                                                    · exact e22_24 (h22.trans h24.symm)
                                                    · rcases f3 (col 25) with h25 | h25 | h25
                                                      · rcases f3 (col 30) with h30 | h30 | h30
                                                        · exact e25_30 (h25.trans h30.symm)
                                                        · exact e2_30 (h2.trans h30.symm)
                                                        · exact e4_30 (h4.trans h30.symm)
                                                      · exact e22_25 (h22.trans h25.symm)
                                                      · exact e3_25 (h3.trans h25.symm)
                                                    · exact e4_22 (h4.trans h22.symm)
                                                  · exact e2_24 (h2.trans h24.symm)
                                                  · exact e3_24 (h3.trans h24.symm)
                                                · exact e2_18 (h2.trans h18.symm)
                                              · exact e1_18 (h1.trans h18.symm)
                                          · exact e4_20 (h4.trans h20.symm)
                                      · exact e13_17 (h13.trans h17.symm)
                                  · exact e3_10 (h3.trans h10.symm)
                              · exact e15_23 (h15.trans h23.symm)
                              · rcases f3 (col 3) with h3 | h3 | h3
                                · rcases f3 (col 10) with h10 | h10 | h10
                                  · exact e3_10 (h3.trans h10.symm)
                                  · rcases f3 (col 13) with h13 | h13 | h13
                                    · rcases f3 (col 17) with h17 | h17 | h17
                                      · exact e13_17 (h13.trans h17.symm)
                                      · rcases f3 (col 4) with h4 | h4 | h4
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e4_20 (h4.trans h20.symm)
                                          · rcases f3 (col 18) with h18 | h18 | h18
                                            · rcases f3 (col 1) with h1 | h1 | h1
                                              · exact e1_18 (h1.trans h18.symm)
                                              · rcases f3 (col 2) with h2 | h2 | h2
                                                · exact e2_18 (h2.trans h18.symm)
                                                · rcases f3 (col 24) with h24 | h24 | h24
                                                  · exact e3_24 (h3.trans h24.symm)
                                                  · exact e2_24 (h2.trans h24.symm)
                                                  · rcases f3 (col 22) with h22 | h22 | h22
                                                    · exact e4_22 (h4.trans h22.symm)
                                                    · rcases f3 (col 25) with h25 | h25 | h25
                                                      · exact e3_25 (h3.trans h25.symm)
                                                      · exact e22_25 (h22.trans h25.symm)
                                                      · rcases f3 (col 30) with h30 | h30 | h30
                                                        · exact e4_30 (h4.trans h30.symm)
                                                        · exact e2_30 (h2.trans h30.symm)
                                                        · exact e25_30 (h25.trans h30.symm)
                                                    · exact e22_24 (h22.trans h24.symm)
                                                · rcases f3 (col 24) with h24 | h24 | h24
                                                  · exact e3_24 (h3.trans h24.symm)
                                                  · rcases f3 (col 22) with h22 | h22 | h22
                                                    · exact e4_22 (h4.trans h22.symm)
                                                    · exact e22_24 (h22.trans h24.symm)
                                                    · rcases f3 (col 25) with h25 | h25 | h25
                                                      · exact e3_25 (h3.trans h25.symm)
                                                      · rcases f3 (col 30) with h30 | h30 | h30
                                                        · exact e4_30 (h4.trans h30.symm)
                                                        · exact e25_30 (h25.trans h30.symm)
                                                        · exact e2_30 (h2.trans h30.symm)
                                                      · exact e22_25 (h22.trans h25.symm)
                                                  · exact e2_24 (h2.trans h24.symm)
                                              · exact e1_15 (h1.trans h15.symm)
                                            · exact e18_20 (h18.trans h20.symm)
                                            · rcases f3 (col 22) with h22 | h22 | h22
                                              · exact e4_22 (h4.trans h22.symm)
                                              · rcases f3 (col 25) with h25 | h25 | h25
                                                · exact e3_25 (h3.trans h25.symm)
                                                · exact e22_25 (h22.trans h25.symm)
                                                · rcases f3 (col 28) with h28 | h28 | h28
                                                  · rcases f3 (col 2) with h2 | h2 | h2
                                                    · exact e2_28 (h2.trans h28.symm)
                                                    · rcases f3 (col 30) with h30 | h30 | h30
                                                      · exact e4_30 (h4.trans h30.symm)
                                                      · exact e2_30 (h2.trans h30.symm)
                                                      · exact e25_30 (h25.trans h30.symm)
                                                    · exact e2_18 (h2.trans h18.symm)
                                                  · exact e10_28 (h10.trans h28.symm)
                                                  · exact e25_28 (h25.trans h28.symm)
                                              · exact e18_22 (h18.trans h22.symm)
                                          · exact e15_20 (h15.trans h20.symm)
                                        · exact e4_17 (h4.trans h17.symm)
                                        · rcases f3 (col 30) with h30 | h30 | h30
                                          · exact e13_30 (h13.trans h30.symm)
                                          · rcases f3 (col 25) with h25 | h25 | h25
                                            · exact e3_25 (h3.trans h25.symm)
                                            · exact e25_30 (h25.trans h30.symm)
                                            · rcases f3 (col 28) with h28 | h28 | h28
                                              · rcases f3 (col 2) with h2 | h2 | h2
                                                · exact e2_28 (h2.trans h28.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                                · rcases f3 (col 1) with h1 | h1 | h1
                                                  · exact e1_28 (h1.trans h28.symm)
                                                  · rcases f3 (col 18) with h18 | h18 | h18
                                                    · rcases f3 (col 22) with h22 | h22 | h22
                                                      · exact e18_22 (h18.trans h22.symm)
                                                      · rcases f3 (col 24) with h24 | h24 | h24
                                                        · exact e3_24 (h3.trans h24.symm)
                                                        · exact e22_24 (h22.trans h24.symm)
                                                        · exact e2_24 (h2.trans h24.symm)
                                                      · exact e4_22 (h4.trans h22.symm)
                                                    · exact e1_18 (h1.trans h18.symm)
                                                    · exact e2_18 (h2.trans h18.symm)
                                                  · exact e1_15 (h1.trans h15.symm)
                                              · exact e10_28 (h10.trans h28.symm)
                                              · exact e25_28 (h25.trans h28.symm)
                                          · exact e4_30 (h4.trans h30.symm)
                                      · exact e15_17 (h15.trans h17.symm)
                                    · exact e13_23 (h13.trans h23.symm)
                                    · rcases f3 (col 24) with h24 | h24 | h24
                                      · exact e3_24 (h3.trans h24.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · exact e2_28 (h2.trans h28.symm)
                                          · exact e10_28 (h10.trans h28.symm)
                                          · rcases f3 (col 25) with h25 | h25 | h25
                                            · exact e3_25 (h3.trans h25.symm)
                                            · rcases f3 (col 30) with h30 | h30 | h30
                                              · exact e2_30 (h2.trans h30.symm)
                                              · exact e25_30 (h25.trans h30.symm)
                                              · exact e13_30 (h13.trans h30.symm)
                                            · exact e25_28 (h25.trans h28.symm)
                                        · exact e2_24 (h2.trans h24.symm)
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · rcases f3 (col 1) with h1 | h1 | h1
                                            · exact e1_28 (h1.trans h28.symm)
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · rcases f3 (col 22) with h22 | h22 | h22
                                                · exact e18_22 (h18.trans h22.symm)
                                                · exact e22_24 (h22.trans h24.symm)
                                                · rcases f3 (col 20) with h20 | h20 | h20
                                                  · exact e18_20 (h18.trans h20.symm)
                                                  · rcases f3 (col 4) with h4 | h4 | h4
                                                    · rcases f3 (col 25) with h25 | h25 | h25
                                                      · exact e3_25 (h3.trans h25.symm)
                                                      · rcases f3 (col 30) with h30 | h30 | h30
                                                        · exact e4_30 (h4.trans h30.symm)
                                                        · exact e25_30 (h25.trans h30.symm)
                                                        · exact e2_30 (h2.trans h30.symm)
                                                      · exact e22_25 (h22.trans h25.symm)
                                                    · exact e4_20 (h4.trans h20.symm)
                                                    · exact e4_22 (h4.trans h22.symm)
                                                  · exact e15_20 (h15.trans h20.symm)
                                              · exact e1_18 (h1.trans h18.symm)
                                              · exact e2_18 (h2.trans h18.symm)
                                            · exact e1_15 (h1.trans h15.symm)
                                          · exact e10_28 (h10.trans h28.symm)
                                          · exact e2_28 (h2.trans h28.symm)
                                      · exact e13_24 (h13.trans h24.symm)
                                  · exact e10_15 (h10.trans h15.symm)
                                · exact e3_6 (h3.trans h6.symm)
                                · rcases f3 (col 13) with h13 | h13 | h13
                                  · rcases f3 (col 24) with h24 | h24 | h24
                                    · exact e13_24 (h13.trans h24.symm)
                                    · rcases f3 (col 17) with h17 | h17 | h17
                                      · exact e13_17 (h13.trans h17.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e4_22 (h4.trans h22.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · exact e2_18 (h2.trans h18.symm)
                                              · rcases f3 (col 20) with h20 | h20 | h20
                                                · exact e4_20 (h4.trans h20.symm)
                                                · exact e18_20 (h18.trans h20.symm)
                                                · exact e15_20 (h15.trans h20.symm)
                                              · exact e18_22 (h18.trans h22.symm)
                                          · exact e4_17 (h4.trans h17.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e22_25 (h22.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e2_30 (h2.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e4_30 (h4.trans h30.symm)
                                              · exact e3_25 (h3.trans h25.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · exact e4_22 (h4.trans h22.symm)
                                        · exact e2_24 (h2.trans h24.symm)
                                        · rcases f3 (col 30) with h30 | h30 | h30
                                          · exact e13_30 (h13.trans h30.symm)
                                          · rcases f3 (col 25) with h25 | h25 | h25
                                            · rcases f3 (col 22) with h22 | h22 | h22
                                              · exact e22_25 (h22.trans h25.symm)
                                              · exact e22_24 (h22.trans h24.symm)
                                              · rcases f3 (col 28) with h28 | h28 | h28
                                                · exact e25_28 (h25.trans h28.symm)
                                                · rcases f3 (col 1) with h1 | h1 | h1
                                                  · rcases f3 (col 4) with h4 | h4 | h4
                                                    · rcases f3 (col 18) with h18 | h18 | h18
                                                      · exact e1_18 (h1.trans h18.symm)
                                                      · rcases f3 (col 20) with h20 | h20 | h20
                                                        · exact e4_20 (h4.trans h20.symm)
                                                        · exact e18_20 (h18.trans h20.symm)
                                                        · exact e15_20 (h15.trans h20.symm)
                                                      · exact e2_18 (h2.trans h18.symm)
                                                    · exact e4_17 (h4.trans h17.symm)
                                                    · exact e4_22 (h4.trans h22.symm)
                                                  · exact e1_28 (h1.trans h28.symm)
                                                  · exact e1_15 (h1.trans h15.symm)
                                                · exact e2_28 (h2.trans h28.symm)
                                            · exact e25_30 (h25.trans h30.symm)
                                            · exact e3_25 (h3.trans h25.symm)
                                          · exact e2_30 (h2.trans h30.symm)
                                      · exact e15_17 (h15.trans h17.symm)
                                    · exact e3_24 (h3.trans h24.symm)
                                  · exact e13_23 (h13.trans h23.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e25_30 (h25.trans h30.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · exact e2_24 (h2.trans h24.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e22_25 (h22.trans h25.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · rcases f3 (col 4) with h4 | h4 | h4
                                              · rcases f3 (col 18) with h18 | h18 | h18
                                                · exact e2_18 (h2.trans h18.symm)
                                                · rcases f3 (col 20) with h20 | h20 | h20
                                                  · exact e4_20 (h4.trans h20.symm)
                                                  · exact e18_20 (h18.trans h20.symm)
                                                  · exact e15_20 (h15.trans h20.symm)
                                                · exact e18_22 (h18.trans h22.symm)
                                              · exact e4_30 (h4.trans h30.symm)
                                              · exact e4_22 (h4.trans h22.symm)
                                          · exact e3_24 (h3.trans h24.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · exact e25_28 (h25.trans h28.symm)
                                          · rcases f3 (col 1) with h1 | h1 | h1
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · exact e1_18 (h1.trans h18.symm)
                                              · rcases f3 (col 22) with h22 | h22 | h22
                                                · exact e22_25 (h22.trans h25.symm)
                                                · exact e18_22 (h18.trans h22.symm)
                                                · rcases f3 (col 4) with h4 | h4 | h4
                                                  · rcases f3 (col 20) with h20 | h20 | h20
                                                    · exact e4_20 (h4.trans h20.symm)
                                                    · exact e18_20 (h18.trans h20.symm)
                                                    · exact e15_20 (h15.trans h20.symm)
                                                  · exact e4_30 (h4.trans h30.symm)
                                                  · exact e4_22 (h4.trans h22.symm)
                                              · exact e2_18 (h2.trans h18.symm)
                                            · exact e1_28 (h1.trans h28.symm)
                                            · exact e1_15 (h1.trans h15.symm)
                                          · exact e2_28 (h2.trans h28.symm)
                                      · exact e13_30 (h13.trans h30.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · exact e2_30 (h2.trans h30.symm)
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e22_24 (h22.trans h24.symm)
                                            · exact e22_25 (h22.trans h25.symm)
                                            · rcases f3 (col 4) with h4 | h4 | h4
                                              · exact e4_30 (h4.trans h30.symm)
                                              · rcases f3 (col 18) with h18 | h18 | h18
                                                · rcases f3 (col 20) with h20 | h20 | h20
                                                  · exact e18_20 (h18.trans h20.symm)
                                                  · exact e4_20 (h4.trans h20.symm)
                                                  · exact e15_20 (h15.trans h20.symm)
                                                · exact e2_18 (h2.trans h18.symm)
                                                · exact e18_22 (h18.trans h22.symm)
                                              · exact e4_22 (h4.trans h22.symm)
                                          · exact e2_24 (h2.trans h24.symm)
                                          · exact e3_24 (h3.trans h24.symm)
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · rcases f3 (col 1) with h1 | h1 | h1
                                            · exact e1_28 (h1.trans h28.symm)
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · rcases f3 (col 22) with h22 | h22 | h22
                                                · exact e18_22 (h18.trans h22.symm)
                                                · exact e22_25 (h22.trans h25.symm)
                                                · rcases f3 (col 4) with h4 | h4 | h4
                                                  · exact e4_30 (h4.trans h30.symm)
                                                  · rcases f3 (col 20) with h20 | h20 | h20
                                                    · exact e18_20 (h18.trans h20.symm)
                                                    · exact e4_20 (h4.trans h20.symm)
                                                    · exact e15_20 (h15.trans h20.symm)
                                                  · exact e4_22 (h4.trans h22.symm)
                                              · exact e1_18 (h1.trans h18.symm)
                                              · exact e2_18 (h2.trans h18.symm)
                                            · exact e1_15 (h1.trans h15.symm)
                                          · exact e25_28 (h25.trans h28.symm)
                                          · exact e2_28 (h2.trans h28.symm)
                                      · exact e25_30 (h25.trans h30.symm)
                                      · exact e13_30 (h13.trans h30.symm)
                                    · exact e3_25 (h3.trans h25.symm)
                        · exact e12_23 (h12.trans h23.symm)
                      · exact e9_27 (h9.trans h27.symm)
                      · exact e8_27 (h8.trans h27.symm)
                  · exact e9_26 (h9.trans h26.symm)
              · rcases f3 (col 29) with h29 | h29 | h29
                · exact e21_29 (h21.trans h29.symm)
                · exact e5_29 (h5.trans h29.symm)
                · rcases f3 (col 23) with h23 | h23 | h23
                  · rcases f3 (col 12) with h12 | h12 | h12
                    · exact e12_23 (h12.trans h23.symm)
                    · exact e5_12 (h5.trans h12.symm)
                    · rcases f3 (col 9) with h9 | h9 | h9
                      · exact e0_9 (h0.trans h9.symm)
                      · rcases f3 (col 27) with h27 | h27 | h27
                        · exact e23_27 (h23.trans h27.symm)
                        · exact e9_27 (h9.trans h27.symm)
                        · exact e8_27 (h8.trans h27.symm)
                      · exact e9_12 (h9.trans h12.symm)
                  · rcases f3 (col 27) with h27 | h27 | h27
                    · rcases f3 (col 15) with h15 | h15 | h15
                      · rcases f3 (col 3) with h3 | h3 | h3
                        · rcases f3 (col 13) with h13 | h13 | h13
                          · rcases f3 (col 25) with h25 | h25 | h25
                            · exact e3_25 (h3.trans h25.symm)
                            · rcases f3 (col 30) with h30 | h30 | h30
                              · exact e13_30 (h13.trans h30.symm)
                              · exact e25_30 (h25.trans h30.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e2_28 (h2.trans h28.symm)
                                  · exact e25_28 (h25.trans h28.symm)
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · exact e1_15 (h1.trans h15.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e2_18 (h2.trans h18.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · exact e4_22 (h4.trans h22.symm)
                                          · rcases f3 (col 20) with h20 | h20 | h20
                                            · exact e15_20 (h15.trans h20.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                            · exact e18_20 (h18.trans h20.symm)
                                          · exact e4_30 (h4.trans h30.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                    · exact e1_28 (h1.trans h28.symm)
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e3_24 (h3.trans h24.symm)
                                  · exact e2_24 (h2.trans h24.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · rcases f3 (col 4) with h4 | h4 | h4
                                      · exact e4_22 (h4.trans h22.symm)
                                      · rcases f3 (col 18) with h18 | h18 | h18
                                        · exact e18_22 (h18.trans h22.symm)
                                        · exact e2_18 (h2.trans h18.symm)
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e15_20 (h15.trans h20.symm)
                                          · exact e4_20 (h4.trans h20.symm)
                                          · exact e18_20 (h18.trans h20.symm)
                                      · exact e4_30 (h4.trans h30.symm)
                                    · exact e22_25 (h22.trans h25.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                · exact e2_30 (h2.trans h30.symm)
                            · rcases f3 (col 30) with h30 | h30 | h30
                              · exact e13_30 (h13.trans h30.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e2_28 (h2.trans h28.symm)
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · exact e1_15 (h1.trans h15.symm)
                                    · exact e1_28 (h1.trans h28.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e2_18 (h2.trans h18.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · exact e4_22 (h4.trans h22.symm)
                                          · exact e4_30 (h4.trans h30.symm)
                                          · rcases f3 (col 20) with h20 | h20 | h20
                                            · exact e15_20 (h15.trans h20.symm)
                                            · exact e18_20 (h18.trans h20.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                  · exact e25_28 (h25.trans h28.symm)
                                · exact e2_30 (h2.trans h30.symm)
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e3_24 (h3.trans h24.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · rcases f3 (col 4) with h4 | h4 | h4
                                      · exact e4_22 (h4.trans h22.symm)
                                      · exact e4_30 (h4.trans h30.symm)
                                      · rcases f3 (col 18) with h18 | h18 | h18
                                        · exact e18_22 (h18.trans h22.symm)
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e15_20 (h15.trans h20.symm)
                                          · exact e18_20 (h18.trans h20.symm)
                                          · exact e4_20 (h4.trans h20.symm)
                                        · exact e2_18 (h2.trans h18.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · exact e22_25 (h22.trans h25.symm)
                                  · exact e2_24 (h2.trans h24.symm)
                              · exact e25_30 (h25.trans h30.symm)
                          · exact e13_23 (h13.trans h23.symm)
                          · rcases f3 (col 24) with h24 | h24 | h24
                            · exact e3_24 (h3.trans h24.symm)
                            · rcases f3 (col 17) with h17 | h17 | h17
                              · exact e15_17 (h15.trans h17.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e2_30 (h2.trans h30.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · exact e3_25 (h3.trans h25.symm)
                                    · exact e25_30 (h25.trans h30.symm)
                                    · rcases f3 (col 22) with h22 | h22 | h22
                                      · rcases f3 (col 28) with h28 | h28 | h28
                                        · exact e2_28 (h2.trans h28.symm)
                                        · rcases f3 (col 1) with h1 | h1 | h1
                                          · exact e1_15 (h1.trans h15.symm)
                                          · exact e1_28 (h1.trans h28.symm)
                                          · rcases f3 (col 4) with h4 | h4 | h4
                                            · exact e4_22 (h4.trans h22.symm)
                                            · exact e4_17 (h4.trans h17.symm)
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · exact e2_18 (h2.trans h18.symm)
                                              · rcases f3 (col 20) with h20 | h20 | h20
                                                · exact e15_20 (h15.trans h20.symm)
                                                · exact e18_20 (h18.trans h20.symm)
                                                · exact e4_20 (h4.trans h20.symm)
                                              · exact e1_18 (h1.trans h18.symm)
                                        · exact e25_28 (h25.trans h28.symm)
                                      · exact e22_24 (h22.trans h24.symm)
                                      · exact e22_25 (h22.trans h25.symm)
                                  · exact e13_30 (h13.trans h30.symm)
                                · exact e2_24 (h2.trans h24.symm)
                                · rcases f3 (col 4) with h4 | h4 | h4
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e4_22 (h4.trans h22.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · rcases f3 (col 25) with h25 | h25 | h25
                                      · exact e3_25 (h3.trans h25.symm)
                                      · rcases f3 (col 30) with h30 | h30 | h30
                                        · exact e4_30 (h4.trans h30.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                      · exact e22_25 (h22.trans h25.symm)
                                  · exact e4_17 (h4.trans h17.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e18_22 (h18.trans h22.symm)
                                      · rcases f3 (col 20) with h20 | h20 | h20
                                        · exact e15_20 (h15.trans h20.symm)
                                        · exact e18_20 (h18.trans h20.symm)
                                        · exact e4_20 (h4.trans h20.symm)
                                      · exact e2_18 (h2.trans h18.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · exact e4_22 (h4.trans h22.symm)
                              · exact e13_17 (h13.trans h17.symm)
                            · exact e13_24 (h13.trans h24.symm)
                        · exact e3_6 (h3.trans h6.symm)
                        · rcases f3 (col 10) with h10 | h10 | h10
                          · exact e10_15 (h10.trans h15.symm)
                          · rcases f3 (col 13) with h13 | h13 | h13
                            · rcases f3 (col 24) with h24 | h24 | h24
                              · exact e13_24 (h13.trans h24.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e2_28 (h2.trans h28.symm)
                                  · exact e10_28 (h10.trans h28.symm)
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · exact e1_15 (h1.trans h15.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e2_18 (h2.trans h18.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e15_20 (h15.trans h20.symm)
                                          · rcases f3 (col 4) with h4 | h4 | h4
                                            · exact e4_22 (h4.trans h22.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e22_25 (h22.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e2_30 (h2.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e4_30 (h4.trans h30.symm)
                                              · exact e3_25 (h3.trans h25.symm)
                                          · exact e18_20 (h18.trans h20.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                    · exact e1_28 (h1.trans h28.symm)
                                · exact e2_24 (h2.trans h24.symm)
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · exact e25_28 (h25.trans h28.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e13_30 (h13.trans h30.symm)
                                      · exact e25_30 (h25.trans h30.symm)
                                      · exact e2_30 (h2.trans h30.symm)
                                    · exact e3_25 (h3.trans h25.symm)
                                  · exact e10_28 (h10.trans h28.symm)
                                  · exact e2_28 (h2.trans h28.symm)
                              · exact e3_24 (h3.trans h24.symm)
                            · exact e13_23 (h13.trans h23.symm)
                            · rcases f3 (col 17) with h17 | h17 | h17
                              · exact e15_17 (h15.trans h17.symm)
                              · rcases f3 (col 4) with h4 | h4 | h4
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e4_30 (h4.trans h30.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · exact e25_28 (h25.trans h28.symm)
                                      · exact e10_28 (h10.trans h28.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 1) with h1 | h1 | h1
                                          · exact e1_15 (h1.trans h15.symm)
                                          · rcases f3 (col 18) with h18 | h18 | h18
                                            · exact e2_18 (h2.trans h18.symm)
                                            · exact e1_18 (h1.trans h18.symm)
                                            · rcases f3 (col 22) with h22 | h22 | h22
                                              · exact e4_22 (h4.trans h22.symm)
                                              · rcases f3 (col 24) with h24 | h24 | h24
                                                · exact e2_24 (h2.trans h24.symm)
                                                · exact e22_24 (h22.trans h24.symm)
                                                · exact e3_24 (h3.trans h24.symm)
                                              · exact e18_22 (h18.trans h22.symm)
                                          · exact e1_28 (h1.trans h28.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                        · exact e2_28 (h2.trans h28.symm)
                                    · exact e25_30 (h25.trans h30.symm)
                                    · exact e3_25 (h3.trans h25.symm)
                                  · exact e13_30 (h13.trans h30.symm)
                                · exact e4_17 (h4.trans h17.symm)
                                · rcases f3 (col 20) with h20 | h20 | h20
                                  · exact e15_20 (h15.trans h20.symm)
                                  · rcases f3 (col 18) with h18 | h18 | h18
                                    · rcases f3 (col 22) with h22 | h22 | h22
                                      · exact e18_22 (h18.trans h22.symm)
                                      · rcases f3 (col 25) with h25 | h25 | h25
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · exact e25_28 (h25.trans h28.symm)
                                          · exact e10_28 (h10.trans h28.symm)
                                          · rcases f3 (col 2) with h2 | h2 | h2
                                            · exact e2_18 (h2.trans h18.symm)
                                            · rcases f3 (col 30) with h30 | h30 | h30
                                              · exact e25_30 (h25.trans h30.symm)
                                              · exact e2_30 (h2.trans h30.symm)
                                              · exact e4_30 (h4.trans h30.symm)
                                            · exact e2_28 (h2.trans h28.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                        · exact e3_25 (h3.trans h25.symm)
                                      · exact e4_22 (h4.trans h22.symm)
                                    · exact e18_20 (h18.trans h20.symm)
                                    · rcases f3 (col 1) with h1 | h1 | h1
                                      · exact e1_15 (h1.trans h15.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · exact e2_24 (h2.trans h24.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e22_25 (h22.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e2_30 (h2.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e4_30 (h4.trans h30.symm)
                                              · exact e3_25 (h3.trans h25.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · exact e4_22 (h4.trans h22.symm)
                                          · exact e3_24 (h3.trans h24.symm)
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e22_24 (h22.trans h24.symm)
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                                · exact e4_30 (h4.trans h30.symm)
                                              · exact e22_25 (h22.trans h25.symm)
                                              · exact e3_25 (h3.trans h25.symm)
                                            · exact e4_22 (h4.trans h22.symm)
                                          · exact e2_24 (h2.trans h24.symm)
                                          · exact e3_24 (h3.trans h24.symm)
                                        · exact e2_18 (h2.trans h18.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                  · exact e4_20 (h4.trans h20.symm)
                              · exact e13_17 (h13.trans h17.symm)
                          · exact e3_10 (h3.trans h10.symm)
                      · exact e15_23 (h15.trans h23.symm)
                      · rcases f3 (col 3) with h3 | h3 | h3
                        · rcases f3 (col 10) with h10 | h10 | h10
                          · exact e3_10 (h3.trans h10.symm)
                          · rcases f3 (col 13) with h13 | h13 | h13
                            · rcases f3 (col 17) with h17 | h17 | h17
                              · exact e13_17 (h13.trans h17.symm)
                              · rcases f3 (col 4) with h4 | h4 | h4
                                · rcases f3 (col 20) with h20 | h20 | h20
                                  · exact e4_20 (h4.trans h20.symm)
                                  · rcases f3 (col 18) with h18 | h18 | h18
                                    · rcases f3 (col 1) with h1 | h1 | h1
                                      · exact e1_18 (h1.trans h18.symm)
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · exact e2_18 (h2.trans h18.symm)
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · exact e3_24 (h3.trans h24.symm)
                                          · exact e2_24 (h2.trans h24.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e4_22 (h4.trans h22.symm)
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e3_25 (h3.trans h25.symm)
                                              · exact e22_25 (h22.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e4_30 (h4.trans h30.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                        · rcases f3 (col 24) with h24 | h24 | h24
                                          · exact e3_24 (h3.trans h24.symm)
                                          · rcases f3 (col 22) with h22 | h22 | h22
                                            · exact e4_22 (h4.trans h22.symm)
                                            · exact e22_24 (h22.trans h24.symm)
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e3_25 (h3.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e4_30 (h4.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                              · exact e22_25 (h22.trans h25.symm)
                                          · exact e2_24 (h2.trans h24.symm)
                                      · exact e1_15 (h1.trans h15.symm)
                                    · exact e18_20 (h18.trans h20.symm)
                                    · rcases f3 (col 22) with h22 | h22 | h22
                                      · exact e4_22 (h4.trans h22.symm)
                                      · rcases f3 (col 25) with h25 | h25 | h25
                                        · exact e3_25 (h3.trans h25.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                        · rcases f3 (col 28) with h28 | h28 | h28
                                          · rcases f3 (col 2) with h2 | h2 | h2
                                            · exact e2_28 (h2.trans h28.symm)
                                            · rcases f3 (col 30) with h30 | h30 | h30
                                              · exact e4_30 (h4.trans h30.symm)
                                              · exact e2_30 (h2.trans h30.symm)
                                              · exact e25_30 (h25.trans h30.symm)
                                            · exact e2_18 (h2.trans h18.symm)
                                          · exact e10_28 (h10.trans h28.symm)
                                          · exact e25_28 (h25.trans h28.symm)
                                      · exact e18_22 (h18.trans h22.symm)
                                  · exact e15_20 (h15.trans h20.symm)
                                · exact e4_17 (h4.trans h17.symm)
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e13_30 (h13.trans h30.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · exact e3_25 (h3.trans h25.symm)
                                    · exact e25_30 (h25.trans h30.symm)
                                    · rcases f3 (col 28) with h28 | h28 | h28
                                      · rcases f3 (col 2) with h2 | h2 | h2
                                        · exact e2_28 (h2.trans h28.symm)
                                        · exact e2_30 (h2.trans h30.symm)
                                        · rcases f3 (col 1) with h1 | h1 | h1
                                          · exact e1_28 (h1.trans h28.symm)
                                          · rcases f3 (col 18) with h18 | h18 | h18
                                            · rcases f3 (col 22) with h22 | h22 | h22
                                              · exact e18_22 (h18.trans h22.symm)
                                              · rcases f3 (col 24) with h24 | h24 | h24
                                                · exact e3_24 (h3.trans h24.symm)
                                                · exact e22_24 (h22.trans h24.symm)
                                                · exact e2_24 (h2.trans h24.symm)
                                              · exact e4_22 (h4.trans h22.symm)
                                            · exact e1_18 (h1.trans h18.symm)
                                            · exact e2_18 (h2.trans h18.symm)
                                          · exact e1_15 (h1.trans h15.symm)
                                      · exact e10_28 (h10.trans h28.symm)
                                      · exact e25_28 (h25.trans h28.symm)
                                  · exact e4_30 (h4.trans h30.symm)
                              · exact e15_17 (h15.trans h17.symm)
                            · exact e13_23 (h13.trans h23.symm)
                            · rcases f3 (col 24) with h24 | h24 | h24
                              · exact e3_24 (h3.trans h24.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e2_28 (h2.trans h28.symm)
                                  · exact e10_28 (h10.trans h28.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · exact e3_25 (h3.trans h25.symm)
                                    · rcases f3 (col 30) with h30 | h30 | h30
                                      · exact e2_30 (h2.trans h30.symm)
                                      · exact e25_30 (h25.trans h30.symm)
                                      · exact e13_30 (h13.trans h30.symm)
                                    · exact e25_28 (h25.trans h28.symm)
                                · exact e2_24 (h2.trans h24.symm)
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · exact e1_28 (h1.trans h28.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · exact e18_22 (h18.trans h22.symm)
                                        · exact e22_24 (h22.trans h24.symm)
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e18_20 (h18.trans h20.symm)
                                          · rcases f3 (col 4) with h4 | h4 | h4
                                            · rcases f3 (col 25) with h25 | h25 | h25
                                              · exact e3_25 (h3.trans h25.symm)
                                              · rcases f3 (col 30) with h30 | h30 | h30
                                                · exact e4_30 (h4.trans h30.symm)
                                                · exact e25_30 (h25.trans h30.symm)
                                                · exact e2_30 (h2.trans h30.symm)
                                              · exact e22_25 (h22.trans h25.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                            · exact e4_22 (h4.trans h22.symm)
                                          · exact e15_20 (h15.trans h20.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                      · exact e2_18 (h2.trans h18.symm)
                                    · exact e1_15 (h1.trans h15.symm)
                                  · exact e10_28 (h10.trans h28.symm)
                                  · exact e2_28 (h2.trans h28.symm)
                              · exact e13_24 (h13.trans h24.symm)
                          · exact e10_15 (h10.trans h15.symm)
                        · exact e3_6 (h3.trans h6.symm)
                        · rcases f3 (col 13) with h13 | h13 | h13
                          · rcases f3 (col 24) with h24 | h24 | h24
                            · exact e13_24 (h13.trans h24.symm)
                            · rcases f3 (col 17) with h17 | h17 | h17
                              · exact e13_17 (h13.trans h17.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 4) with h4 | h4 | h4
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e4_22 (h4.trans h22.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e2_18 (h2.trans h18.symm)
                                      · rcases f3 (col 20) with h20 | h20 | h20
                                        · exact e4_20 (h4.trans h20.symm)
                                        · exact e18_20 (h18.trans h20.symm)
                                        · exact e15_20 (h15.trans h20.symm)
                                      · exact e18_22 (h18.trans h22.symm)
                                  · exact e4_17 (h4.trans h17.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · rcases f3 (col 25) with h25 | h25 | h25
                                      · exact e22_25 (h22.trans h25.symm)
                                      · rcases f3 (col 30) with h30 | h30 | h30
                                        · exact e2_30 (h2.trans h30.symm)
                                        · exact e25_30 (h25.trans h30.symm)
                                        · exact e4_30 (h4.trans h30.symm)
                                      · exact e3_25 (h3.trans h25.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · exact e4_22 (h4.trans h22.symm)
                                · exact e2_24 (h2.trans h24.symm)
                                · rcases f3 (col 30) with h30 | h30 | h30
                                  · exact e13_30 (h13.trans h30.symm)
                                  · rcases f3 (col 25) with h25 | h25 | h25
                                    · rcases f3 (col 22) with h22 | h22 | h22
                                      · exact e22_25 (h22.trans h25.symm)
                                      · exact e22_24 (h22.trans h24.symm)
                                      · rcases f3 (col 28) with h28 | h28 | h28
                                        · exact e25_28 (h25.trans h28.symm)
                                        · rcases f3 (col 1) with h1 | h1 | h1
                                          · rcases f3 (col 4) with h4 | h4 | h4
                                            · rcases f3 (col 18) with h18 | h18 | h18
                                              · exact e1_18 (h1.trans h18.symm)
                                              · rcases f3 (col 20) with h20 | h20 | h20
                                                · exact e4_20 (h4.trans h20.symm)
                                                · exact e18_20 (h18.trans h20.symm)
                                                · exact e15_20 (h15.trans h20.symm)
                                              · exact e2_18 (h2.trans h18.symm)
                                            · exact e4_17 (h4.trans h17.symm)
                                            · exact e4_22 (h4.trans h22.symm)
                                          · exact e1_28 (h1.trans h28.symm)
                                          · exact e1_15 (h1.trans h15.symm)
                                        · exact e2_28 (h2.trans h28.symm)
                                    · exact e25_30 (h25.trans h30.symm)
                                    · exact e3_25 (h3.trans h25.symm)
                                  · exact e2_30 (h2.trans h30.symm)
                              · exact e15_17 (h15.trans h17.symm)
                            · exact e3_24 (h3.trans h24.symm)
                          · exact e13_23 (h13.trans h23.symm)
                          · rcases f3 (col 25) with h25 | h25 | h25
                            · rcases f3 (col 30) with h30 | h30 | h30
                              · exact e25_30 (h25.trans h30.symm)
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · exact e2_24 (h2.trans h24.symm)
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e22_25 (h22.trans h25.symm)
                                    · exact e22_24 (h22.trans h24.symm)
                                    · rcases f3 (col 4) with h4 | h4 | h4
                                      · rcases f3 (col 18) with h18 | h18 | h18
                                        · exact e2_18 (h2.trans h18.symm)
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e4_20 (h4.trans h20.symm)
                                          · exact e18_20 (h18.trans h20.symm)
                                          · exact e15_20 (h15.trans h20.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                      · exact e4_30 (h4.trans h30.symm)
                                      · exact e4_22 (h4.trans h22.symm)
                                  · exact e3_24 (h3.trans h24.symm)
                                · exact e2_30 (h2.trans h30.symm)
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · exact e25_28 (h25.trans h28.symm)
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · exact e1_18 (h1.trans h18.symm)
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · exact e22_25 (h22.trans h25.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · rcases f3 (col 20) with h20 | h20 | h20
                                            · exact e4_20 (h4.trans h20.symm)
                                            · exact e18_20 (h18.trans h20.symm)
                                            · exact e15_20 (h15.trans h20.symm)
                                          · exact e4_30 (h4.trans h30.symm)
                                          · exact e4_22 (h4.trans h22.symm)
                                      · exact e2_18 (h2.trans h18.symm)
                                    · exact e1_28 (h1.trans h28.symm)
                                    · exact e1_15 (h1.trans h15.symm)
                                  · exact e2_28 (h2.trans h28.symm)
                              · exact e13_30 (h13.trans h30.symm)
                            · rcases f3 (col 30) with h30 | h30 | h30
                              · rcases f3 (col 2) with h2 | h2 | h2
                                · exact e2_30 (h2.trans h30.symm)
                                · rcases f3 (col 24) with h24 | h24 | h24
                                  · rcases f3 (col 22) with h22 | h22 | h22
                                    · exact e22_24 (h22.trans h24.symm)
                                    · exact e22_25 (h22.trans h25.symm)
                                    · rcases f3 (col 4) with h4 | h4 | h4
                                      · exact e4_30 (h4.trans h30.symm)
                                      · rcases f3 (col 18) with h18 | h18 | h18
                                        · rcases f3 (col 20) with h20 | h20 | h20
                                          · exact e18_20 (h18.trans h20.symm)
                                          · exact e4_20 (h4.trans h20.symm)
                                          · exact e15_20 (h15.trans h20.symm)
                                        · exact e2_18 (h2.trans h18.symm)
                                        · exact e18_22 (h18.trans h22.symm)
                                      · exact e4_22 (h4.trans h22.symm)
                                  · exact e2_24 (h2.trans h24.symm)
                                  · exact e3_24 (h3.trans h24.symm)
                                · rcases f3 (col 28) with h28 | h28 | h28
                                  · rcases f3 (col 1) with h1 | h1 | h1
                                    · exact e1_28 (h1.trans h28.symm)
                                    · rcases f3 (col 18) with h18 | h18 | h18
                                      · rcases f3 (col 22) with h22 | h22 | h22
                                        · exact e18_22 (h18.trans h22.symm)
                                        · exact e22_25 (h22.trans h25.symm)
                                        · rcases f3 (col 4) with h4 | h4 | h4
                                          · exact e4_30 (h4.trans h30.symm)
                                          · rcases f3 (col 20) with h20 | h20 | h20
                                            · exact e18_20 (h18.trans h20.symm)
                                            · exact e4_20 (h4.trans h20.symm)
                                            · exact e15_20 (h15.trans h20.symm)
                                          · exact e4_22 (h4.trans h22.symm)
                                      · exact e1_18 (h1.trans h18.symm)
                                      · exact e2_18 (h2.trans h18.symm)
                                    · exact e1_15 (h1.trans h15.symm)
                                  · exact e25_28 (h25.trans h28.symm)
                                  · exact e2_28 (h2.trans h28.symm)
                              · exact e25_30 (h25.trans h30.symm)
                              · exact e13_30 (h13.trans h30.symm)
                            · exact e3_25 (h3.trans h25.symm)
                    · exact e23_27 (h23.trans h27.symm)
                    · exact e8_27 (h8.trans h27.symm)
                  · exact e23_29 (h23.trans h29.symm)
              · exact e5_16 (h5.trans h16.symm)
          · exact e6_21 (h6.trans h21.symm)
          · exact e8_21 (h8.trans h21.symm)
        · exact e14_19 (h14.trans h19.symm)
    · exact e7_19 (h7.trans h19.symm)

theorem perm (σ : Fin 3 → Fin 3) (hσ : Function.Injective σ) (col : ℕ → Fin 3)
    (hc : ∀ e ∈ [(0, 6), (0, 8), (0, 9), (0, 14), (1, 15), (1, 18), (1, 28), (2, 18), (2, 24), (2, 28), (2, 30), (3, 6), (3, 10), (3, 24), (3, 25), (4, 17), (4, 20), (4, 22), (4, 30), (5, 11), (5, 12), (5, 16), (5, 26), (5, 29), (6, 19), (6, 21), (7, 8), (7, 11), (7, 16), (7, 19), (8, 21), (8, 27), (9, 12), (9, 26), (9, 27), (10, 15), (10, 28), (11, 14), (12, 23), (13, 17), (13, 23), (13, 24), (13, 30), (14, 19), (14, 26), (15, 17), (15, 20), (15, 23), (16, 21), (18, 20), (18, 22), (19, 27), (21, 29), (22, 24), (22, 25), (23, 27), (23, 29), (25, 28), (25, 30)], col e.1 ≠ col e.2) :
    ∀ e ∈ [(0, 6), (0, 8), (0, 9), (0, 14), (1, 15), (1, 18), (1, 28), (2, 18), (2, 24), (2, 28), (2, 30), (3, 6), (3, 10), (3, 24), (3, 25), (4, 17), (4, 20), (4, 22), (4, 30), (5, 11), (5, 12), (5, 16), (5, 26), (5, 29), (6, 19), (6, 21), (7, 8), (7, 11), (7, 16), (7, 19), (8, 21), (8, 27), (9, 12), (9, 26), (9, 27), (10, 15), (10, 28), (11, 14), (12, 23), (13, 17), (13, 23), (13, 24), (13, 30), (14, 19), (14, 26), (15, 17), (15, 20), (15, 23), (16, 21), (18, 20), (18, 22), (19, 27), (21, 29), (22, 24), (22, 25), (23, 27), (23, 29), (25, 28), (25, 30)], σ (col e.1) ≠ σ (col e.2) :=
  fun e he h => hc e he (hσ h)
end PEqualNP.Outside.L_lib_27370_aux

open PEqualNP.Outside.L_lib_27370_aux in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27370 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 8), (0, 9), (0, 14), (1, 15), (1, 18), (1, 28), (2, 18), (2, 24), (2, 28), (2, 30), (3, 6), (3, 10), (3, 24), (3, 25), (4, 17), (4, 20), (4, 22), (4, 30), (5, 11), (5, 12), (5, 16), (5, 26), (5, 29), (6, 19), (6, 21), (7, 8), (7, 11), (7, 16), (7, 19), (8, 21), (8, 27), (9, 12), (9, 26), (9, 27), (10, 15), (10, 28), (11, 14), (12, 23), (13, 17), (13, 23), (13, 24), (13, 30), (14, 19), (14, 26), (15, 17), (15, 20), (15, 23), (16, 21), (18, 20), (18, 22), (19, 27), (21, 29), (22, 24), (22, 25), (23, 27), (23, 29), (25, 28), (25, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, hc⟩
  subst hE
  have h06 : col 0 ≠ col 6 := hc (0, 6) (by simp)
  by_cases ha01 : col 0 = 0 ∧ col 6 = 1
  · exact key (fun n => (![0, 1, 2] : Fin 3 → Fin 3) (col n))
      (perm _ (by decide) col hc) (by simp [ha01.1]) (by simp [ha01.2])
  by_cases ha02 : col 0 = 0 ∧ col 6 = 2
  · exact key (fun n => (![0, 2, 1] : Fin 3 → Fin 3) (col n))
      (perm _ (by decide) col hc) (by simp [ha02.1]) (by simp [ha02.2])
  by_cases ha10 : col 0 = 1 ∧ col 6 = 0
  · exact key (fun n => (![1, 0, 2] : Fin 3 → Fin 3) (col n))
      (perm _ (by decide) col hc) (by simp [ha10.1]) (by simp [ha10.2])
  by_cases ha12 : col 0 = 1 ∧ col 6 = 2
  · exact key (fun n => (![2, 0, 1] : Fin 3 → Fin 3) (col n))
      (perm _ (by decide) col hc) (by simp [ha12.1]) (by simp [ha12.2])
  by_cases ha20 : col 0 = 2 ∧ col 6 = 0
  · exact key (fun n => (![1, 2, 0] : Fin 3 → Fin 3) (col n))
      (perm _ (by decide) col hc) (by simp [ha20.1]) (by simp [ha20.2])
  by_cases ha21 : col 0 = 2 ∧ col 6 = 1
  · exact key (fun n => (![2, 1, 0] : Fin 3 → Fin 3) (col n))
      (perm _ (by decide) col hc) (by simp [ha21.1]) (by simp [ha21.2])
  rcases f3 (col 0) with h0 | h0 | h0 <;> rcases f3 (col 6) with h6 | h6 | h6 <;> simp_all

