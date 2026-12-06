import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Cases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27379_aux

set_option maxHeartbeats 0 in
theorem key (col : ℕ → Fin 3) (h : ∀ e ∈ [(0, 2), (0, 9), (0, 28), (1, 5), (1, 17), (1, 25), (2, 12), (2, 15), (2, 22), (3, 8), (3, 20), (3, 25), (3, 30), (4, 7), (4, 8), (4, 20), (4, 22), (5, 22), (5, 24), (5, 26), (6, 9), (6, 22), (6, 28), (7, 14), (7, 21), (7, 29), (8, 18), (8, 29), (9, 15), (9, 19), (9, 27), (10, 11), (10, 13), (10, 17), (11, 14), (11, 21), (11, 30), (12, 19), (12, 27), (12, 28), (13, 20), (13, 30), (13, 31), (14, 24), (14, 27), (15, 16), (16, 19), (16, 22), (16, 28), (17, 18), (17, 21), (17, 26), (17, 29), (17, 31), (18, 25), (20, 23), (22, 23), (23, 26), (23, 31), (24, 25), (24, 30)], col e.1 ≠ col e.2)
    (ha : col 9 = 0) (hb : col 19 = 1) : False := by
  have f : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have e_0_2 : col 0 ≠ col 2 := h (0, 2) (by simp)
  have e_0_9 : col 0 ≠ col 9 := h (0, 9) (by simp)
  have e_0_28 : col 0 ≠ col 28 := h (0, 28) (by simp)
  have e_1_5 : col 1 ≠ col 5 := h (1, 5) (by simp)
  have e_1_17 : col 1 ≠ col 17 := h (1, 17) (by simp)
  have e_1_25 : col 1 ≠ col 25 := h (1, 25) (by simp)
  have e_2_12 : col 2 ≠ col 12 := h (2, 12) (by simp)
  have e_2_15 : col 2 ≠ col 15 := h (2, 15) (by simp)
  have e_2_22 : col 2 ≠ col 22 := h (2, 22) (by simp)
  have e_3_8 : col 3 ≠ col 8 := h (3, 8) (by simp)
  have e_3_20 : col 3 ≠ col 20 := h (3, 20) (by simp)
  have e_3_25 : col 3 ≠ col 25 := h (3, 25) (by simp)
  have e_3_30 : col 3 ≠ col 30 := h (3, 30) (by simp)
  have e_4_7 : col 4 ≠ col 7 := h (4, 7) (by simp)
  have e_4_8 : col 4 ≠ col 8 := h (4, 8) (by simp)
  have e_4_20 : col 4 ≠ col 20 := h (4, 20) (by simp)
  have e_4_22 : col 4 ≠ col 22 := h (4, 22) (by simp)
  have e_5_22 : col 5 ≠ col 22 := h (5, 22) (by simp)
  have e_5_24 : col 5 ≠ col 24 := h (5, 24) (by simp)
  have e_5_26 : col 5 ≠ col 26 := h (5, 26) (by simp)
  have e_6_9 : col 6 ≠ col 9 := h (6, 9) (by simp)
  have e_6_22 : col 6 ≠ col 22 := h (6, 22) (by simp)
  have e_6_28 : col 6 ≠ col 28 := h (6, 28) (by simp)
  have e_7_14 : col 7 ≠ col 14 := h (7, 14) (by simp)
  have e_7_21 : col 7 ≠ col 21 := h (7, 21) (by simp)
  have e_7_29 : col 7 ≠ col 29 := h (7, 29) (by simp)
  have e_8_18 : col 8 ≠ col 18 := h (8, 18) (by simp)
  have e_8_29 : col 8 ≠ col 29 := h (8, 29) (by simp)
  have e_9_15 : col 9 ≠ col 15 := h (9, 15) (by simp)
  have e_9_19 : col 9 ≠ col 19 := h (9, 19) (by simp)
  have e_9_27 : col 9 ≠ col 27 := h (9, 27) (by simp)
  have e_10_11 : col 10 ≠ col 11 := h (10, 11) (by simp)
  have e_10_13 : col 10 ≠ col 13 := h (10, 13) (by simp)
  have e_10_17 : col 10 ≠ col 17 := h (10, 17) (by simp)
  have e_11_14 : col 11 ≠ col 14 := h (11, 14) (by simp)
  have e_11_21 : col 11 ≠ col 21 := h (11, 21) (by simp)
  have e_11_30 : col 11 ≠ col 30 := h (11, 30) (by simp)
  have e_12_19 : col 12 ≠ col 19 := h (12, 19) (by simp)
  have e_12_27 : col 12 ≠ col 27 := h (12, 27) (by simp)
  have e_12_28 : col 12 ≠ col 28 := h (12, 28) (by simp)
  have e_13_20 : col 13 ≠ col 20 := h (13, 20) (by simp)
  have e_13_30 : col 13 ≠ col 30 := h (13, 30) (by simp)
  have e_13_31 : col 13 ≠ col 31 := h (13, 31) (by simp)
  have e_14_24 : col 14 ≠ col 24 := h (14, 24) (by simp)
  have e_14_27 : col 14 ≠ col 27 := h (14, 27) (by simp)
  have e_15_16 : col 15 ≠ col 16 := h (15, 16) (by simp)
  have e_16_19 : col 16 ≠ col 19 := h (16, 19) (by simp)
  have e_16_22 : col 16 ≠ col 22 := h (16, 22) (by simp)
  have e_16_28 : col 16 ≠ col 28 := h (16, 28) (by simp)
  have e_17_18 : col 17 ≠ col 18 := h (17, 18) (by simp)
  have e_17_21 : col 17 ≠ col 21 := h (17, 21) (by simp)
  have e_17_26 : col 17 ≠ col 26 := h (17, 26) (by simp)
  have e_17_29 : col 17 ≠ col 29 := h (17, 29) (by simp)
  have e_17_31 : col 17 ≠ col 31 := h (17, 31) (by simp)
  have e_18_25 : col 18 ≠ col 25 := h (18, 25) (by simp)
  have e_20_23 : col 20 ≠ col 23 := h (20, 23) (by simp)
  have e_22_23 : col 22 ≠ col 23 := h (22, 23) (by simp)
  have e_23_26 : col 23 ≠ col 26 := h (23, 26) (by simp)
  have e_23_31 : col 23 ≠ col 31 := h (23, 31) (by simp)
  have e_24_25 : col 24 ≠ col 25 := h (24, 25) (by simp)
  have e_24_30 : col 24 ≠ col 30 := h (24, 30) (by simp)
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
  subst ha hb
  rcases f c12 with rfl | rfl | rfl <;> try contradiction
  · skip
    rcases f c2 with rfl | rfl | rfl <;> try contradiction
    · skip
      rcases f c0 with rfl | rfl | rfl <;> try contradiction
      · skip
        rcases f c28 with rfl | rfl | rfl <;> try contradiction
        · skip
          rcases f c6 with rfl | rfl | rfl <;> try contradiction
          · skip
            rcases f c22 with rfl | rfl | rfl <;> try contradiction
            · skip
              rcases f c15 with rfl | rfl | rfl <;> try contradiction
              · skip
                rcases f c16 with rfl | rfl | rfl <;> try contradiction
    · skip
      rcases f c0 with rfl | rfl | rfl <;> try contradiction
      · skip
        rcases f c28 with rfl | rfl | rfl <;> try contradiction
        · skip
          rcases f c16 with rfl | rfl | rfl <;> try contradiction
          · skip
            rcases f c22 with rfl | rfl | rfl <;> try contradiction
            · skip
              rcases f c6 with rfl | rfl | rfl <;> try contradiction
  · skip
    rcases f c27 with rfl | rfl | rfl <;> try contradiction
    · skip
      rcases f c2 with rfl | rfl | rfl <;> try contradiction
      · skip
        rcases f c22 with rfl | rfl | rfl <;> try contradiction
        · skip
          rcases f c6 with rfl | rfl | rfl <;> try contradiction
          · skip
            rcases f c4 with rfl | rfl | rfl <;> try contradiction
            · skip
              rcases f c5 with rfl | rfl | rfl <;> try contradiction
              · skip
                rcases f c7 with rfl | rfl | rfl <;> try contradiction
                · skip
                  rcases f c8 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c3 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c23 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c24 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c25 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c30 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c1 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c25 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c30 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c1 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c20 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c26 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c17 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c18 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c21 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c1 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c21 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c20 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c24 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c14 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c25 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c24 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c25 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c18 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c31 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c14 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c11 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c25 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c29 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c17 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c1 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c18 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c25 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c3 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                                · skip
                                                  rcases f c31 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c1 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c21 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c26 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c3 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c31 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c10 with rfl | rfl | rfl <;> try contradiction
                · skip
                  rcases f c14 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c8 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c29 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c17 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c1 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c21 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c26 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c3 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c11 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c1 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c18 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c3 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c31 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c3 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c11 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c21 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c24 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c31 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c24 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c31 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c20 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c23 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c11 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c21 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c31 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c30 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c18 with rfl | rfl | rfl <;> try contradiction
              · skip
                rcases f c7 with rfl | rfl | rfl <;> try contradiction
                · skip
                  rcases f c8 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c3 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c23 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c26 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c17 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c1 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c18 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c18 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c21 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c29 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c14 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c20 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c17 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c18 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c30 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c30 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c24 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c20 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c24 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c31 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c24 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c25 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c1 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c21 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c25 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c1 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c29 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c17 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c1 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c18 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c26 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c23 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c3 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c14 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c21 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c3 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c11 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c30 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c31 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c30 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c14 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c20 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c23 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                · skip
                  rcases f c14 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c24 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c8 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c29 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c17 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c1 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c3 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c31 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c18 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c3 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c31 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c3 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c25 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c30 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c11 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c20 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c23 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c26 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
            · skip
              rcases f c5 with rfl | rfl | rfl <;> try contradiction
              · skip
                rcases f c7 with rfl | rfl | rfl <;> try contradiction
                · skip
                  rcases f c14 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c24 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c8 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c3 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c20 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c23 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c26 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c30 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c25 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c30 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c11 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c29 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c17 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c18 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c3 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c31 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c1 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c3 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c31 with rfl | rfl | rfl <;> try contradiction
                · skip
                  rcases f c8 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c29 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c17 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c21 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c3 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c20 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c23 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c11 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c30 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c14 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c30 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c31 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c1 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c18 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c26 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c23 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c3 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c14 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c3 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c20 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c24 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c25 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c1 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c25 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c1 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c21 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c24 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c31 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c23 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c20 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c30 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c24 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c17 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c30 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c18 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c26 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c17 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c18 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c21 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c29 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c10 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c1 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c18 with rfl | rfl | rfl <;> try contradiction
              · skip
                rcases f c7 with rfl | rfl | rfl <;> try contradiction
                · skip
                  rcases f c14 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c8 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c3 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c20 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c23 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c11 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c30 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c18 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c21 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c18 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c11 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c24 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c31 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c21 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c24 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c31 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c29 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c17 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c1 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c18 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c25 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c3 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c31 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c1 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c21 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c26 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c3 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c11 with rfl | rfl | rfl <;> try contradiction
                · skip
                  rcases f c8 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c29 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c17 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c1 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c21 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c26 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c3 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c10 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c31 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c1 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c18 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c25 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c3 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c20 with rfl | rfl | rfl <;> try contradiction
                                            · skip
                                              rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                              · skip
                                                rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                                · skip
                                                  rcases f c31 with rfl | rfl | rfl <;> try contradiction
                  · skip
                    rcases f c3 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c20 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c13 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c24 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c14 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c11 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c31 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c25 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c18 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c26 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c23 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c31 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c21 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c30 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c24 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c14 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c1 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c25 with rfl | rfl | rfl <;> try contradiction
                    · skip
                      rcases f c23 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c20 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c26 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c17 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c1 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c21 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c18 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c25 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c24 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c30 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c21 with rfl | rfl | rfl <;> try contradiction
                      · skip
                        rcases f c24 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c25 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c30 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c1 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c14 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
                        · skip
                          rcases f c25 with rfl | rfl | rfl <;> try contradiction
                          · skip
                            rcases f c30 with rfl | rfl | rfl <;> try contradiction
                            · skip
                              rcases f c1 with rfl | rfl | rfl <;> try contradiction
                              · skip
                                rcases f c18 with rfl | rfl | rfl <;> try contradiction
                                · skip
                                  rcases f c17 with rfl | rfl | rfl <;> try contradiction
                                  · skip
                                    rcases f c21 with rfl | rfl | rfl <;> try contradiction
                                    · skip
                                      rcases f c11 with rfl | rfl | rfl <;> try contradiction
                                      · skip
                                        rcases f c10 with rfl | rfl | rfl <;> try contradiction
                                        · skip
                                          rcases f c13 with rfl | rfl | rfl <;> try contradiction
                                          · skip
                                            rcases f c31 with rfl | rfl | rfl <;> try contradiction
        · skip
          rcases f c16 with rfl | rfl | rfl <;> try contradiction
          · skip
            rcases f c28 with rfl | rfl | rfl <;> try contradiction
            · skip
              rcases f c6 with rfl | rfl | rfl <;> try contradiction
      · skip
        rcases f c0 with rfl | rfl | rfl <;> try contradiction
        · skip
          rcases f c15 with rfl | rfl | rfl <;> try contradiction
          · skip
            rcases f c16 with rfl | rfl | rfl <;> try contradiction
            · skip
              rcases f c22 with rfl | rfl | rfl <;> try contradiction
              · skip
                rcases f c6 with rfl | rfl | rfl <;> try contradiction
                · skip
                  rcases f c28 with rfl | rfl | rfl <;> try contradiction

end PEqualNP.Outside.L_lib_27379_aux

theorem PEqualNP.Outside.L_lib_27379 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 9), (0, 28), (1, 5), (1, 17), (1, 25), (2, 12), (2, 15), (2, 22), (3, 8), (3, 20), (3, 25), (3, 30), (4, 7), (4, 8), (4, 20), (4, 22), (5, 22), (5, 24), (5, 26), (6, 9), (6, 22), (6, 28), (7, 14), (7, 21), (7, 29), (8, 18), (8, 29), (9, 15), (9, 19), (9, 27), (10, 11), (10, 13), (10, 17), (11, 14), (11, 21), (11, 30), (12, 19), (12, 27), (12, 28), (13, 20), (13, 30), (13, 31), (14, 24), (14, 27), (15, 16), (16, 19), (16, 22), (16, 28), (17, 18), (17, 21), (17, 26), (17, 29), (17, 31), (18, 25), (20, 23), (22, 23), (23, 26), (23, 31), (24, 25), (24, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have hab : col 9 ≠ col 19 := h (9, 19) (by simp)
  have f : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases f (col 9) with ha | ha | ha <;> rcases f (col 19) with hb | hb | hb
  · exact hab (ha.trans hb.symm)
  · have inj : ∀ x y : Fin 3, (![0, 1, 2] : Fin 3 → Fin 3) x = (![0, 1, 2] : Fin 3 → Fin 3) y → x = y := by decide
    exact PEqualNP.Outside.L_lib_27379_aux.key (fun n => (![0, 1, 2] : Fin 3 → Fin 3) (col n))
      (fun e he heq => h e he (inj _ _ heq)) (by simp [ha]) (by simp [hb])
  · have inj : ∀ x y : Fin 3, (![0, 2, 1] : Fin 3 → Fin 3) x = (![0, 2, 1] : Fin 3 → Fin 3) y → x = y := by decide
    exact PEqualNP.Outside.L_lib_27379_aux.key (fun n => (![0, 2, 1] : Fin 3 → Fin 3) (col n))
      (fun e he heq => h e he (inj _ _ heq)) (by simp [ha]) (by simp [hb])
  · have inj : ∀ x y : Fin 3, (![1, 0, 2] : Fin 3 → Fin 3) x = (![1, 0, 2] : Fin 3 → Fin 3) y → x = y := by decide
    exact PEqualNP.Outside.L_lib_27379_aux.key (fun n => (![1, 0, 2] : Fin 3 → Fin 3) (col n))
      (fun e he heq => h e he (inj _ _ heq)) (by simp [ha]) (by simp [hb])
  · exact hab (ha.trans hb.symm)
  · have inj : ∀ x y : Fin 3, (![2, 0, 1] : Fin 3 → Fin 3) x = (![2, 0, 1] : Fin 3 → Fin 3) y → x = y := by decide
    exact PEqualNP.Outside.L_lib_27379_aux.key (fun n => (![2, 0, 1] : Fin 3 → Fin 3) (col n))
      (fun e he heq => h e he (inj _ _ heq)) (by simp [ha]) (by simp [hb])
  · have inj : ∀ x y : Fin 3, (![1, 2, 0] : Fin 3 → Fin 3) x = (![1, 2, 0] : Fin 3 → Fin 3) y → x = y := by decide
    exact PEqualNP.Outside.L_lib_27379_aux.key (fun n => (![1, 2, 0] : Fin 3 → Fin 3) (col n))
      (fun e he heq => h e he (inj _ _ heq)) (by simp [ha]) (by simp [hb])
  · have inj : ∀ x y : Fin 3, (![2, 1, 0] : Fin 3 → Fin 3) x = (![2, 1, 0] : Fin 3 → Fin 3) y → x = y := by decide
    exact PEqualNP.Outside.L_lib_27379_aux.key (fun n => (![2, 1, 0] : Fin 3 → Fin 3) (col n))
      (fun e he heq => h e he (inj _ _ heq)) (by simp [ha]) (by simp [hb])
  · exact hab (ha.trans hb.symm)
