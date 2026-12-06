import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27384_aux

theorem fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

theorem relabel_inj : ∀ a b x y : Fin 3, a ≠ b →
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) =
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) → x = y := by
  decide

set_option maxHeartbeats 0 in
theorem key (col : ℕ → Fin 3)
    (h : ∀ e ∈ ([(0, 10), (0, 15), (0, 27), (1, 2), (1, 23), (1, 26), (1, 30), (2, 16), (2, 22), (3, 12), (3, 13), (3, 19), (3, 21), (4, 9), (4, 10), (4, 13), (4, 24), (5, 9), (5, 22), (5, 24), (6, 12), (6, 14), (6, 16), (6, 28), (7, 12), (7, 13), (7, 14), (7, 24), (8, 15), (8, 26), (8, 30), (8, 31), (9, 23), (9, 30), (10, 20), (10, 30), (10, 31), (11, 15), (11, 19), (11, 21), (11, 31), (12, 29), (13, 20), (14, 17), (14, 18), (15, 25), (15, 28), (16, 18), (16, 26), (17, 22), (17, 24), (18, 22), (19, 27), (19, 29), (20, 21), (20, 27), (21, 25), (22, 23), (25, 27), (25, 29), (26, 28), (27, 31), (28, 29)] : List (ℕ × ℕ)), col e.1 ≠ col e.2)
    (h25 : col 25 = 0) (h27 : col 27 = 1) : False := by
  have e0 : col 0 ≠ col 10 := h (0, 10) (by simp)
  have e1 : col 0 ≠ col 15 := h (0, 15) (by simp)
  have e2 : col 0 ≠ col 27 := h (0, 27) (by simp)
  have e3 : col 1 ≠ col 2 := h (1, 2) (by simp)
  have e4 : col 1 ≠ col 23 := h (1, 23) (by simp)
  have e5 : col 1 ≠ col 26 := h (1, 26) (by simp)
  have e6 : col 1 ≠ col 30 := h (1, 30) (by simp)
  have e7 : col 2 ≠ col 16 := h (2, 16) (by simp)
  have e8 : col 2 ≠ col 22 := h (2, 22) (by simp)
  have e9 : col 3 ≠ col 12 := h (3, 12) (by simp)
  have e10 : col 3 ≠ col 13 := h (3, 13) (by simp)
  have e11 : col 3 ≠ col 19 := h (3, 19) (by simp)
  have e12 : col 3 ≠ col 21 := h (3, 21) (by simp)
  have e13 : col 4 ≠ col 9 := h (4, 9) (by simp)
  have e14 : col 4 ≠ col 10 := h (4, 10) (by simp)
  have e15 : col 4 ≠ col 13 := h (4, 13) (by simp)
  have e16 : col 4 ≠ col 24 := h (4, 24) (by simp)
  have e17 : col 5 ≠ col 9 := h (5, 9) (by simp)
  have e18 : col 5 ≠ col 22 := h (5, 22) (by simp)
  have e19 : col 5 ≠ col 24 := h (5, 24) (by simp)
  have e20 : col 6 ≠ col 12 := h (6, 12) (by simp)
  have e21 : col 6 ≠ col 14 := h (6, 14) (by simp)
  have e22 : col 6 ≠ col 16 := h (6, 16) (by simp)
  have e23 : col 6 ≠ col 28 := h (6, 28) (by simp)
  have e24 : col 7 ≠ col 12 := h (7, 12) (by simp)
  have e25 : col 7 ≠ col 13 := h (7, 13) (by simp)
  have e26 : col 7 ≠ col 14 := h (7, 14) (by simp)
  have e27 : col 7 ≠ col 24 := h (7, 24) (by simp)
  have e28 : col 8 ≠ col 15 := h (8, 15) (by simp)
  have e29 : col 8 ≠ col 26 := h (8, 26) (by simp)
  have e30 : col 8 ≠ col 30 := h (8, 30) (by simp)
  have e31 : col 8 ≠ col 31 := h (8, 31) (by simp)
  have e32 : col 9 ≠ col 23 := h (9, 23) (by simp)
  have e33 : col 9 ≠ col 30 := h (9, 30) (by simp)
  have e34 : col 10 ≠ col 20 := h (10, 20) (by simp)
  have e35 : col 10 ≠ col 30 := h (10, 30) (by simp)
  have e36 : col 10 ≠ col 31 := h (10, 31) (by simp)
  have e37 : col 11 ≠ col 15 := h (11, 15) (by simp)
  have e38 : col 11 ≠ col 19 := h (11, 19) (by simp)
  have e39 : col 11 ≠ col 21 := h (11, 21) (by simp)
  have e40 : col 11 ≠ col 31 := h (11, 31) (by simp)
  have e41 : col 12 ≠ col 29 := h (12, 29) (by simp)
  have e42 : col 13 ≠ col 20 := h (13, 20) (by simp)
  have e43 : col 14 ≠ col 17 := h (14, 17) (by simp)
  have e44 : col 14 ≠ col 18 := h (14, 18) (by simp)
  have e45 : col 15 ≠ col 25 := h (15, 25) (by simp)
  have e46 : col 15 ≠ col 28 := h (15, 28) (by simp)
  have e47 : col 16 ≠ col 18 := h (16, 18) (by simp)
  have e48 : col 16 ≠ col 26 := h (16, 26) (by simp)
  have e49 : col 17 ≠ col 22 := h (17, 22) (by simp)
  have e50 : col 17 ≠ col 24 := h (17, 24) (by simp)
  have e51 : col 18 ≠ col 22 := h (18, 22) (by simp)
  have e52 : col 19 ≠ col 27 := h (19, 27) (by simp)
  have e53 : col 19 ≠ col 29 := h (19, 29) (by simp)
  have e54 : col 20 ≠ col 21 := h (20, 21) (by simp)
  have e55 : col 20 ≠ col 27 := h (20, 27) (by simp)
  have e56 : col 21 ≠ col 25 := h (21, 25) (by simp)
  have e57 : col 22 ≠ col 23 := h (22, 23) (by simp)
  have e58 : col 25 ≠ col 27 := h (25, 27) (by simp)
  have e59 : col 25 ≠ col 29 := h (25, 29) (by simp)
  have e60 : col 26 ≠ col 28 := h (26, 28) (by simp)
  have e61 : col 27 ≠ col 31 := h (27, 31) (by simp)
  have e62 : col 28 ≠ col 29 := h (28, 29) (by simp)
  clear h
  rcases fin3 (col 0) with h0 | h0 | h0
  · skip
    rcases fin3 (col 10) with h10 | h10 | h10
    · exact absurd (h0.trans h10.symm) e0
    · skip
      rcases fin3 (col 19) with h19 | h19 | h19
      · skip
        rcases fin3 (col 3) with h3 | h3 | h3
        · exact absurd (h3.trans h19.symm) e11
        · skip
          rcases fin3 (col 21) with h21 | h21 | h21
          · exact absurd (h21.trans h25.symm) e56
          · exact absurd (h3.trans h21.symm) e12
          · skip
            rcases fin3 (col 11) with h11 | h11 | h11
            · exact absurd (h11.trans h19.symm) e38
            · skip
              rcases fin3 (col 15) with h15 | h15 | h15
              · exact absurd (h0.trans h15.symm) e1
              · exact absurd (h11.trans h15.symm) e37
              · skip
                rcases fin3 (col 20) with h20 | h20 | h20
                · skip
                  rcases fin3 (col 13) with h13 | h13 | h13
                  · exact absurd (h13.trans h20.symm) e42
                  · exact absurd (h3.trans h13.symm) e10
                  · skip
                    rcases fin3 (col 4) with h4 | h4 | h4
                    · skip
                      rcases fin3 (col 24) with h24 | h24 | h24
                      · exact absurd (h4.trans h24.symm) e16
                      · skip
                        rcases fin3 (col 7) with h7 | h7 | h7
                        · skip
                          rcases fin3 (col 12) with h12 | h12 | h12
                          · exact absurd (h7.trans h12.symm) e24
                          · exact absurd (h3.trans h12.symm) e9
                          · skip
                            rcases fin3 (col 29) with h29 | h29 | h29
                            · exact absurd (h25.trans h29.symm) e59
                            · skip
                              rcases fin3 (col 28) with h28 | h28 | h28
                              · skip
                                rcases fin3 (col 6) with h6 | h6 | h6
                                · exact absurd (h6.trans h28.symm) e23
                                · skip
                                  rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact absurd (h7.trans h14.symm) e26
                                  · exact absurd (h6.trans h14.symm) e21
                                  · skip
                                    rcases fin3 (col 17) with h17 | h17 | h17
                                    · skip
                                      rcases fin3 (col 1) with h1 | h1 | h1
                                      · skip
                                        rcases fin3 (col 30) with h30 | h30 | h30
                                        · exact absurd (h1.trans h30.symm) e6
                                        · exact absurd (h10.trans h30.symm) e35
                                        · skip
                                          rcases fin3 (col 9) with h9 | h9 | h9
                                          · exact absurd (h4.trans h9.symm) e13
                                          · skip
                                            rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact absurd (h1.trans h23.symm) e4
                                            · exact absurd (h9.trans h23.symm) e32
                                            · skip
                                              rcases fin3 (col 22) with h22 | h22 | h22
                                              · exact absurd (h17.trans h22.symm) e49
                                              · skip
                                                rcases fin3 (col 2) with h2 | h2 | h2
                                                · exact absurd (h1.trans h2.symm) e3
                                                · exact absurd (h2.trans h22.symm) e8
                                                · skip
                                                  rcases fin3 (col 16) with h16 | h16 | h16
                                                  · skip
                                                    rcases fin3 (col 18) with h18 | h18 | h18
                                                    · exact absurd (h16.trans h18.symm) e47
                                                    · exact absurd (h18.trans h22.symm) e51
                                                    · exact absurd (h14.trans h18.symm) e44
                                                  · exact absurd (h6.trans h16.symm) e22
                                                  · exact absurd (h2.trans h16.symm) e7
                                              · exact absurd (h22.trans h23.symm) e57
                                          · exact absurd (h9.trans h30.symm) e33
                                      · skip
                                        rcases fin3 (col 26) with h26 | h26 | h26
                                        · exact absurd (h26.trans h28.symm) e60
                                        · exact absurd (h1.trans h26.symm) e5
                                        · skip
                                          rcases fin3 (col 16) with h16 | h16 | h16
                                          · skip
                                            rcases fin3 (col 2) with h2 | h2 | h2
                                            · exact absurd (h2.trans h16.symm) e7
                                            · exact absurd (h1.trans h2.symm) e3
                                            · skip
                                              rcases fin3 (col 18) with h18 | h18 | h18
                                              · exact absurd (h16.trans h18.symm) e47
                                              · skip
                                                rcases fin3 (col 22) with h22 | h22 | h22
                                                · exact absurd (h17.trans h22.symm) e49
                                                · exact absurd (h18.trans h22.symm) e51
                                                · exact absurd (h2.trans h22.symm) e8
                                              · exact absurd (h14.trans h18.symm) e44
                                          · exact absurd (h6.trans h16.symm) e22
                                          · exact absurd (h16.trans h26.symm) e48
                                      · skip
                                        rcases fin3 (col 26) with h26 | h26 | h26
                                        · exact absurd (h26.trans h28.symm) e60
                                        · skip
                                          rcases fin3 (col 8) with h8 | h8 | h8
                                          · skip
                                            rcases fin3 (col 30) with h30 | h30 | h30
                                            · exact absurd (h8.trans h30.symm) e30
                                            · exact absurd (h10.trans h30.symm) e35
                                            · exact absurd (h1.trans h30.symm) e6
                                          · exact absurd (h8.trans h26.symm) e29
                                          · exact absurd (h8.trans h15.symm) e28
                                        · exact absurd (h1.trans h26.symm) e5
                                    · exact absurd (h17.trans h24.symm) e50
                                    · exact absurd (h14.trans h17.symm) e43
                                · exact absurd (h6.trans h12.symm) e20
                              · exact absurd (h28.trans h29.symm) e62
                              · exact absurd (h15.trans h28.symm) e46
                            · exact absurd (h12.trans h29.symm) e41
                        · exact absurd (h7.trans h24.symm) e27
                        · exact absurd (h7.trans h13.symm) e25
                      · skip
                        rcases fin3 (col 26) with h26 | h26 | h26
                        · skip
                          rcases fin3 (col 8) with h8 | h8 | h8
                          · exact absurd (h8.trans h26.symm) e29
                          · skip
                            rcases fin3 (col 28) with h28 | h28 | h28
                            · exact absurd (h26.trans h28.symm) e60
                            · skip
                              rcases fin3 (col 29) with h29 | h29 | h29
                              · exact absurd (h25.trans h29.symm) e59
                              · exact absurd (h28.trans h29.symm) e62
                              · skip
                                rcases fin3 (col 12) with h12 | h12 | h12
                                · skip
                                  rcases fin3 (col 6) with h6 | h6 | h6
                                  · exact absurd (h6.trans h12.symm) e20
                                  · exact absurd (h6.trans h28.symm) e23
                                  · skip
                                    rcases fin3 (col 7) with h7 | h7 | h7
                                    · exact absurd (h7.trans h12.symm) e24
                                    · skip
                                      rcases fin3 (col 14) with h14 | h14 | h14
                                      · skip
                                        rcases fin3 (col 16) with h16 | h16 | h16
                                        · exact absurd (h16.trans h26.symm) e48
                                        · skip
                                          rcases fin3 (col 17) with h17 | h17 | h17
                                          · exact absurd (h14.trans h17.symm) e43
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · exact absurd (h14.trans h18.symm) e44
                                            · exact absurd (h16.trans h18.symm) e47
                                            · skip
                                              rcases fin3 (col 22) with h22 | h22 | h22
                                              · skip
                                                rcases fin3 (col 2) with h2 | h2 | h2
                                                · exact absurd (h2.trans h22.symm) e8
                                                · exact absurd (h2.trans h16.symm) e7
                                                · skip
                                                  rcases fin3 (col 1) with h1 | h1 | h1
                                                  · exact absurd (h1.trans h26.symm) e5
                                                  · skip
                                                    rcases fin3 (col 5) with h5 | h5 | h5
                                                    · exact absurd (h5.trans h22.symm) e18
                                                    · skip
                                                      rcases fin3 (col 9) with h9 | h9 | h9
                                                      · exact absurd (h4.trans h9.symm) e13
                                                      · exact absurd (h5.trans h9.symm) e17
                                                      · skip
                                                        rcases fin3 (col 23) with h23 | h23 | h23
                                                        · exact absurd (h22.trans h23.symm) e57
                                                        · exact absurd (h1.trans h23.symm) e4
                                                        · exact absurd (h9.trans h23.symm) e32
                                                    · exact absurd (h5.trans h24.symm) e19
                                                  · exact absurd (h1.trans h2.symm) e3
                                              · exact absurd (h17.trans h22.symm) e49
                                              · exact absurd (h18.trans h22.symm) e51
                                          · exact absurd (h17.trans h24.symm) e50
                                        · exact absurd (h6.trans h16.symm) e22
                                      · exact absurd (h7.trans h14.symm) e26
                                      · exact absurd (h6.trans h14.symm) e21
                                    · exact absurd (h7.trans h24.symm) e27
                                · exact absurd (h3.trans h12.symm) e9
                                · exact absurd (h12.trans h29.symm) e41
                            · exact absurd (h15.trans h28.symm) e46
                          · exact absurd (h8.trans h15.symm) e28
                        · skip
                          rcases fin3 (col 8) with h8 | h8 | h8
                          · skip
                            rcases fin3 (col 28) with h28 | h28 | h28
                            · skip
                              rcases fin3 (col 30) with h30 | h30 | h30
                              · exact absurd (h8.trans h30.symm) e30
                              · exact absurd (h10.trans h30.symm) e35
                              · skip
                                rcases fin3 (col 1) with h1 | h1 | h1
                                · skip
                                  rcases fin3 (col 9) with h9 | h9 | h9
                                  · exact absurd (h4.trans h9.symm) e13
                                  · skip
                                    rcases fin3 (col 5) with h5 | h5 | h5
                                    · skip
                                      rcases fin3 (col 23) with h23 | h23 | h23
                                      · exact absurd (h1.trans h23.symm) e4
                                      · exact absurd (h9.trans h23.symm) e32
                                      · skip
                                        rcases fin3 (col 22) with h22 | h22 | h22
                                        · exact absurd (h5.trans h22.symm) e18
                                        · skip
                                          rcases fin3 (col 2) with h2 | h2 | h2
                                          · exact absurd (h1.trans h2.symm) e3
                                          · exact absurd (h2.trans h22.symm) e8
                                          · skip
                                            rcases fin3 (col 16) with h16 | h16 | h16
                                            · skip
                                              rcases fin3 (col 17) with h17 | h17 | h17
                                              · skip
                                                rcases fin3 (col 18) with h18 | h18 | h18
                                                · exact absurd (h16.trans h18.symm) e47
                                                · exact absurd (h18.trans h22.symm) e51
                                                · skip
                                                  rcases fin3 (col 14) with h14 | h14 | h14
                                                  · exact absurd (h14.trans h17.symm) e43
                                                  · skip
                                                    rcases fin3 (col 6) with h6 | h6 | h6
                                                    · exact absurd (h6.trans h16.symm) e22
                                                    · exact absurd (h6.trans h14.symm) e21
                                                    · skip
                                                      rcases fin3 (col 7) with h7 | h7 | h7
                                                      · skip
                                                        rcases fin3 (col 12) with h12 | h12 | h12
                                                        · exact absurd (h7.trans h12.symm) e24
                                                        · exact absurd (h3.trans h12.symm) e9
                                                        · exact absurd (h6.trans h12.symm) e20
                                                      · exact absurd (h7.trans h14.symm) e26
                                                      · exact absurd (h7.trans h24.symm) e27
                                                  · exact absurd (h14.trans h18.symm) e44
                                              · exact absurd (h17.trans h22.symm) e49
                                              · exact absurd (h17.trans h24.symm) e50
                                            · exact absurd (h16.trans h26.symm) e48
                                            · exact absurd (h2.trans h16.symm) e7
                                        · exact absurd (h22.trans h23.symm) e57
                                    · exact absurd (h5.trans h9.symm) e17
                                    · exact absurd (h5.trans h24.symm) e19
                                  · exact absurd (h9.trans h30.symm) e33
                                · exact absurd (h1.trans h26.symm) e5
                                · exact absurd (h1.trans h30.symm) e6
                            · exact absurd (h26.trans h28.symm) e60
                            · exact absurd (h15.trans h28.symm) e46
                          · exact absurd (h8.trans h26.symm) e29
                          · exact absurd (h8.trans h15.symm) e28
                        · skip
                          rcases fin3 (col 5) with h5 | h5 | h5
                          · skip
                            rcases fin3 (col 6) with h6 | h6 | h6
                            · skip
                              rcases fin3 (col 12) with h12 | h12 | h12
                              · exact absurd (h6.trans h12.symm) e20
                              · exact absurd (h3.trans h12.symm) e9
                              · skip
                                rcases fin3 (col 16) with h16 | h16 | h16
                                · exact absurd (h6.trans h16.symm) e22
                                · skip
                                  rcases fin3 (col 28) with h28 | h28 | h28
                                  · exact absurd (h6.trans h28.symm) e23
                                  · skip
                                    rcases fin3 (col 29) with h29 | h29 | h29
                                    · exact absurd (h25.trans h29.symm) e59
                                    · exact absurd (h28.trans h29.symm) e62
                                    · exact absurd (h12.trans h29.symm) e41
                                  · exact absurd (h26.trans h28.symm) e60
                                · exact absurd (h16.trans h26.symm) e48
                            · skip
                              rcases fin3 (col 16) with h16 | h16 | h16
                              · skip
                                rcases fin3 (col 28) with h28 | h28 | h28
                                · skip
                                  rcases fin3 (col 1) with h1 | h1 | h1
                                  · skip
                                    rcases fin3 (col 30) with h30 | h30 | h30
                                    · exact absurd (h1.trans h30.symm) e6
                                    · exact absurd (h10.trans h30.symm) e35
                                    · skip
                                      rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact absurd (h4.trans h9.symm) e13
                                      · skip
                                        rcases fin3 (col 23) with h23 | h23 | h23
                                        · exact absurd (h1.trans h23.symm) e4
                                        · exact absurd (h9.trans h23.symm) e32
                                        · skip
                                          rcases fin3 (col 22) with h22 | h22 | h22
                                          · exact absurd (h5.trans h22.symm) e18
                                          · skip
                                            rcases fin3 (col 2) with h2 | h2 | h2
                                            · exact absurd (h2.trans h16.symm) e7
                                            · exact absurd (h2.trans h22.symm) e8
                                            · skip
                                              rcases fin3 (col 17) with h17 | h17 | h17
                                              · skip
                                                rcases fin3 (col 14) with h14 | h14 | h14
                                                · exact absurd (h14.trans h17.symm) e43
                                                · exact absurd (h6.trans h14.symm) e21
                                                · skip
                                                  rcases fin3 (col 18) with h18 | h18 | h18
                                                  · exact absurd (h16.trans h18.symm) e47
                                                  · exact absurd (h18.trans h22.symm) e51
                                                  · exact absurd (h14.trans h18.symm) e44
                                              · exact absurd (h17.trans h22.symm) e49
                                              · exact absurd (h17.trans h24.symm) e50
                                          · exact absurd (h22.trans h23.symm) e57
                                      · exact absurd (h9.trans h30.symm) e33
                                  · skip
                                    rcases fin3 (col 2) with h2 | h2 | h2
                                    · exact absurd (h2.trans h16.symm) e7
                                    · exact absurd (h1.trans h2.symm) e3
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h5.trans h22.symm) e18
                                      · skip
                                        rcases fin3 (col 17) with h17 | h17 | h17
                                        · skip
                                          rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact absurd (h14.trans h17.symm) e43
                                          · exact absurd (h6.trans h14.symm) e21
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · exact absurd (h16.trans h18.symm) e47
                                            · exact absurd (h18.trans h22.symm) e51
                                            · exact absurd (h14.trans h18.symm) e44
                                        · exact absurd (h17.trans h22.symm) e49
                                        · exact absurd (h17.trans h24.symm) e50
                                      · exact absurd (h2.trans h22.symm) e8
                                  · exact absurd (h1.trans h26.symm) e5
                                · exact absurd (h6.trans h28.symm) e23
                                · exact absurd (h26.trans h28.symm) e60
                              · exact absurd (h6.trans h16.symm) e22
                              · exact absurd (h16.trans h26.symm) e48
                            · skip
                              rcases fin3 (col 12) with h12 | h12 | h12
                              · skip
                                rcases fin3 (col 7) with h7 | h7 | h7
                                · exact absurd (h7.trans h12.symm) e24
                                · skip
                                  rcases fin3 (col 14) with h14 | h14 | h14
                                  · skip
                                    rcases fin3 (col 17) with h17 | h17 | h17
                                    · exact absurd (h14.trans h17.symm) e43
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h5.trans h22.symm) e18
                                      · exact absurd (h17.trans h22.symm) e49
                                      · skip
                                        rcases fin3 (col 18) with h18 | h18 | h18
                                        · exact absurd (h14.trans h18.symm) e44
                                        · skip
                                          rcases fin3 (col 16) with h16 | h16 | h16
                                          · skip
                                            rcases fin3 (col 2) with h2 | h2 | h2
                                            · exact absurd (h2.trans h16.symm) e7
                                            · skip
                                              rcases fin3 (col 1) with h1 | h1 | h1
                                              · skip
                                                rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact absurd (h1.trans h23.symm) e4
                                                · skip
                                                  rcases fin3 (col 9) with h9 | h9 | h9
                                                  · exact absurd (h4.trans h9.symm) e13
                                                  · exact absurd (h9.trans h23.symm) e32
                                                  · skip
                                                    rcases fin3 (col 30) with h30 | h30 | h30
                                                    · exact absurd (h1.trans h30.symm) e6
                                                    · exact absurd (h10.trans h30.symm) e35
                                                    · exact absurd (h9.trans h30.symm) e33
                                                · exact absurd (h22.trans h23.symm) e57
                                              · exact absurd (h1.trans h2.symm) e3
                                              · exact absurd (h1.trans h26.symm) e5
                                            · exact absurd (h2.trans h22.symm) e8
                                          · exact absurd (h16.trans h18.symm) e47
                                          · exact absurd (h16.trans h26.symm) e48
                                        · exact absurd (h18.trans h22.symm) e51
                                    · exact absurd (h17.trans h24.symm) e50
                                  · exact absurd (h7.trans h14.symm) e26
                                  · exact absurd (h6.trans h14.symm) e21
                                · exact absurd (h7.trans h24.symm) e27
                              · exact absurd (h3.trans h12.symm) e9
                              · exact absurd (h6.trans h12.symm) e20
                          · skip
                            rcases fin3 (col 9) with h9 | h9 | h9
                            · exact absurd (h4.trans h9.symm) e13
                            · exact absurd (h5.trans h9.symm) e17
                            · skip
                              rcases fin3 (col 30) with h30 | h30 | h30
                              · skip
                                rcases fin3 (col 1) with h1 | h1 | h1
                                · exact absurd (h1.trans h30.symm) e6
                                · skip
                                  rcases fin3 (col 8) with h8 | h8 | h8
                                  · exact absurd (h8.trans h30.symm) e30
                                  · skip
                                    rcases fin3 (col 23) with h23 | h23 | h23
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h22.trans h23.symm) e57
                                      · exact absurd (h5.trans h22.symm) e18
                                      · skip
                                        rcases fin3 (col 2) with h2 | h2 | h2
                                        · skip
                                          rcases fin3 (col 16) with h16 | h16 | h16
                                          · exact absurd (h2.trans h16.symm) e7
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · skip
                                              rcases fin3 (col 6) with h6 | h6 | h6
                                              · skip
                                                rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact absurd (h6.trans h12.symm) e20
                                                · exact absurd (h3.trans h12.symm) e9
                                                · skip
                                                  rcases fin3 (col 28) with h28 | h28 | h28
                                                  · exact absurd (h6.trans h28.symm) e23
                                                  · skip
                                                    rcases fin3 (col 29) with h29 | h29 | h29
                                                    · exact absurd (h25.trans h29.symm) e59
                                                    · exact absurd (h28.trans h29.symm) e62
                                                    · exact absurd (h12.trans h29.symm) e41
                                                  · exact absurd (h26.trans h28.symm) e60
                                              · exact absurd (h6.trans h16.symm) e22
                                              · skip
                                                rcases fin3 (col 12) with h12 | h12 | h12
                                                · skip
                                                  rcases fin3 (col 7) with h7 | h7 | h7
                                                  · exact absurd (h7.trans h12.symm) e24
                                                  · skip
                                                    rcases fin3 (col 14) with h14 | h14 | h14
                                                    · exact absurd (h14.trans h18.symm) e44
                                                    · exact absurd (h7.trans h14.symm) e26
                                                    · exact absurd (h6.trans h14.symm) e21
                                                  · exact absurd (h7.trans h24.symm) e27
                                                · exact absurd (h3.trans h12.symm) e9
                                                · exact absurd (h6.trans h12.symm) e20
                                            · exact absurd (h16.trans h18.symm) e47
                                            · exact absurd (h18.trans h22.symm) e51
                                          · exact absurd (h16.trans h26.symm) e48
                                        · exact absurd (h1.trans h2.symm) e3
                                        · exact absurd (h2.trans h22.symm) e8
                                    · exact absurd (h1.trans h23.symm) e4
                                    · exact absurd (h9.trans h23.symm) e32
                                  · exact absurd (h8.trans h26.symm) e29
                                · exact absurd (h1.trans h26.symm) e5
                              · exact absurd (h10.trans h30.symm) e35
                              · exact absurd (h9.trans h30.symm) e33
                          · exact absurd (h5.trans h24.symm) e19
                    · exact absurd (h4.trans h10.symm) e14
                    · exact absurd (h4.trans h13.symm) e15
                · exact absurd (h20.trans h27.symm) e55
                · exact absurd (h20.trans h21.symm) e54
            · exact absurd (h11.trans h21.symm) e39
        · skip
          rcases fin3 (col 21) with h21 | h21 | h21
          · exact absurd (h21.trans h25.symm) e56
          · skip
            rcases fin3 (col 11) with h11 | h11 | h11
            · exact absurd (h11.trans h19.symm) e38
            · exact absurd (h11.trans h21.symm) e39
            · skip
              rcases fin3 (col 15) with h15 | h15 | h15
              · exact absurd (h0.trans h15.symm) e1
              · skip
                rcases fin3 (col 31) with h31 | h31 | h31
                · skip
                  rcases fin3 (col 8) with h8 | h8 | h8
                  · exact absurd (h8.trans h31.symm) e31
                  · exact absurd (h8.trans h15.symm) e28
                  · skip
                    rcases fin3 (col 30) with h30 | h30 | h30
                    · skip
                      rcases fin3 (col 1) with h1 | h1 | h1
                      · exact absurd (h1.trans h30.symm) e6
                      · skip
                        rcases fin3 (col 26) with h26 | h26 | h26
                        · skip
                          rcases fin3 (col 28) with h28 | h28 | h28
                          · exact absurd (h26.trans h28.symm) e60
                          · exact absurd (h15.trans h28.symm) e46
                          · skip
                            rcases fin3 (col 29) with h29 | h29 | h29
                            · exact absurd (h25.trans h29.symm) e59
                            · skip
                              rcases fin3 (col 12) with h12 | h12 | h12
                              · skip
                                rcases fin3 (col 6) with h6 | h6 | h6
                                · exact absurd (h6.trans h12.symm) e20
                                · skip
                                  rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact absurd (h16.trans h26.symm) e48
                                  · exact absurd (h6.trans h16.symm) e22
                                  · skip
                                    rcases fin3 (col 2) with h2 | h2 | h2
                                    · skip
                                      rcases fin3 (col 7) with h7 | h7 | h7
                                      · exact absurd (h7.trans h12.symm) e24
                                      · skip
                                        rcases fin3 (col 13) with h13 | h13 | h13
                                        · skip
                                          rcases fin3 (col 4) with h4 | h4 | h4
                                          · exact absurd (h4.trans h13.symm) e15
                                          · exact absurd (h4.trans h10.symm) e14
                                          · skip
                                            rcases fin3 (col 9) with h9 | h9 | h9
                                            · exact absurd (h9.trans h30.symm) e33
                                            · skip
                                              rcases fin3 (col 20) with h20 | h20 | h20
                                              · exact absurd (h13.trans h20.symm) e42
                                              · exact absurd (h20.trans h27.symm) e55
                                              · skip
                                                rcases fin3 (col 24) with h24 | h24 | h24
                                                · skip
                                                  rcases fin3 (col 5) with h5 | h5 | h5
                                                  · exact absurd (h5.trans h24.symm) e19
                                                  · exact absurd (h5.trans h9.symm) e17
                                                  · skip
                                                    rcases fin3 (col 22) with h22 | h22 | h22
                                                    · exact absurd (h2.trans h22.symm) e8
                                                    · skip
                                                      rcases fin3 (col 17) with h17 | h17 | h17
                                                      · exact absurd (h17.trans h24.symm) e50
                                                      · exact absurd (h17.trans h22.symm) e49
                                                      · skip
                                                        rcases fin3 (col 14) with h14 | h14 | h14
                                                        · skip
                                                          rcases fin3 (col 18) with h18 | h18 | h18
                                                          · exact absurd (h14.trans h18.symm) e44
                                                          · exact absurd (h18.trans h22.symm) e51
                                                          · exact absurd (h16.trans h18.symm) e47
                                                        · exact absurd (h6.trans h14.symm) e21
                                                        · exact absurd (h14.trans h17.symm) e43
                                                    · exact absurd (h5.trans h22.symm) e18
                                                · exact absurd (h7.trans h24.symm) e27
                                                · exact absurd (h4.trans h24.symm) e16
                                            · exact absurd (h4.trans h9.symm) e13
                                        · exact absurd (h7.trans h13.symm) e25
                                        · exact absurd (h3.trans h13.symm) e10
                                      · skip
                                        rcases fin3 (col 14) with h14 | h14 | h14
                                        · skip
                                          rcases fin3 (col 18) with h18 | h18 | h18
                                          · exact absurd (h14.trans h18.symm) e44
                                          · skip
                                            rcases fin3 (col 22) with h22 | h22 | h22
                                            · exact absurd (h2.trans h22.symm) e8
                                            · exact absurd (h18.trans h22.symm) e51
                                            · skip
                                              rcases fin3 (col 17) with h17 | h17 | h17
                                              · exact absurd (h14.trans h17.symm) e43
                                              · skip
                                                rcases fin3 (col 23) with h23 | h23 | h23
                                                · skip
                                                  rcases fin3 (col 24) with h24 | h24 | h24
                                                  · skip
                                                    rcases fin3 (col 4) with h4 | h4 | h4
                                                    · exact absurd (h4.trans h24.symm) e16
                                                    · exact absurd (h4.trans h10.symm) e14
                                                    · skip
                                                      rcases fin3 (col 5) with h5 | h5 | h5
                                                      · exact absurd (h5.trans h24.symm) e19
                                                      · skip
                                                        rcases fin3 (col 9) with h9 | h9 | h9
                                                        · exact absurd (h9.trans h30.symm) e33
                                                        · exact absurd (h5.trans h9.symm) e17
                                                        · exact absurd (h4.trans h9.symm) e13
                                                      · exact absurd (h5.trans h22.symm) e18
                                                  · exact absurd (h17.trans h24.symm) e50
                                                  · exact absurd (h7.trans h24.symm) e27
                                                · exact absurd (h1.trans h23.symm) e4
                                                · exact absurd (h22.trans h23.symm) e57
                                              · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h16.trans h18.symm) e47
                                        · exact absurd (h6.trans h14.symm) e21
                                        · exact absurd (h7.trans h14.symm) e26
                                    · exact absurd (h1.trans h2.symm) e3
                                    · exact absurd (h2.trans h16.symm) e7
                                · exact absurd (h6.trans h28.symm) e23
                              · exact absurd (h12.trans h29.symm) e41
                              · exact absurd (h3.trans h12.symm) e9
                            · exact absurd (h28.trans h29.symm) e62
                        · exact absurd (h1.trans h26.symm) e5
                        · exact absurd (h8.trans h26.symm) e29
                      · skip
                        rcases fin3 (col 7) with h7 | h7 | h7
                        · skip
                          rcases fin3 (col 12) with h12 | h12 | h12
                          · exact absurd (h7.trans h12.symm) e24
                          · skip
                            rcases fin3 (col 13) with h13 | h13 | h13
                            · exact absurd (h7.trans h13.symm) e25
                            · skip
                              rcases fin3 (col 29) with h29 | h29 | h29
                              · exact absurd (h25.trans h29.symm) e59
                              · exact absurd (h12.trans h29.symm) e41
                              · skip
                                rcases fin3 (col 28) with h28 | h28 | h28
                                · skip
                                  rcases fin3 (col 6) with h6 | h6 | h6
                                  · exact absurd (h6.trans h28.symm) e23
                                  · exact absurd (h6.trans h12.symm) e20
                                  · skip
                                    rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact absurd (h7.trans h14.symm) e26
                                    · skip
                                      rcases fin3 (col 26) with h26 | h26 | h26
                                      · exact absurd (h26.trans h28.symm) e60
                                      · skip
                                        rcases fin3 (col 16) with h16 | h16 | h16
                                        · skip
                                          rcases fin3 (col 2) with h2 | h2 | h2
                                          · exact absurd (h2.trans h16.symm) e7
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · exact absurd (h16.trans h18.symm) e47
                                            · exact absurd (h14.trans h18.symm) e44
                                            · skip
                                              rcases fin3 (col 22) with h22 | h22 | h22
                                              · skip
                                                rcases fin3 (col 17) with h17 | h17 | h17
                                                · exact absurd (h17.trans h22.symm) e49
                                                · exact absurd (h14.trans h17.symm) e43
                                                · skip
                                                  rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact absurd (h22.trans h23.symm) e57
                                                  · skip
                                                    rcases fin3 (col 9) with h9 | h9 | h9
                                                    · exact absurd (h9.trans h30.symm) e33
                                                    · exact absurd (h9.trans h23.symm) e32
                                                    · skip
                                                      rcases fin3 (col 4) with h4 | h4 | h4
                                                      · skip
                                                        rcases fin3 (col 5) with h5 | h5 | h5
                                                        · exact absurd (h5.trans h22.symm) e18
                                                        · skip
                                                          rcases fin3 (col 24) with h24 | h24 | h24
                                                          · exact absurd (h4.trans h24.symm) e16
                                                          · exact absurd (h5.trans h24.symm) e19
                                                          · exact absurd (h17.trans h24.symm) e50
                                                        · exact absurd (h5.trans h9.symm) e17
                                                      · exact absurd (h4.trans h10.symm) e14
                                                      · exact absurd (h4.trans h9.symm) e13
                                                  · exact absurd (h1.trans h23.symm) e4
                                              · exact absurd (h2.trans h22.symm) e8
                                              · exact absurd (h18.trans h22.symm) e51
                                          · exact absurd (h1.trans h2.symm) e3
                                        · exact absurd (h16.trans h26.symm) e48
                                        · exact absurd (h6.trans h16.symm) e22
                                      · exact absurd (h8.trans h26.symm) e29
                                    · exact absurd (h6.trans h14.symm) e21
                                · exact absurd (h15.trans h28.symm) e46
                                · exact absurd (h28.trans h29.symm) e62
                            · exact absurd (h3.trans h13.symm) e10
                          · exact absurd (h3.trans h12.symm) e9
                        · skip
                          rcases fin3 (col 12) with h12 | h12 | h12
                          · skip
                            rcases fin3 (col 13) with h13 | h13 | h13
                            · skip
                              rcases fin3 (col 4) with h4 | h4 | h4
                              · exact absurd (h4.trans h13.symm) e15
                              · exact absurd (h4.trans h10.symm) e14
                              · skip
                                rcases fin3 (col 9) with h9 | h9 | h9
                                · exact absurd (h9.trans h30.symm) e33
                                · skip
                                  rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact absurd (h13.trans h20.symm) e42
                                  · exact absurd (h20.trans h27.symm) e55
                                  · skip
                                    rcases fin3 (col 23) with h23 | h23 | h23
                                    · skip
                                      rcases fin3 (col 24) with h24 | h24 | h24
                                      · skip
                                        rcases fin3 (col 5) with h5 | h5 | h5
                                        · exact absurd (h5.trans h24.symm) e19
                                        · exact absurd (h5.trans h9.symm) e17
                                        · skip
                                          rcases fin3 (col 22) with h22 | h22 | h22
                                          · exact absurd (h22.trans h23.symm) e57
                                          · skip
                                            rcases fin3 (col 2) with h2 | h2 | h2
                                            · skip
                                              rcases fin3 (col 17) with h17 | h17 | h17
                                              · exact absurd (h17.trans h24.symm) e50
                                              · exact absurd (h17.trans h22.symm) e49
                                              · skip
                                                rcases fin3 (col 14) with h14 | h14 | h14
                                                · skip
                                                  rcases fin3 (col 18) with h18 | h18 | h18
                                                  · exact absurd (h14.trans h18.symm) e44
                                                  · exact absurd (h18.trans h22.symm) e51
                                                  · skip
                                                    rcases fin3 (col 16) with h16 | h16 | h16
                                                    · exact absurd (h2.trans h16.symm) e7
                                                    · skip
                                                      rcases fin3 (col 6) with h6 | h6 | h6
                                                      · exact absurd (h6.trans h12.symm) e20
                                                      · exact absurd (h6.trans h16.symm) e22
                                                      · skip
                                                        rcases fin3 (col 26) with h26 | h26 | h26
                                                        · skip
                                                          rcases fin3 (col 28) with h28 | h28 | h28
                                                          · exact absurd (h26.trans h28.symm) e60
                                                          · exact absurd (h15.trans h28.symm) e46
                                                          · exact absurd (h6.trans h28.symm) e23
                                                        · exact absurd (h16.trans h26.symm) e48
                                                        · exact absurd (h8.trans h26.symm) e29
                                                    · exact absurd (h16.trans h18.symm) e47
                                                · exact absurd (h7.trans h14.symm) e26
                                                · exact absurd (h14.trans h17.symm) e43
                                            · exact absurd (h2.trans h22.symm) e8
                                            · exact absurd (h1.trans h2.symm) e3
                                          · exact absurd (h5.trans h22.symm) e18
                                      · exact absurd (h7.trans h24.symm) e27
                                      · exact absurd (h4.trans h24.symm) e16
                                    · exact absurd (h9.trans h23.symm) e32
                                    · exact absurd (h1.trans h23.symm) e4
                                · exact absurd (h4.trans h9.symm) e13
                            · exact absurd (h7.trans h13.symm) e25
                            · exact absurd (h3.trans h13.symm) e10
                          · exact absurd (h7.trans h12.symm) e24
                          · exact absurd (h3.trans h12.symm) e9
                        · skip
                          rcases fin3 (col 23) with h23 | h23 | h23
                          · skip
                            rcases fin3 (col 6) with h6 | h6 | h6
                            · skip
                              rcases fin3 (col 12) with h12 | h12 | h12
                              · exact absurd (h6.trans h12.symm) e20
                              · skip
                                rcases fin3 (col 14) with h14 | h14 | h14
                                · exact absurd (h6.trans h14.symm) e21
                                · skip
                                  rcases fin3 (col 28) with h28 | h28 | h28
                                  · exact absurd (h6.trans h28.symm) e23
                                  · exact absurd (h15.trans h28.symm) e46
                                  · skip
                                    rcases fin3 (col 29) with h29 | h29 | h29
                                    · exact absurd (h25.trans h29.symm) e59
                                    · exact absurd (h12.trans h29.symm) e41
                                    · exact absurd (h28.trans h29.symm) e62
                                · exact absurd (h7.trans h14.symm) e26
                              · exact absurd (h3.trans h12.symm) e9
                            · skip
                              rcases fin3 (col 12) with h12 | h12 | h12
                              · skip
                                rcases fin3 (col 14) with h14 | h14 | h14
                                · skip
                                  rcases fin3 (col 2) with h2 | h2 | h2
                                  · skip
                                    rcases fin3 (col 16) with h16 | h16 | h16
                                    · exact absurd (h2.trans h16.symm) e7
                                    · exact absurd (h6.trans h16.symm) e22
                                    · skip
                                      rcases fin3 (col 18) with h18 | h18 | h18
                                      · exact absurd (h14.trans h18.symm) e44
                                      · skip
                                        rcases fin3 (col 22) with h22 | h22 | h22
                                        · exact absurd (h2.trans h22.symm) e8
                                        · exact absurd (h18.trans h22.symm) e51
                                        · skip
                                          rcases fin3 (col 17) with h17 | h17 | h17
                                          · exact absurd (h14.trans h17.symm) e43
                                          · skip
                                            rcases fin3 (col 24) with h24 | h24 | h24
                                            · skip
                                              rcases fin3 (col 4) with h4 | h4 | h4
                                              · exact absurd (h4.trans h24.symm) e16
                                              · exact absurd (h4.trans h10.symm) e14
                                              · skip
                                                rcases fin3 (col 5) with h5 | h5 | h5
                                                · exact absurd (h5.trans h24.symm) e19
                                                · skip
                                                  rcases fin3 (col 9) with h9 | h9 | h9
                                                  · exact absurd (h9.trans h30.symm) e33
                                                  · exact absurd (h5.trans h9.symm) e17
                                                  · exact absurd (h4.trans h9.symm) e13
                                                · exact absurd (h5.trans h22.symm) e18
                                            · exact absurd (h17.trans h24.symm) e50
                                            · exact absurd (h7.trans h24.symm) e27
                                          · exact absurd (h17.trans h22.symm) e49
                                      · exact absurd (h16.trans h18.symm) e47
                                  · skip
                                    rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact absurd (h22.trans h23.symm) e57
                                    · exact absurd (h2.trans h22.symm) e8
                                    · skip
                                      rcases fin3 (col 17) with h17 | h17 | h17
                                      · exact absurd (h14.trans h17.symm) e43
                                      · skip
                                        rcases fin3 (col 18) with h18 | h18 | h18
                                        · exact absurd (h14.trans h18.symm) e44
                                        · skip
                                          rcases fin3 (col 24) with h24 | h24 | h24
                                          · skip
                                            rcases fin3 (col 4) with h4 | h4 | h4
                                            · exact absurd (h4.trans h24.symm) e16
                                            · exact absurd (h4.trans h10.symm) e14
                                            · skip
                                              rcases fin3 (col 5) with h5 | h5 | h5
                                              · exact absurd (h5.trans h24.symm) e19
                                              · skip
                                                rcases fin3 (col 9) with h9 | h9 | h9
                                                · exact absurd (h9.trans h30.symm) e33
                                                · exact absurd (h5.trans h9.symm) e17
                                                · exact absurd (h4.trans h9.symm) e13
                                              · exact absurd (h5.trans h22.symm) e18
                                          · exact absurd (h17.trans h24.symm) e50
                                          · exact absurd (h7.trans h24.symm) e27
                                        · exact absurd (h18.trans h22.symm) e51
                                      · exact absurd (h17.trans h22.symm) e49
                                  · exact absurd (h1.trans h2.symm) e3
                                · exact absurd (h6.trans h14.symm) e21
                                · exact absurd (h7.trans h14.symm) e26
                              · exact absurd (h6.trans h12.symm) e20
                              · exact absurd (h3.trans h12.symm) e9
                            · skip
                              rcases fin3 (col 28) with h28 | h28 | h28
                              · skip
                                rcases fin3 (col 26) with h26 | h26 | h26
                                · exact absurd (h26.trans h28.symm) e60
                                · skip
                                  rcases fin3 (col 16) with h16 | h16 | h16
                                  · skip
                                    rcases fin3 (col 2) with h2 | h2 | h2
                                    · exact absurd (h2.trans h16.symm) e7
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h22.trans h23.symm) e57
                                      · exact absurd (h2.trans h22.symm) e8
                                      · skip
                                        rcases fin3 (col 18) with h18 | h18 | h18
                                        · exact absurd (h16.trans h18.symm) e47
                                        · skip
                                          rcases fin3 (col 14) with h14 | h14 | h14
                                          · skip
                                            rcases fin3 (col 17) with h17 | h17 | h17
                                            · exact absurd (h14.trans h17.symm) e43
                                            · skip
                                              rcases fin3 (col 24) with h24 | h24 | h24
                                              · skip
                                                rcases fin3 (col 4) with h4 | h4 | h4
                                                · exact absurd (h4.trans h24.symm) e16
                                                · exact absurd (h4.trans h10.symm) e14
                                                · skip
                                                  rcases fin3 (col 5) with h5 | h5 | h5
                                                  · exact absurd (h5.trans h24.symm) e19
                                                  · skip
                                                    rcases fin3 (col 9) with h9 | h9 | h9
                                                    · exact absurd (h9.trans h30.symm) e33
                                                    · exact absurd (h5.trans h9.symm) e17
                                                    · exact absurd (h4.trans h9.symm) e13
                                                  · exact absurd (h5.trans h22.symm) e18
                                              · exact absurd (h17.trans h24.symm) e50
                                              · exact absurd (h7.trans h24.symm) e27
                                            · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h14.trans h18.symm) e44
                                          · exact absurd (h6.trans h14.symm) e21
                                        · exact absurd (h18.trans h22.symm) e51
                                    · exact absurd (h1.trans h2.symm) e3
                                  · exact absurd (h16.trans h26.symm) e48
                                  · exact absurd (h6.trans h16.symm) e22
                                · exact absurd (h8.trans h26.symm) e29
                              · exact absurd (h15.trans h28.symm) e46
                              · exact absurd (h6.trans h28.symm) e23
                          · skip
                            rcases fin3 (col 9) with h9 | h9 | h9
                            · exact absurd (h9.trans h30.symm) e33
                            · exact absurd (h9.trans h23.symm) e32
                            · skip
                              rcases fin3 (col 4) with h4 | h4 | h4
                              · skip
                                rcases fin3 (col 13) with h13 | h13 | h13
                                · exact absurd (h4.trans h13.symm) e15
                                · skip
                                  rcases fin3 (col 24) with h24 | h24 | h24
                                  · exact absurd (h4.trans h24.symm) e16
                                  · skip
                                    rcases fin3 (col 5) with h5 | h5 | h5
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h5.trans h22.symm) e18
                                      · exact absurd (h22.trans h23.symm) e57
                                      · skip
                                        rcases fin3 (col 17) with h17 | h17 | h17
                                        · skip
                                          rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact absurd (h14.trans h17.symm) e43
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · skip
                                              rcases fin3 (col 6) with h6 | h6 | h6
                                              · skip
                                                rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact absurd (h6.trans h12.symm) e20
                                                · skip
                                                  rcases fin3 (col 28) with h28 | h28 | h28
                                                  · exact absurd (h6.trans h28.symm) e23
                                                  · exact absurd (h15.trans h28.symm) e46
                                                  · skip
                                                    rcases fin3 (col 29) with h29 | h29 | h29
                                                    · exact absurd (h25.trans h29.symm) e59
                                                    · exact absurd (h12.trans h29.symm) e41
                                                    · exact absurd (h28.trans h29.symm) e62
                                                · exact absurd (h3.trans h12.symm) e9
                                              · exact absurd (h6.trans h14.symm) e21
                                              · skip
                                                rcases fin3 (col 16) with h16 | h16 | h16
                                                · exact absurd (h16.trans h18.symm) e47
                                                · skip
                                                  rcases fin3 (col 2) with h2 | h2 | h2
                                                  · skip
                                                    rcases fin3 (col 26) with h26 | h26 | h26
                                                    · skip
                                                      rcases fin3 (col 28) with h28 | h28 | h28
                                                      · exact absurd (h26.trans h28.symm) e60
                                                      · exact absurd (h15.trans h28.symm) e46
                                                      · exact absurd (h6.trans h28.symm) e23
                                                    · exact absurd (h16.trans h26.symm) e48
                                                    · exact absurd (h8.trans h26.symm) e29
                                                  · exact absurd (h2.trans h16.symm) e7
                                                  · exact absurd (h1.trans h2.symm) e3
                                                · exact absurd (h6.trans h16.symm) e22
                                            · exact absurd (h14.trans h18.symm) e44
                                            · exact absurd (h18.trans h22.symm) e51
                                          · exact absurd (h7.trans h14.symm) e26
                                        · exact absurd (h17.trans h24.symm) e50
                                        · exact absurd (h17.trans h22.symm) e49
                                    · exact absurd (h5.trans h24.symm) e19
                                    · exact absurd (h5.trans h9.symm) e17
                                  · exact absurd (h7.trans h24.symm) e27
                                · exact absurd (h3.trans h13.symm) e10
                              · exact absurd (h4.trans h10.symm) e14
                              · exact absurd (h4.trans h9.symm) e13
                          · exact absurd (h1.trans h23.symm) e4
                    · exact absurd (h10.trans h30.symm) e35
                    · exact absurd (h8.trans h30.symm) e30
                · exact absurd (h27.trans h31.symm) e61
                · exact absurd (h11.trans h31.symm) e40
              · exact absurd (h11.trans h15.symm) e37
          · exact absurd (h3.trans h21.symm) e12
      · exact absurd (h19.trans h27.symm) e52
      · skip
        rcases fin3 (col 29) with h29 | h29 | h29
        · exact absurd (h25.trans h29.symm) e59
        · skip
          rcases fin3 (col 12) with h12 | h12 | h12
          · skip
            rcases fin3 (col 3) with h3 | h3 | h3
            · exact absurd (h3.trans h12.symm) e9
            · skip
              rcases fin3 (col 21) with h21 | h21 | h21
              · exact absurd (h21.trans h25.symm) e56
              · exact absurd (h3.trans h21.symm) e12
              · skip
                rcases fin3 (col 20) with h20 | h20 | h20
                · skip
                  rcases fin3 (col 13) with h13 | h13 | h13
                  · exact absurd (h13.trans h20.symm) e42
                  · exact absurd (h3.trans h13.symm) e10
                  · skip
                    rcases fin3 (col 4) with h4 | h4 | h4
                    · skip
                      rcases fin3 (col 7) with h7 | h7 | h7
                      · exact absurd (h7.trans h12.symm) e24
                      · skip
                        rcases fin3 (col 24) with h24 | h24 | h24
                        · exact absurd (h4.trans h24.symm) e16
                        · exact absurd (h7.trans h24.symm) e27
                        · skip
                          rcases fin3 (col 28) with h28 | h28 | h28
                          · skip
                            rcases fin3 (col 1) with h1 | h1 | h1
                            · skip
                              rcases fin3 (col 30) with h30 | h30 | h30
                              · exact absurd (h1.trans h30.symm) e6
                              · exact absurd (h10.trans h30.symm) e35
                              · skip
                                rcases fin3 (col 9) with h9 | h9 | h9
                                · exact absurd (h4.trans h9.symm) e13
                                · skip
                                  rcases fin3 (col 5) with h5 | h5 | h5
                                  · skip
                                    rcases fin3 (col 23) with h23 | h23 | h23
                                    · exact absurd (h1.trans h23.symm) e4
                                    · exact absurd (h9.trans h23.symm) e32
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h5.trans h22.symm) e18
                                      · skip
                                        rcases fin3 (col 2) with h2 | h2 | h2
                                        · exact absurd (h1.trans h2.symm) e3
                                        · exact absurd (h2.trans h22.symm) e8
                                        · skip
                                          rcases fin3 (col 17) with h17 | h17 | h17
                                          · skip
                                            rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact absurd (h14.trans h17.symm) e43
                                            · exact absurd (h7.trans h14.symm) e26
                                            · skip
                                              rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact absurd (h6.trans h12.symm) e20
                                              · skip
                                                rcases fin3 (col 16) with h16 | h16 | h16
                                                · skip
                                                  rcases fin3 (col 18) with h18 | h18 | h18
                                                  · exact absurd (h16.trans h18.symm) e47
                                                  · exact absurd (h18.trans h22.symm) e51
                                                  · exact absurd (h14.trans h18.symm) e44
                                                · exact absurd (h6.trans h16.symm) e22
                                                · exact absurd (h2.trans h16.symm) e7
                                              · exact absurd (h6.trans h14.symm) e21
                                          · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h17.trans h24.symm) e50
                                      · exact absurd (h22.trans h23.symm) e57
                                  · exact absurd (h5.trans h9.symm) e17
                                  · exact absurd (h5.trans h24.symm) e19
                                · exact absurd (h9.trans h30.symm) e33
                            · skip
                              rcases fin3 (col 26) with h26 | h26 | h26
                              · exact absurd (h26.trans h28.symm) e60
                              · exact absurd (h1.trans h26.symm) e5
                              · skip
                                rcases fin3 (col 18) with h18 | h18 | h18
                                · skip
                                  rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact absurd (h14.trans h18.symm) e44
                                  · exact absurd (h7.trans h14.symm) e26
                                  · skip
                                    rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact absurd (h6.trans h12.symm) e20
                                    · skip
                                      rcases fin3 (col 16) with h16 | h16 | h16
                                      · exact absurd (h16.trans h18.symm) e47
                                      · exact absurd (h6.trans h16.symm) e22
                                      · exact absurd (h16.trans h26.symm) e48
                                    · exact absurd (h6.trans h14.symm) e21
                                · skip
                                  rcases fin3 (col 16) with h16 | h16 | h16
                                  · skip
                                    rcases fin3 (col 2) with h2 | h2 | h2
                                    · exact absurd (h2.trans h16.symm) e7
                                    · exact absurd (h1.trans h2.symm) e3
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · skip
                                        rcases fin3 (col 5) with h5 | h5 | h5
                                        · exact absurd (h5.trans h22.symm) e18
                                        · skip
                                          rcases fin3 (col 9) with h9 | h9 | h9
                                          · exact absurd (h4.trans h9.symm) e13
                                          · exact absurd (h5.trans h9.symm) e17
                                          · skip
                                            rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact absurd (h22.trans h23.symm) e57
                                            · exact absurd (h1.trans h23.symm) e4
                                            · exact absurd (h9.trans h23.symm) e32
                                        · exact absurd (h5.trans h24.symm) e19
                                      · exact absurd (h18.trans h22.symm) e51
                                      · exact absurd (h2.trans h22.symm) e8
                                  · exact absurd (h16.trans h18.symm) e47
                                  · exact absurd (h16.trans h26.symm) e48
                                · skip
                                  rcases fin3 (col 14) with h14 | h14 | h14
                                  · skip
                                    rcases fin3 (col 17) with h17 | h17 | h17
                                    · exact absurd (h14.trans h17.symm) e43
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · skip
                                        rcases fin3 (col 2) with h2 | h2 | h2
                                        · exact absurd (h2.trans h22.symm) e8
                                        · exact absurd (h1.trans h2.symm) e3
                                        · skip
                                          rcases fin3 (col 5) with h5 | h5 | h5
                                          · exact absurd (h5.trans h22.symm) e18
                                          · skip
                                            rcases fin3 (col 9) with h9 | h9 | h9
                                            · exact absurd (h4.trans h9.symm) e13
                                            · exact absurd (h5.trans h9.symm) e17
                                            · skip
                                              rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact absurd (h22.trans h23.symm) e57
                                              · exact absurd (h1.trans h23.symm) e4
                                              · exact absurd (h9.trans h23.symm) e32
                                          · exact absurd (h5.trans h24.symm) e19
                                      · exact absurd (h17.trans h22.symm) e49
                                      · exact absurd (h18.trans h22.symm) e51
                                    · exact absurd (h17.trans h24.symm) e50
                                  · exact absurd (h7.trans h14.symm) e26
                                  · exact absurd (h14.trans h18.symm) e44
                            · skip
                              rcases fin3 (col 26) with h26 | h26 | h26
                              · exact absurd (h26.trans h28.symm) e60
                              · skip
                                rcases fin3 (col 30) with h30 | h30 | h30
                                · skip
                                  rcases fin3 (col 8) with h8 | h8 | h8
                                  · exact absurd (h8.trans h30.symm) e30
                                  · exact absurd (h8.trans h26.symm) e29
                                  · skip
                                    rcases fin3 (col 15) with h15 | h15 | h15
                                    · exact absurd (h0.trans h15.symm) e1
                                    · skip
                                      rcases fin3 (col 11) with h11 | h11 | h11
                                      · skip
                                        rcases fin3 (col 31) with h31 | h31 | h31
                                        · exact absurd (h11.trans h31.symm) e40
                                        · exact absurd (h27.trans h31.symm) e61
                                        · exact absurd (h8.trans h31.symm) e31
                                      · exact absurd (h11.trans h15.symm) e37
                                      · exact absurd (h11.trans h19.symm) e38
                                    · exact absurd (h8.trans h15.symm) e28
                                · exact absurd (h10.trans h30.symm) e35
                                · exact absurd (h1.trans h30.symm) e6
                              · exact absurd (h1.trans h26.symm) e5
                          · exact absurd (h28.trans h29.symm) e62
                          · skip
                            rcases fin3 (col 6) with h6 | h6 | h6
                            · exact absurd (h6.trans h12.symm) e20
                            · skip
                              rcases fin3 (col 15) with h15 | h15 | h15
                              · exact absurd (h0.trans h15.symm) e1
                              · skip
                                rcases fin3 (col 11) with h11 | h11 | h11
                                · skip
                                  rcases fin3 (col 31) with h31 | h31 | h31
                                  · exact absurd (h11.trans h31.symm) e40
                                  · exact absurd (h27.trans h31.symm) e61
                                  · skip
                                    rcases fin3 (col 8) with h8 | h8 | h8
                                    · skip
                                      rcases fin3 (col 26) with h26 | h26 | h26
                                      · exact absurd (h8.trans h26.symm) e29
                                      · skip
                                        rcases fin3 (col 30) with h30 | h30 | h30
                                        · exact absurd (h8.trans h30.symm) e30
                                        · exact absurd (h10.trans h30.symm) e35
                                        · skip
                                          rcases fin3 (col 1) with h1 | h1 | h1
                                          · skip
                                            rcases fin3 (col 9) with h9 | h9 | h9
                                            · exact absurd (h4.trans h9.symm) e13
                                            · skip
                                              rcases fin3 (col 5) with h5 | h5 | h5
                                              · skip
                                                rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact absurd (h1.trans h23.symm) e4
                                                · exact absurd (h9.trans h23.symm) e32
                                                · skip
                                                  rcases fin3 (col 22) with h22 | h22 | h22
                                                  · exact absurd (h5.trans h22.symm) e18
                                                  · skip
                                                    rcases fin3 (col 2) with h2 | h2 | h2
                                                    · exact absurd (h1.trans h2.symm) e3
                                                    · exact absurd (h2.trans h22.symm) e8
                                                    · skip
                                                      rcases fin3 (col 16) with h16 | h16 | h16
                                                      · skip
                                                        rcases fin3 (col 17) with h17 | h17 | h17
                                                        · skip
                                                          rcases fin3 (col 14) with h14 | h14 | h14
                                                          · exact absurd (h14.trans h17.symm) e43
                                                          · exact absurd (h6.trans h14.symm) e21
                                                          · skip
                                                            rcases fin3 (col 18) with h18 | h18 | h18
                                                            · exact absurd (h16.trans h18.symm) e47
                                                            · exact absurd (h18.trans h22.symm) e51
                                                            · exact absurd (h14.trans h18.symm) e44
                                                        · exact absurd (h17.trans h22.symm) e49
                                                        · exact absurd (h17.trans h24.symm) e50
                                                      · exact absurd (h16.trans h26.symm) e48
                                                      · exact absurd (h2.trans h16.symm) e7
                                                  · exact absurd (h22.trans h23.symm) e57
                                              · exact absurd (h5.trans h9.symm) e17
                                              · exact absurd (h5.trans h24.symm) e19
                                            · exact absurd (h9.trans h30.symm) e33
                                          · exact absurd (h1.trans h26.symm) e5
                                          · exact absurd (h1.trans h30.symm) e6
                                      · exact absurd (h26.trans h28.symm) e60
                                    · exact absurd (h8.trans h15.symm) e28
                                    · exact absurd (h8.trans h31.symm) e31
                                · exact absurd (h11.trans h15.symm) e37
                                · exact absurd (h11.trans h19.symm) e38
                              · exact absurd (h15.trans h28.symm) e46
                            · exact absurd (h6.trans h28.symm) e23
                      · exact absurd (h7.trans h13.symm) e25
                    · exact absurd (h4.trans h10.symm) e14
                    · exact absurd (h4.trans h13.symm) e15
                · exact absurd (h20.trans h27.symm) e55
                · exact absurd (h20.trans h21.symm) e54
            · exact absurd (h3.trans h19.symm) e11
          · exact absurd (h12.trans h29.symm) e41
          · skip
            rcases fin3 (col 6) with h6 | h6 | h6
            · skip
              rcases fin3 (col 28) with h28 | h28 | h28
              · exact absurd (h6.trans h28.symm) e23
              · exact absurd (h28.trans h29.symm) e62
              · skip
                rcases fin3 (col 15) with h15 | h15 | h15
                · exact absurd (h0.trans h15.symm) e1
                · skip
                  rcases fin3 (col 11) with h11 | h11 | h11
                  · skip
                    rcases fin3 (col 31) with h31 | h31 | h31
                    · exact absurd (h11.trans h31.symm) e40
                    · exact absurd (h27.trans h31.symm) e61
                    · skip
                      rcases fin3 (col 8) with h8 | h8 | h8
                      · skip
                        rcases fin3 (col 26) with h26 | h26 | h26
                        · exact absurd (h8.trans h26.symm) e29
                        · skip
                          rcases fin3 (col 16) with h16 | h16 | h16
                          · exact absurd (h6.trans h16.symm) e22
                          · exact absurd (h16.trans h26.symm) e48
                          · skip
                            rcases fin3 (col 30) with h30 | h30 | h30
                            · exact absurd (h8.trans h30.symm) e30
                            · exact absurd (h10.trans h30.symm) e35
                            · skip
                              rcases fin3 (col 1) with h1 | h1 | h1
                              · skip
                                rcases fin3 (col 2) with h2 | h2 | h2
                                · exact absurd (h1.trans h2.symm) e3
                                · skip
                                  rcases fin3 (col 5) with h5 | h5 | h5
                                  · skip
                                    rcases fin3 (col 9) with h9 | h9 | h9
                                    · exact absurd (h5.trans h9.symm) e17
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h5.trans h22.symm) e18
                                      · exact absurd (h2.trans h22.symm) e8
                                      · skip
                                        rcases fin3 (col 23) with h23 | h23 | h23
                                        · exact absurd (h1.trans h23.symm) e4
                                        · exact absurd (h9.trans h23.symm) e32
                                        · exact absurd (h22.trans h23.symm) e57
                                    · exact absurd (h9.trans h30.symm) e33
                                  · skip
                                    rcases fin3 (col 9) with h9 | h9 | h9
                                    · skip
                                      rcases fin3 (col 4) with h4 | h4 | h4
                                      · exact absurd (h4.trans h9.symm) e13
                                      · exact absurd (h4.trans h10.symm) e14
                                      · skip
                                        rcases fin3 (col 24) with h24 | h24 | h24
                                        · skip
                                          rcases fin3 (col 7) with h7 | h7 | h7
                                          · exact absurd (h7.trans h24.symm) e27
                                          · skip
                                            rcases fin3 (col 13) with h13 | h13 | h13
                                            · skip
                                              rcases fin3 (col 3) with h3 | h3 | h3
                                              · exact absurd (h3.trans h13.symm) e10
                                              · skip
                                                rcases fin3 (col 14) with h14 | h14 | h14
                                                · exact absurd (h6.trans h14.symm) e21
                                                · exact absurd (h7.trans h14.symm) e26
                                                · skip
                                                  rcases fin3 (col 17) with h17 | h17 | h17
                                                  · exact absurd (h17.trans h24.symm) e50
                                                  · skip
                                                    rcases fin3 (col 20) with h20 | h20 | h20
                                                    · exact absurd (h13.trans h20.symm) e42
                                                    · exact absurd (h20.trans h27.symm) e55
                                                    · skip
                                                      rcases fin3 (col 21) with h21 | h21 | h21
                                                      · exact absurd (h11.trans h21.symm) e39
                                                      · exact absurd (h3.trans h21.symm) e12
                                                      · exact absurd (h20.trans h21.symm) e54
                                                  · exact absurd (h14.trans h17.symm) e43
                                              · exact absurd (h3.trans h19.symm) e11
                                            · exact absurd (h7.trans h13.symm) e25
                                            · exact absurd (h4.trans h13.symm) e15
                                          · exact absurd (h7.trans h12.symm) e24
                                        · exact absurd (h5.trans h24.symm) e19
                                        · exact absurd (h4.trans h24.symm) e16
                                    · exact absurd (h5.trans h9.symm) e17
                                    · exact absurd (h9.trans h30.symm) e33
                                  · skip
                                    rcases fin3 (col 22) with h22 | h22 | h22
                                    · skip
                                      rcases fin3 (col 18) with h18 | h18 | h18
                                      · exact absurd (h18.trans h22.symm) e51
                                      · skip
                                        rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact absurd (h6.trans h14.symm) e21
                                        · exact absurd (h14.trans h18.symm) e44
                                        · skip
                                          rcases fin3 (col 17) with h17 | h17 | h17
                                          · exact absurd (h17.trans h22.symm) e49
                                          · skip
                                            rcases fin3 (col 24) with h24 | h24 | h24
                                            · skip
                                              rcases fin3 (col 4) with h4 | h4 | h4
                                              · exact absurd (h4.trans h24.symm) e16
                                              · exact absurd (h4.trans h10.symm) e14
                                              · skip
                                                rcases fin3 (col 7) with h7 | h7 | h7
                                                · exact absurd (h7.trans h24.symm) e27
                                                · skip
                                                  rcases fin3 (col 13) with h13 | h13 | h13
                                                  · skip
                                                    rcases fin3 (col 3) with h3 | h3 | h3
                                                    · exact absurd (h3.trans h13.symm) e10
                                                    · skip
                                                      rcases fin3 (col 20) with h20 | h20 | h20
                                                      · exact absurd (h13.trans h20.symm) e42
                                                      · exact absurd (h20.trans h27.symm) e55
                                                      · skip
                                                        rcases fin3 (col 21) with h21 | h21 | h21
                                                        · exact absurd (h11.trans h21.symm) e39
                                                        · exact absurd (h3.trans h21.symm) e12
                                                        · exact absurd (h20.trans h21.symm) e54
                                                    · exact absurd (h3.trans h19.symm) e11
                                                  · exact absurd (h7.trans h13.symm) e25
                                                  · exact absurd (h4.trans h13.symm) e15
                                                · exact absurd (h7.trans h12.symm) e24
                                            · exact absurd (h17.trans h24.symm) e50
                                            · exact absurd (h5.trans h24.symm) e19
                                          · exact absurd (h14.trans h17.symm) e43
                                      · exact absurd (h16.trans h18.symm) e47
                                    · exact absurd (h2.trans h22.symm) e8
                                    · exact absurd (h5.trans h22.symm) e18
                                · exact absurd (h2.trans h16.symm) e7
                              · exact absurd (h1.trans h26.symm) e5
                              · exact absurd (h1.trans h30.symm) e6
                        · exact absurd (h26.trans h28.symm) e60
                      · exact absurd (h8.trans h15.symm) e28
                      · exact absurd (h8.trans h31.symm) e31
                  · exact absurd (h11.trans h15.symm) e37
                  · exact absurd (h11.trans h19.symm) e38
                · exact absurd (h15.trans h28.symm) e46
            · skip
              rcases fin3 (col 31) with h31 | h31 | h31
              · skip
                rcases fin3 (col 11) with h11 | h11 | h11
                · exact absurd (h11.trans h31.symm) e40
                · skip
                  rcases fin3 (col 15) with h15 | h15 | h15
                  · exact absurd (h0.trans h15.symm) e1
                  · exact absurd (h11.trans h15.symm) e37
                  · skip
                    rcases fin3 (col 8) with h8 | h8 | h8
                    · exact absurd (h8.trans h31.symm) e31
                    · skip
                      rcases fin3 (col 21) with h21 | h21 | h21
                      · exact absurd (h21.trans h25.symm) e56
                      · exact absurd (h11.trans h21.symm) e39
                      · skip
                        rcases fin3 (col 20) with h20 | h20 | h20
                        · skip
                          rcases fin3 (col 28) with h28 | h28 | h28
                          · skip
                            rcases fin3 (col 26) with h26 | h26 | h26
                            · exact absurd (h26.trans h28.symm) e60
                            · exact absurd (h8.trans h26.symm) e29
                            · skip
                              rcases fin3 (col 16) with h16 | h16 | h16
                              · skip
                                rcases fin3 (col 24) with h24 | h24 | h24
                                · skip
                                  rcases fin3 (col 4) with h4 | h4 | h4
                                  · exact absurd (h4.trans h24.symm) e16
                                  · exact absurd (h4.trans h10.symm) e14
                                  · skip
                                    rcases fin3 (col 7) with h7 | h7 | h7
                                    · exact absurd (h7.trans h24.symm) e27
                                    · skip
                                      rcases fin3 (col 13) with h13 | h13 | h13
                                      · exact absurd (h13.trans h20.symm) e42
                                      · exact absurd (h7.trans h13.symm) e25
                                      · exact absurd (h4.trans h13.symm) e15
                                    · exact absurd (h7.trans h12.symm) e24
                                · skip
                                  rcases fin3 (col 7) with h7 | h7 | h7
                                  · skip
                                    rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact absurd (h7.trans h14.symm) e26
                                    · exact absurd (h6.trans h14.symm) e21
                                    · skip
                                      rcases fin3 (col 17) with h17 | h17 | h17
                                      · skip
                                        rcases fin3 (col 18) with h18 | h18 | h18
                                        · exact absurd (h16.trans h18.symm) e47
                                        · skip
                                          rcases fin3 (col 22) with h22 | h22 | h22
                                          · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h18.trans h22.symm) e51
                                          · skip
                                            rcases fin3 (col 2) with h2 | h2 | h2
                                            · exact absurd (h2.trans h16.symm) e7
                                            · skip
                                              rcases fin3 (col 1) with h1 | h1 | h1
                                              · skip
                                                rcases fin3 (col 5) with h5 | h5 | h5
                                                · skip
                                                  rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact absurd (h1.trans h23.symm) e4
                                                  · skip
                                                    rcases fin3 (col 9) with h9 | h9 | h9
                                                    · exact absurd (h5.trans h9.symm) e17
                                                    · exact absurd (h9.trans h23.symm) e32
                                                    · skip
                                                      rcases fin3 (col 30) with h30 | h30 | h30
                                                      · exact absurd (h1.trans h30.symm) e6
                                                      · exact absurd (h8.trans h30.symm) e30
                                                      · exact absurd (h9.trans h30.symm) e33
                                                  · exact absurd (h22.trans h23.symm) e57
                                                · exact absurd (h5.trans h24.symm) e19
                                                · exact absurd (h5.trans h22.symm) e18
                                              · exact absurd (h1.trans h2.symm) e3
                                              · exact absurd (h1.trans h26.symm) e5
                                            · exact absurd (h2.trans h22.symm) e8
                                        · exact absurd (h14.trans h18.symm) e44
                                      · exact absurd (h17.trans h24.symm) e50
                                      · exact absurd (h14.trans h17.symm) e43
                                  · exact absurd (h7.trans h24.symm) e27
                                  · exact absurd (h7.trans h12.symm) e24
                                · skip
                                  rcases fin3 (col 4) with h4 | h4 | h4
                                  · skip
                                    rcases fin3 (col 22) with h22 | h22 | h22
                                    · skip
                                      rcases fin3 (col 5) with h5 | h5 | h5
                                      · exact absurd (h5.trans h22.symm) e18
                                      · skip
                                        rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact absurd (h4.trans h9.symm) e13
                                        · exact absurd (h5.trans h9.symm) e17
                                        · skip
                                          rcases fin3 (col 17) with h17 | h17 | h17
                                          · exact absurd (h17.trans h22.symm) e49
                                          · skip
                                            rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact absurd (h22.trans h23.symm) e57
                                            · skip
                                              rcases fin3 (col 1) with h1 | h1 | h1
                                              · skip
                                                rcases fin3 (col 30) with h30 | h30 | h30
                                                · exact absurd (h1.trans h30.symm) e6
                                                · exact absurd (h8.trans h30.symm) e30
                                                · exact absurd (h9.trans h30.symm) e33
                                              · exact absurd (h1.trans h23.symm) e4
                                              · exact absurd (h1.trans h26.symm) e5
                                            · exact absurd (h9.trans h23.symm) e32
                                          · exact absurd (h17.trans h24.symm) e50
                                      · exact absurd (h5.trans h24.symm) e19
                                    · skip
                                      rcases fin3 (col 2) with h2 | h2 | h2
                                      · exact absurd (h2.trans h16.symm) e7
                                      · exact absurd (h2.trans h22.symm) e8
                                      · skip
                                        rcases fin3 (col 5) with h5 | h5 | h5
                                        · skip
                                          rcases fin3 (col 17) with h17 | h17 | h17
                                          · skip
                                            rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact absurd (h14.trans h17.symm) e43
                                            · exact absurd (h6.trans h14.symm) e21
                                            · skip
                                              rcases fin3 (col 18) with h18 | h18 | h18
                                              · exact absurd (h16.trans h18.symm) e47
                                              · exact absurd (h18.trans h22.symm) e51
                                              · exact absurd (h14.trans h18.symm) e44
                                          · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h17.trans h24.symm) e50
                                        · exact absurd (h5.trans h22.symm) e18
                                        · exact absurd (h5.trans h24.symm) e19
                                    · skip
                                      rcases fin3 (col 2) with h2 | h2 | h2
                                      · exact absurd (h2.trans h16.symm) e7
                                      · skip
                                        rcases fin3 (col 1) with h1 | h1 | h1
                                        · skip
                                          rcases fin3 (col 18) with h18 | h18 | h18
                                          · exact absurd (h16.trans h18.symm) e47
                                          · skip
                                            rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact absurd (h1.trans h23.symm) e4
                                            · skip
                                              rcases fin3 (col 9) with h9 | h9 | h9
                                              · exact absurd (h4.trans h9.symm) e13
                                              · exact absurd (h9.trans h23.symm) e32
                                              · skip
                                                rcases fin3 (col 30) with h30 | h30 | h30
                                                · exact absurd (h1.trans h30.symm) e6
                                                · exact absurd (h8.trans h30.symm) e30
                                                · exact absurd (h9.trans h30.symm) e33
                                            · exact absurd (h22.trans h23.symm) e57
                                          · exact absurd (h18.trans h22.symm) e51
                                        · exact absurd (h1.trans h2.symm) e3
                                        · exact absurd (h1.trans h26.symm) e5
                                      · exact absurd (h2.trans h22.symm) e8
                                  · exact absurd (h4.trans h10.symm) e14
                                  · exact absurd (h4.trans h24.symm) e16
                              · exact absurd (h6.trans h16.symm) e22
                              · exact absurd (h16.trans h26.symm) e48
                          · exact absurd (h28.trans h29.symm) e62
                          · exact absurd (h15.trans h28.symm) e46
                        · exact absurd (h20.trans h27.symm) e55
                        · exact absurd (h20.trans h21.symm) e54
                    · exact absurd (h8.trans h15.symm) e28
                · exact absurd (h11.trans h19.symm) e38
              · exact absurd (h27.trans h31.symm) e61
              · skip
                rcases fin3 (col 30) with h30 | h30 | h30
                · skip
                  rcases fin3 (col 8) with h8 | h8 | h8
                  · exact absurd (h8.trans h30.symm) e30
                  · skip
                    rcases fin3 (col 15) with h15 | h15 | h15
                    · exact absurd (h0.trans h15.symm) e1
                    · exact absurd (h8.trans h15.symm) e28
                    · skip
                      rcases fin3 (col 28) with h28 | h28 | h28
                      · skip
                        rcases fin3 (col 26) with h26 | h26 | h26
                        · exact absurd (h26.trans h28.symm) e60
                        · exact absurd (h8.trans h26.symm) e29
                        · skip
                          rcases fin3 (col 1) with h1 | h1 | h1
                          · exact absurd (h1.trans h30.symm) e6
                          · skip
                            rcases fin3 (col 16) with h16 | h16 | h16
                            · skip
                              rcases fin3 (col 2) with h2 | h2 | h2
                              · exact absurd (h2.trans h16.symm) e7
                              · exact absurd (h1.trans h2.symm) e3
                              · skip
                                rcases fin3 (col 17) with h17 | h17 | h17
                                · skip
                                  rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact absurd (h14.trans h17.symm) e43
                                  · exact absurd (h6.trans h14.symm) e21
                                  · skip
                                    rcases fin3 (col 18) with h18 | h18 | h18
                                    · exact absurd (h16.trans h18.symm) e47
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h17.trans h22.symm) e49
                                      · exact absurd (h18.trans h22.symm) e51
                                      · exact absurd (h2.trans h22.symm) e8
                                    · exact absurd (h14.trans h18.symm) e44
                                · skip
                                  rcases fin3 (col 22) with h22 | h22 | h22
                                  · skip
                                    rcases fin3 (col 23) with h23 | h23 | h23
                                    · exact absurd (h22.trans h23.symm) e57
                                    · exact absurd (h1.trans h23.symm) e4
                                    · skip
                                      rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact absurd (h9.trans h30.symm) e33
                                      · skip
                                        rcases fin3 (col 5) with h5 | h5 | h5
                                        · exact absurd (h5.trans h22.symm) e18
                                        · exact absurd (h5.trans h9.symm) e17
                                        · skip
                                          rcases fin3 (col 24) with h24 | h24 | h24
                                          · skip
                                            rcases fin3 (col 4) with h4 | h4 | h4
                                            · exact absurd (h4.trans h24.symm) e16
                                            · exact absurd (h4.trans h9.symm) e13
                                            · skip
                                              rcases fin3 (col 7) with h7 | h7 | h7
                                              · exact absurd (h7.trans h24.symm) e27
                                              · skip
                                                rcases fin3 (col 13) with h13 | h13 | h13
                                                · skip
                                                  rcases fin3 (col 3) with h3 | h3 | h3
                                                  · exact absurd (h3.trans h13.symm) e10
                                                  · skip
                                                    rcases fin3 (col 20) with h20 | h20 | h20
                                                    · exact absurd (h13.trans h20.symm) e42
                                                    · exact absurd (h20.trans h27.symm) e55
                                                    · skip
                                                      rcases fin3 (col 21) with h21 | h21 | h21
                                                      · exact absurd (h21.trans h25.symm) e56
                                                      · exact absurd (h3.trans h21.symm) e12
                                                      · exact absurd (h20.trans h21.symm) e54
                                                  · exact absurd (h3.trans h19.symm) e11
                                                · exact absurd (h7.trans h13.symm) e25
                                                · exact absurd (h4.trans h13.symm) e15
                                              · exact absurd (h7.trans h12.symm) e24
                                          · exact absurd (h17.trans h24.symm) e50
                                          · exact absurd (h5.trans h24.symm) e19
                                      · exact absurd (h9.trans h23.symm) e32
                                  · exact absurd (h17.trans h22.symm) e49
                                  · exact absurd (h2.trans h22.symm) e8
                                · skip
                                  rcases fin3 (col 14) with h14 | h14 | h14
                                  · skip
                                    rcases fin3 (col 7) with h7 | h7 | h7
                                    · exact absurd (h7.trans h14.symm) e26
                                    · skip
                                      rcases fin3 (col 24) with h24 | h24 | h24
                                      · skip
                                        rcases fin3 (col 4) with h4 | h4 | h4
                                        · exact absurd (h4.trans h24.symm) e16
                                        · exact absurd (h4.trans h10.symm) e14
                                        · skip
                                          rcases fin3 (col 9) with h9 | h9 | h9
                                          · exact absurd (h9.trans h30.symm) e33
                                          · skip
                                            rcases fin3 (col 5) with h5 | h5 | h5
                                            · exact absurd (h5.trans h24.symm) e19
                                            · exact absurd (h5.trans h9.symm) e17
                                            · skip
                                              rcases fin3 (col 13) with h13 | h13 | h13
                                              · skip
                                                rcases fin3 (col 3) with h3 | h3 | h3
                                                · exact absurd (h3.trans h13.symm) e10
                                                · skip
                                                  rcases fin3 (col 20) with h20 | h20 | h20
                                                  · exact absurd (h13.trans h20.symm) e42
                                                  · exact absurd (h20.trans h27.symm) e55
                                                  · skip
                                                    rcases fin3 (col 21) with h21 | h21 | h21
                                                    · exact absurd (h21.trans h25.symm) e56
                                                    · exact absurd (h3.trans h21.symm) e12
                                                    · exact absurd (h20.trans h21.symm) e54
                                                · exact absurd (h3.trans h19.symm) e11
                                              · exact absurd (h7.trans h13.symm) e25
                                              · exact absurd (h4.trans h13.symm) e15
                                          · exact absurd (h4.trans h9.symm) e13
                                      · exact absurd (h7.trans h24.symm) e27
                                      · exact absurd (h17.trans h24.symm) e50
                                    · exact absurd (h7.trans h12.symm) e24
                                  · exact absurd (h6.trans h14.symm) e21
                                  · exact absurd (h14.trans h17.symm) e43
                            · exact absurd (h6.trans h16.symm) e22
                            · exact absurd (h16.trans h26.symm) e48
                          · exact absurd (h1.trans h26.symm) e5
                      · exact absurd (h28.trans h29.symm) e62
                      · exact absurd (h15.trans h28.symm) e46
                  · exact absurd (h8.trans h31.symm) e31
                · exact absurd (h10.trans h30.symm) e35
                · skip
                  rcases fin3 (col 13) with h13 | h13 | h13
                  · skip
                    rcases fin3 (col 3) with h3 | h3 | h3
                    · exact absurd (h3.trans h13.symm) e10
                    · skip
                      rcases fin3 (col 4) with h4 | h4 | h4
                      · exact absurd (h4.trans h13.symm) e15
                      · exact absurd (h4.trans h10.symm) e14
                      · skip
                        rcases fin3 (col 7) with h7 | h7 | h7
                        · exact absurd (h7.trans h13.symm) e25
                        · skip
                          rcases fin3 (col 20) with h20 | h20 | h20
                          · exact absurd (h13.trans h20.symm) e42
                          · exact absurd (h20.trans h27.symm) e55
                          · skip
                            rcases fin3 (col 21) with h21 | h21 | h21
                            · exact absurd (h21.trans h25.symm) e56
                            · exact absurd (h3.trans h21.symm) e12
                            · exact absurd (h20.trans h21.symm) e54
                        · exact absurd (h7.trans h12.symm) e24
                    · exact absurd (h3.trans h19.symm) e11
                  · skip
                    rcases fin3 (col 3) with h3 | h3 | h3
                    · skip
                      rcases fin3 (col 7) with h7 | h7 | h7
                      · skip
                        rcases fin3 (col 14) with h14 | h14 | h14
                        · exact absurd (h7.trans h14.symm) e26
                        · exact absurd (h6.trans h14.symm) e21
                        · skip
                          rcases fin3 (col 2) with h2 | h2 | h2
                          · skip
                            rcases fin3 (col 1) with h1 | h1 | h1
                            · exact absurd (h1.trans h2.symm) e3
                            · skip
                              rcases fin3 (col 16) with h16 | h16 | h16
                              · exact absurd (h2.trans h16.symm) e7
                              · exact absurd (h6.trans h16.symm) e22
                              · skip
                                rcases fin3 (col 26) with h26 | h26 | h26
                                · skip
                                  rcases fin3 (col 8) with h8 | h8 | h8
                                  · exact absurd (h8.trans h26.symm) e29
                                  · skip
                                    rcases fin3 (col 15) with h15 | h15 | h15
                                    · exact absurd (h0.trans h15.symm) e1
                                    · exact absurd (h8.trans h15.symm) e28
                                    · skip
                                      rcases fin3 (col 28) with h28 | h28 | h28
                                      · exact absurd (h26.trans h28.symm) e60
                                      · exact absurd (h28.trans h29.symm) e62
                                      · exact absurd (h15.trans h28.symm) e46
                                  · exact absurd (h8.trans h31.symm) e31
                                · exact absurd (h1.trans h26.symm) e5
                                · exact absurd (h16.trans h26.symm) e48
                            · exact absurd (h1.trans h30.symm) e6
                          · skip
                            rcases fin3 (col 1) with h1 | h1 | h1
                            · skip
                              rcases fin3 (col 4) with h4 | h4 | h4
                              · skip
                                rcases fin3 (col 9) with h9 | h9 | h9
                                · exact absurd (h4.trans h9.symm) e13
                                · skip
                                  rcases fin3 (col 23) with h23 | h23 | h23
                                  · exact absurd (h1.trans h23.symm) e4
                                  · exact absurd (h9.trans h23.symm) e32
                                  · skip
                                    rcases fin3 (col 22) with h22 | h22 | h22
                                    · skip
                                      rcases fin3 (col 5) with h5 | h5 | h5
                                      · exact absurd (h5.trans h22.symm) e18
                                      · exact absurd (h5.trans h9.symm) e17
                                      · skip
                                        rcases fin3 (col 17) with h17 | h17 | h17
                                        · exact absurd (h17.trans h22.symm) e49
                                        · skip
                                          rcases fin3 (col 24) with h24 | h24 | h24
                                          · exact absurd (h4.trans h24.symm) e16
                                          · exact absurd (h17.trans h24.symm) e50
                                          · exact absurd (h5.trans h24.symm) e19
                                        · exact absurd (h14.trans h17.symm) e43
                                    · exact absurd (h2.trans h22.symm) e8
                                    · exact absurd (h22.trans h23.symm) e57
                                · exact absurd (h9.trans h30.symm) e33
                              · exact absurd (h4.trans h10.symm) e14
                              · skip
                                rcases fin3 (col 24) with h24 | h24 | h24
                                · exact absurd (h7.trans h24.symm) e27
                                · skip
                                  rcases fin3 (col 17) with h17 | h17 | h17
                                  · skip
                                    rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact absurd (h17.trans h22.symm) e49
                                    · exact absurd (h2.trans h22.symm) e8
                                    · skip
                                      rcases fin3 (col 5) with h5 | h5 | h5
                                      · skip
                                        rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact absurd (h5.trans h9.symm) e17
                                        · skip
                                          rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact absurd (h1.trans h23.symm) e4
                                          · exact absurd (h9.trans h23.symm) e32
                                          · exact absurd (h22.trans h23.symm) e57
                                        · exact absurd (h4.trans h9.symm) e13
                                      · exact absurd (h5.trans h24.symm) e19
                                      · exact absurd (h5.trans h22.symm) e18
                                  · exact absurd (h17.trans h24.symm) e50
                                  · exact absurd (h14.trans h17.symm) e43
                                · exact absurd (h4.trans h24.symm) e16
                            · exact absurd (h1.trans h2.symm) e3
                            · exact absurd (h1.trans h30.symm) e6
                          · skip
                            rcases fin3 (col 16) with h16 | h16 | h16
                            · skip
                              rcases fin3 (col 18) with h18 | h18 | h18
                              · exact absurd (h16.trans h18.symm) e47
                              · skip
                                rcases fin3 (col 22) with h22 | h22 | h22
                                · skip
                                  rcases fin3 (col 17) with h17 | h17 | h17
                                  · exact absurd (h17.trans h22.symm) e49
                                  · skip
                                    rcases fin3 (col 24) with h24 | h24 | h24
                                    · exact absurd (h7.trans h24.symm) e27
                                    · exact absurd (h17.trans h24.symm) e50
                                    · skip
                                      rcases fin3 (col 4) with h4 | h4 | h4
                                      · skip
                                        rcases fin3 (col 5) with h5 | h5 | h5
                                        · exact absurd (h5.trans h22.symm) e18
                                        · skip
                                          rcases fin3 (col 9) with h9 | h9 | h9
                                          · exact absurd (h4.trans h9.symm) e13
                                          · exact absurd (h5.trans h9.symm) e17
                                          · exact absurd (h9.trans h30.symm) e33
                                        · exact absurd (h5.trans h24.symm) e19
                                      · exact absurd (h4.trans h10.symm) e14
                                      · exact absurd (h4.trans h24.symm) e16
                                  · exact absurd (h14.trans h17.symm) e43
                                · exact absurd (h18.trans h22.symm) e51
                                · exact absurd (h2.trans h22.symm) e8
                              · exact absurd (h14.trans h18.symm) e44
                            · exact absurd (h6.trans h16.symm) e22
                            · exact absurd (h2.trans h16.symm) e7
                      · exact absurd (h7.trans h13.symm) e25
                      · exact absurd (h7.trans h12.symm) e24
                    · exact absurd (h3.trans h13.symm) e10
                    · exact absurd (h3.trans h19.symm) e11
                  · skip
                    rcases fin3 (col 4) with h4 | h4 | h4
                    · skip
                      rcases fin3 (col 9) with h9 | h9 | h9
                      · exact absurd (h4.trans h9.symm) e13
                      · skip
                        rcases fin3 (col 20) with h20 | h20 | h20
                        · skip
                          rcases fin3 (col 2) with h2 | h2 | h2
                          · skip
                            rcases fin3 (col 1) with h1 | h1 | h1
                            · exact absurd (h1.trans h2.symm) e3
                            · skip
                              rcases fin3 (col 16) with h16 | h16 | h16
                              · exact absurd (h2.trans h16.symm) e7
                              · exact absurd (h6.trans h16.symm) e22
                              · skip
                                rcases fin3 (col 26) with h26 | h26 | h26
                                · skip
                                  rcases fin3 (col 8) with h8 | h8 | h8
                                  · exact absurd (h8.trans h26.symm) e29
                                  · skip
                                    rcases fin3 (col 15) with h15 | h15 | h15
                                    · exact absurd (h0.trans h15.symm) e1
                                    · exact absurd (h8.trans h15.symm) e28
                                    · skip
                                      rcases fin3 (col 28) with h28 | h28 | h28
                                      · exact absurd (h26.trans h28.symm) e60
                                      · exact absurd (h28.trans h29.symm) e62
                                      · exact absurd (h15.trans h28.symm) e46
                                  · exact absurd (h8.trans h31.symm) e31
                                · exact absurd (h1.trans h26.symm) e5
                                · exact absurd (h16.trans h26.symm) e48
                            · exact absurd (h1.trans h30.symm) e6
                          · skip
                            rcases fin3 (col 1) with h1 | h1 | h1
                            · skip
                              rcases fin3 (col 23) with h23 | h23 | h23
                              · exact absurd (h1.trans h23.symm) e4
                              · exact absurd (h9.trans h23.symm) e32
                              · skip
                                rcases fin3 (col 22) with h22 | h22 | h22
                                · skip
                                  rcases fin3 (col 5) with h5 | h5 | h5
                                  · exact absurd (h5.trans h22.symm) e18
                                  · exact absurd (h5.trans h9.symm) e17
                                  · skip
                                    rcases fin3 (col 24) with h24 | h24 | h24
                                    · exact absurd (h4.trans h24.symm) e16
                                    · skip
                                      rcases fin3 (col 7) with h7 | h7 | h7
                                      · skip
                                        rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact absurd (h7.trans h14.symm) e26
                                        · exact absurd (h6.trans h14.symm) e21
                                        · skip
                                          rcases fin3 (col 17) with h17 | h17 | h17
                                          · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h17.trans h24.symm) e50
                                          · exact absurd (h14.trans h17.symm) e43
                                      · exact absurd (h7.trans h24.symm) e27
                                      · exact absurd (h7.trans h12.symm) e24
                                    · exact absurd (h5.trans h24.symm) e19
                                · exact absurd (h2.trans h22.symm) e8
                                · exact absurd (h22.trans h23.symm) e57
                            · exact absurd (h1.trans h2.symm) e3
                            · exact absurd (h1.trans h30.symm) e6
                          · skip
                            rcases fin3 (col 16) with h16 | h16 | h16
                            · skip
                              rcases fin3 (col 5) with h5 | h5 | h5
                              · skip
                                rcases fin3 (col 22) with h22 | h22 | h22
                                · exact absurd (h5.trans h22.symm) e18
                                · skip
                                  rcases fin3 (col 18) with h18 | h18 | h18
                                  · exact absurd (h16.trans h18.symm) e47
                                  · exact absurd (h18.trans h22.symm) e51
                                  · skip
                                    rcases fin3 (col 14) with h14 | h14 | h14
                                    · skip
                                      rcases fin3 (col 7) with h7 | h7 | h7
                                      · exact absurd (h7.trans h14.symm) e26
                                      · skip
                                        rcases fin3 (col 17) with h17 | h17 | h17
                                        · exact absurd (h14.trans h17.symm) e43
                                        · exact absurd (h17.trans h22.symm) e49
                                        · skip
                                          rcases fin3 (col 24) with h24 | h24 | h24
                                          · exact absurd (h4.trans h24.symm) e16
                                          · exact absurd (h7.trans h24.symm) e27
                                          · exact absurd (h17.trans h24.symm) e50
                                      · exact absurd (h7.trans h12.symm) e24
                                    · exact absurd (h6.trans h14.symm) e21
                                    · exact absurd (h14.trans h18.symm) e44
                                · exact absurd (h2.trans h22.symm) e8
                              · exact absurd (h5.trans h9.symm) e17
                              · skip
                                rcases fin3 (col 24) with h24 | h24 | h24
                                · exact absurd (h4.trans h24.symm) e16
                                · skip
                                  rcases fin3 (col 7) with h7 | h7 | h7
                                  · skip
                                    rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact absurd (h7.trans h14.symm) e26
                                    · exact absurd (h6.trans h14.symm) e21
                                    · skip
                                      rcases fin3 (col 17) with h17 | h17 | h17
                                      · skip
                                        rcases fin3 (col 18) with h18 | h18 | h18
                                        · exact absurd (h16.trans h18.symm) e47
                                        · skip
                                          rcases fin3 (col 22) with h22 | h22 | h22
                                          · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h18.trans h22.symm) e51
                                          · exact absurd (h2.trans h22.symm) e8
                                        · exact absurd (h14.trans h18.symm) e44
                                      · exact absurd (h17.trans h24.symm) e50
                                      · exact absurd (h14.trans h17.symm) e43
                                  · exact absurd (h7.trans h24.symm) e27
                                  · exact absurd (h7.trans h12.symm) e24
                                · exact absurd (h5.trans h24.symm) e19
                            · exact absurd (h6.trans h16.symm) e22
                            · exact absurd (h2.trans h16.symm) e7
                        · exact absurd (h20.trans h27.symm) e55
                        · exact absurd (h13.trans h20.symm) e42
                      · exact absurd (h9.trans h30.symm) e33
                    · exact absurd (h4.trans h10.symm) e14
                    · exact absurd (h4.trans h13.symm) e15
            · exact absurd (h6.trans h12.symm) e20
        · exact absurd (h19.trans h29.symm) e53
    · skip
      rcases fin3 (col 20) with h20 | h20 | h20
      · skip
        rcases fin3 (col 31) with h31 | h31 | h31
        · skip
          rcases fin3 (col 8) with h8 | h8 | h8
          · exact absurd (h8.trans h31.symm) e31
          · skip
            rcases fin3 (col 15) with h15 | h15 | h15
            · exact absurd (h0.trans h15.symm) e1
            · exact absurd (h8.trans h15.symm) e28
            · skip
              rcases fin3 (col 11) with h11 | h11 | h11
              · exact absurd (h11.trans h31.symm) e40
              · skip
                rcases fin3 (col 21) with h21 | h21 | h21
                · exact absurd (h21.trans h25.symm) e56
                · exact absurd (h11.trans h21.symm) e39
                · skip
                  rcases fin3 (col 30) with h30 | h30 | h30
                  · skip
                    rcases fin3 (col 1) with h1 | h1 | h1
                    · exact absurd (h1.trans h30.symm) e6
                    · skip
                      rcases fin3 (col 13) with h13 | h13 | h13
                      · exact absurd (h13.trans h20.symm) e42
                      · skip
                        rcases fin3 (col 3) with h3 | h3 | h3
                        · skip
                          rcases fin3 (col 4) with h4 | h4 | h4
                          · skip
                            rcases fin3 (col 19) with h19 | h19 | h19
                            · exact absurd (h3.trans h19.symm) e11
                            · exact absurd (h11.trans h19.symm) e38
                            · skip
                              rcases fin3 (col 29) with h29 | h29 | h29
                              · exact absurd (h25.trans h29.symm) e59
                              · skip
                                rcases fin3 (col 12) with h12 | h12 | h12
                                · exact absurd (h3.trans h12.symm) e9
                                · exact absurd (h12.trans h29.symm) e41
                                · skip
                                  rcases fin3 (col 7) with h7 | h7 | h7
                                  · skip
                                    rcases fin3 (col 28) with h28 | h28 | h28
                                    · skip
                                      rcases fin3 (col 6) with h6 | h6 | h6
                                      · exact absurd (h6.trans h28.symm) e23
                                      · skip
                                        rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact absurd (h7.trans h14.symm) e26
                                        · exact absurd (h6.trans h14.symm) e21
                                        · skip
                                          rcases fin3 (col 26) with h26 | h26 | h26
                                          · exact absurd (h26.trans h28.symm) e60
                                          · exact absurd (h8.trans h26.symm) e29
                                          · skip
                                            rcases fin3 (col 16) with h16 | h16 | h16
                                            · skip
                                              rcases fin3 (col 2) with h2 | h2 | h2
                                              · exact absurd (h2.trans h16.symm) e7
                                              · exact absurd (h1.trans h2.symm) e3
                                              · skip
                                                rcases fin3 (col 18) with h18 | h18 | h18
                                                · exact absurd (h16.trans h18.symm) e47
                                                · skip
                                                  rcases fin3 (col 22) with h22 | h22 | h22
                                                  · skip
                                                    rcases fin3 (col 17) with h17 | h17 | h17
                                                    · exact absurd (h17.trans h22.symm) e49
                                                    · skip
                                                      rcases fin3 (col 23) with h23 | h23 | h23
                                                      · exact absurd (h22.trans h23.symm) e57
                                                      · exact absurd (h1.trans h23.symm) e4
                                                      · skip
                                                        rcases fin3 (col 9) with h9 | h9 | h9
                                                        · exact absurd (h4.trans h9.symm) e13
                                                        · skip
                                                          rcases fin3 (col 5) with h5 | h5 | h5
                                                          · exact absurd (h5.trans h22.symm) e18
                                                          · exact absurd (h5.trans h9.symm) e17
                                                          · skip
                                                            rcases fin3 (col 24) with h24 | h24 | h24
                                                            · exact absurd (h4.trans h24.symm) e16
                                                            · exact absurd (h17.trans h24.symm) e50
                                                            · exact absurd (h5.trans h24.symm) e19
                                                        · exact absurd (h9.trans h23.symm) e32
                                                    · exact absurd (h14.trans h17.symm) e43
                                                  · exact absurd (h18.trans h22.symm) e51
                                                  · exact absurd (h2.trans h22.symm) e8
                                                · exact absurd (h14.trans h18.symm) e44
                                            · exact absurd (h6.trans h16.symm) e22
                                            · exact absurd (h16.trans h26.symm) e48
                                      · exact absurd (h6.trans h12.symm) e20
                                    · exact absurd (h28.trans h29.symm) e62
                                    · exact absurd (h15.trans h28.symm) e46
                                  · exact absurd (h7.trans h13.symm) e25
                                  · exact absurd (h7.trans h12.symm) e24
                              · exact absurd (h19.trans h29.symm) e53
                          · exact absurd (h4.trans h13.symm) e15
                          · exact absurd (h4.trans h10.symm) e14
                        · exact absurd (h3.trans h13.symm) e10
                        · exact absurd (h3.trans h21.symm) e12
                      · skip
                        rcases fin3 (col 26) with h26 | h26 | h26
                        · skip
                          rcases fin3 (col 28) with h28 | h28 | h28
                          · exact absurd (h26.trans h28.symm) e60
                          · skip
                            rcases fin3 (col 29) with h29 | h29 | h29
                            · exact absurd (h25.trans h29.symm) e59
                            · exact absurd (h28.trans h29.symm) e62
                            · skip
                              rcases fin3 (col 19) with h19 | h19 | h19
                              · skip
                                rcases fin3 (col 3) with h3 | h3 | h3
                                · exact absurd (h3.trans h19.symm) e11
                                · skip
                                  rcases fin3 (col 12) with h12 | h12 | h12
                                  · skip
                                    rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact absurd (h6.trans h12.symm) e20
                                    · exact absurd (h6.trans h28.symm) e23
                                    · skip
                                      rcases fin3 (col 7) with h7 | h7 | h7
                                      · exact absurd (h7.trans h12.symm) e24
                                      · skip
                                        rcases fin3 (col 14) with h14 | h14 | h14
                                        · skip
                                          rcases fin3 (col 16) with h16 | h16 | h16
                                          · exact absurd (h16.trans h26.symm) e48
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · exact absurd (h14.trans h18.symm) e44
                                            · exact absurd (h16.trans h18.symm) e47
                                            · skip
                                              rcases fin3 (col 4) with h4 | h4 | h4
                                              · skip
                                                rcases fin3 (col 24) with h24 | h24 | h24
                                                · exact absurd (h4.trans h24.symm) e16
                                                · exact absurd (h7.trans h24.symm) e27
                                                · skip
                                                  rcases fin3 (col 17) with h17 | h17 | h17
                                                  · exact absurd (h14.trans h17.symm) e43
                                                  · skip
                                                    rcases fin3 (col 22) with h22 | h22 | h22
                                                    · skip
                                                      rcases fin3 (col 2) with h2 | h2 | h2
                                                      · exact absurd (h2.trans h22.symm) e8
                                                      · exact absurd (h2.trans h16.symm) e7
                                                      · skip
                                                        rcases fin3 (col 5) with h5 | h5 | h5
                                                        · exact absurd (h5.trans h22.symm) e18
                                                        · skip
                                                          rcases fin3 (col 9) with h9 | h9 | h9
                                                          · exact absurd (h4.trans h9.symm) e13
                                                          · exact absurd (h5.trans h9.symm) e17
                                                          · skip
                                                            rcases fin3 (col 23) with h23 | h23 | h23
                                                            · exact absurd (h22.trans h23.symm) e57
                                                            · exact absurd (h1.trans h23.symm) e4
                                                            · exact absurd (h9.trans h23.symm) e32
                                                        · exact absurd (h5.trans h24.symm) e19
                                                    · exact absurd (h17.trans h22.symm) e49
                                                    · exact absurd (h18.trans h22.symm) e51
                                                  · exact absurd (h17.trans h24.symm) e50
                                              · skip
                                                rcases fin3 (col 9) with h9 | h9 | h9
                                                · exact absurd (h9.trans h30.symm) e33
                                                · exact absurd (h4.trans h9.symm) e13
                                                · skip
                                                  rcases fin3 (col 23) with h23 | h23 | h23
                                                  · skip
                                                    rcases fin3 (col 22) with h22 | h22 | h22
                                                    · exact absurd (h22.trans h23.symm) e57
                                                    · skip
                                                      rcases fin3 (col 5) with h5 | h5 | h5
                                                      · skip
                                                        rcases fin3 (col 17) with h17 | h17 | h17
                                                        · exact absurd (h14.trans h17.symm) e43
                                                        · exact absurd (h17.trans h22.symm) e49
                                                        · skip
                                                          rcases fin3 (col 24) with h24 | h24 | h24
                                                          · exact absurd (h5.trans h24.symm) e19
                                                          · exact absurd (h4.trans h24.symm) e16
                                                          · exact absurd (h17.trans h24.symm) e50
                                                      · exact absurd (h5.trans h22.symm) e18
                                                      · exact absurd (h5.trans h9.symm) e17
                                                    · exact absurd (h18.trans h22.symm) e51
                                                  · exact absurd (h1.trans h23.symm) e4
                                                  · exact absurd (h9.trans h23.symm) e32
                                              · exact absurd (h4.trans h10.symm) e14
                                          · exact absurd (h6.trans h16.symm) e22
                                        · exact absurd (h7.trans h14.symm) e26
                                        · exact absurd (h6.trans h14.symm) e21
                                      · exact absurd (h7.trans h13.symm) e25
                                  · exact absurd (h3.trans h12.symm) e9
                                  · exact absurd (h12.trans h29.symm) e41
                                · exact absurd (h3.trans h21.symm) e12
                              · exact absurd (h11.trans h19.symm) e38
                              · exact absurd (h19.trans h29.symm) e53
                          · exact absurd (h15.trans h28.symm) e46
                        · exact absurd (h8.trans h26.symm) e29
                        · skip
                          rcases fin3 (col 3) with h3 | h3 | h3
                          · skip
                            rcases fin3 (col 19) with h19 | h19 | h19
                            · exact absurd (h3.trans h19.symm) e11
                            · exact absurd (h11.trans h19.symm) e38
                            · skip
                              rcases fin3 (col 29) with h29 | h29 | h29
                              · exact absurd (h25.trans h29.symm) e59
                              · skip
                                rcases fin3 (col 12) with h12 | h12 | h12
                                · exact absurd (h3.trans h12.symm) e9
                                · exact absurd (h12.trans h29.symm) e41
                                · skip
                                  rcases fin3 (col 28) with h28 | h28 | h28
                                  · skip
                                    rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact absurd (h6.trans h28.symm) e23
                                    · skip
                                      rcases fin3 (col 16) with h16 | h16 | h16
                                      · skip
                                        rcases fin3 (col 2) with h2 | h2 | h2
                                        · exact absurd (h2.trans h16.symm) e7
                                        · exact absurd (h1.trans h2.symm) e3
                                        · skip
                                          rcases fin3 (col 5) with h5 | h5 | h5
                                          · skip
                                            rcases fin3 (col 22) with h22 | h22 | h22
                                            · exact absurd (h5.trans h22.symm) e18
                                            · skip
                                              rcases fin3 (col 18) with h18 | h18 | h18
                                              · exact absurd (h16.trans h18.symm) e47
                                              · exact absurd (h18.trans h22.symm) e51
                                              · skip
                                                rcases fin3 (col 14) with h14 | h14 | h14
                                                · skip
                                                  rcases fin3 (col 7) with h7 | h7 | h7
                                                  · exact absurd (h7.trans h14.symm) e26
                                                  · skip
                                                    rcases fin3 (col 17) with h17 | h17 | h17
                                                    · exact absurd (h14.trans h17.symm) e43
                                                    · exact absurd (h17.trans h22.symm) e49
                                                    · skip
                                                      rcases fin3 (col 24) with h24 | h24 | h24
                                                      · exact absurd (h5.trans h24.symm) e19
                                                      · exact absurd (h7.trans h24.symm) e27
                                                      · exact absurd (h17.trans h24.symm) e50
                                                  · exact absurd (h7.trans h12.symm) e24
                                                · exact absurd (h6.trans h14.symm) e21
                                                · exact absurd (h14.trans h18.symm) e44
                                            · exact absurd (h2.trans h22.symm) e8
                                          · skip
                                            rcases fin3 (col 9) with h9 | h9 | h9
                                            · exact absurd (h9.trans h30.symm) e33
                                            · exact absurd (h5.trans h9.symm) e17
                                            · skip
                                              rcases fin3 (col 22) with h22 | h22 | h22
                                              · skip
                                                rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact absurd (h22.trans h23.symm) e57
                                                · exact absurd (h1.trans h23.symm) e4
                                                · exact absurd (h9.trans h23.symm) e32
                                              · exact absurd (h5.trans h22.symm) e18
                                              · exact absurd (h2.trans h22.symm) e8
                                          · skip
                                            rcases fin3 (col 9) with h9 | h9 | h9
                                            · exact absurd (h9.trans h30.symm) e33
                                            · skip
                                              rcases fin3 (col 4) with h4 | h4 | h4
                                              · skip
                                                rcases fin3 (col 24) with h24 | h24 | h24
                                                · exact absurd (h4.trans h24.symm) e16
                                                · skip
                                                  rcases fin3 (col 7) with h7 | h7 | h7
                                                  · skip
                                                    rcases fin3 (col 14) with h14 | h14 | h14
                                                    · exact absurd (h7.trans h14.symm) e26
                                                    · exact absurd (h6.trans h14.symm) e21
                                                    · skip
                                                      rcases fin3 (col 17) with h17 | h17 | h17
                                                      · skip
                                                        rcases fin3 (col 18) with h18 | h18 | h18
                                                        · exact absurd (h16.trans h18.symm) e47
                                                        · skip
                                                          rcases fin3 (col 22) with h22 | h22 | h22
                                                          · exact absurd (h17.trans h22.symm) e49
                                                          · exact absurd (h18.trans h22.symm) e51
                                                          · exact absurd (h2.trans h22.symm) e8
                                                        · exact absurd (h14.trans h18.symm) e44
                                                      · exact absurd (h17.trans h24.symm) e50
                                                      · exact absurd (h14.trans h17.symm) e43
                                                  · exact absurd (h7.trans h24.symm) e27
                                                  · exact absurd (h7.trans h12.symm) e24
                                                · exact absurd (h5.trans h24.symm) e19
                                              · exact absurd (h4.trans h9.symm) e13
                                              · exact absurd (h4.trans h10.symm) e14
                                            · exact absurd (h5.trans h9.symm) e17
                                      · exact absurd (h6.trans h16.symm) e22
                                      · exact absurd (h16.trans h26.symm) e48
                                    · exact absurd (h6.trans h12.symm) e20
                                  · exact absurd (h28.trans h29.symm) e62
                                  · exact absurd (h26.trans h28.symm) e60
                              · exact absurd (h19.trans h29.symm) e53
                          · skip
                            rcases fin3 (col 7) with h7 | h7 | h7
                            · skip
                              rcases fin3 (col 12) with h12 | h12 | h12
                              · exact absurd (h7.trans h12.symm) e24
                              · exact absurd (h3.trans h12.symm) e9
                              · skip
                                rcases fin3 (col 29) with h29 | h29 | h29
                                · exact absurd (h25.trans h29.symm) e59
                                · skip
                                  rcases fin3 (col 28) with h28 | h28 | h28
                                  · skip
                                    rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact absurd (h6.trans h28.symm) e23
                                    · skip
                                      rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact absurd (h7.trans h14.symm) e26
                                      · exact absurd (h6.trans h14.symm) e21
                                      · skip
                                        rcases fin3 (col 16) with h16 | h16 | h16
                                        · skip
                                          rcases fin3 (col 2) with h2 | h2 | h2
                                          · exact absurd (h2.trans h16.symm) e7
                                          · exact absurd (h1.trans h2.symm) e3
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · exact absurd (h16.trans h18.symm) e47
                                            · skip
                                              rcases fin3 (col 22) with h22 | h22 | h22
                                              · skip
                                                rcases fin3 (col 17) with h17 | h17 | h17
                                                · exact absurd (h17.trans h22.symm) e49
                                                · skip
                                                  rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact absurd (h22.trans h23.symm) e57
                                                  · exact absurd (h1.trans h23.symm) e4
                                                  · skip
                                                    rcases fin3 (col 9) with h9 | h9 | h9
                                                    · exact absurd (h9.trans h30.symm) e33
                                                    · skip
                                                      rcases fin3 (col 4) with h4 | h4 | h4
                                                      · skip
                                                        rcases fin3 (col 5) with h5 | h5 | h5
                                                        · exact absurd (h5.trans h22.symm) e18
                                                        · exact absurd (h5.trans h9.symm) e17
                                                        · skip
                                                          rcases fin3 (col 24) with h24 | h24 | h24
                                                          · exact absurd (h4.trans h24.symm) e16
                                                          · exact absurd (h17.trans h24.symm) e50
                                                          · exact absurd (h5.trans h24.symm) e19
                                                      · exact absurd (h4.trans h9.symm) e13
                                                      · exact absurd (h4.trans h10.symm) e14
                                                    · exact absurd (h9.trans h23.symm) e32
                                                · exact absurd (h14.trans h17.symm) e43
                                              · exact absurd (h18.trans h22.symm) e51
                                              · exact absurd (h2.trans h22.symm) e8
                                            · exact absurd (h14.trans h18.symm) e44
                                        · exact absurd (h6.trans h16.symm) e22
                                        · exact absurd (h16.trans h26.symm) e48
                                    · exact absurd (h6.trans h12.symm) e20
                                  · exact absurd (h28.trans h29.symm) e62
                                  · exact absurd (h26.trans h28.symm) e60
                                · exact absurd (h12.trans h29.symm) e41
                            · skip
                              rcases fin3 (col 5) with h5 | h5 | h5
                              · skip
                                rcases fin3 (col 24) with h24 | h24 | h24
                                · exact absurd (h5.trans h24.symm) e19
                                · exact absurd (h7.trans h24.symm) e27
                                · skip
                                  rcases fin3 (col 6) with h6 | h6 | h6
                                  · skip
                                    rcases fin3 (col 12) with h12 | h12 | h12
                                    · exact absurd (h6.trans h12.symm) e20
                                    · exact absurd (h3.trans h12.symm) e9
                                    · skip
                                      rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact absurd (h6.trans h14.symm) e21
                                      · exact absurd (h7.trans h14.symm) e26
                                      · skip
                                        rcases fin3 (col 16) with h16 | h16 | h16
                                        · exact absurd (h6.trans h16.symm) e22
                                        · skip
                                          rcases fin3 (col 18) with h18 | h18 | h18
                                          · skip
                                            rcases fin3 (col 28) with h28 | h28 | h28
                                            · exact absurd (h6.trans h28.symm) e23
                                            · skip
                                              rcases fin3 (col 29) with h29 | h29 | h29
                                              · exact absurd (h25.trans h29.symm) e59
                                              · exact absurd (h28.trans h29.symm) e62
                                              · exact absurd (h12.trans h29.symm) e41
                                            · exact absurd (h26.trans h28.symm) e60
                                          · exact absurd (h16.trans h18.symm) e47
                                          · exact absurd (h14.trans h18.symm) e44
                                        · exact absurd (h16.trans h26.symm) e48
                                  · skip
                                    rcases fin3 (col 16) with h16 | h16 | h16
                                    · skip
                                      rcases fin3 (col 2) with h2 | h2 | h2
                                      · exact absurd (h2.trans h16.symm) e7
                                      · exact absurd (h1.trans h2.symm) e3
                                      · skip
                                        rcases fin3 (col 22) with h22 | h22 | h22
                                        · exact absurd (h5.trans h22.symm) e18
                                        · skip
                                          rcases fin3 (col 17) with h17 | h17 | h17
                                          · skip
                                            rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact absurd (h14.trans h17.symm) e43
                                            · exact absurd (h6.trans h14.symm) e21
                                            · skip
                                              rcases fin3 (col 18) with h18 | h18 | h18
                                              · exact absurd (h16.trans h18.symm) e47
                                              · exact absurd (h18.trans h22.symm) e51
                                              · exact absurd (h14.trans h18.symm) e44
                                          · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h17.trans h24.symm) e50
                                        · exact absurd (h2.trans h22.symm) e8
                                    · exact absurd (h6.trans h16.symm) e22
                                    · exact absurd (h16.trans h26.symm) e48
                                  · skip
                                    rcases fin3 (col 12) with h12 | h12 | h12
                                    · skip
                                      rcases fin3 (col 14) with h14 | h14 | h14
                                      · skip
                                        rcases fin3 (col 17) with h17 | h17 | h17
                                        · exact absurd (h14.trans h17.symm) e43
                                        · skip
                                          rcases fin3 (col 22) with h22 | h22 | h22
                                          · exact absurd (h5.trans h22.symm) e18
                                          · exact absurd (h17.trans h22.symm) e49
                                          · skip
                                            rcases fin3 (col 2) with h2 | h2 | h2
                                            · skip
                                              rcases fin3 (col 16) with h16 | h16 | h16
                                              · exact absurd (h2.trans h16.symm) e7
                                              · skip
                                                rcases fin3 (col 18) with h18 | h18 | h18
                                                · exact absurd (h14.trans h18.symm) e44
                                                · exact absurd (h16.trans h18.symm) e47
                                                · exact absurd (h18.trans h22.symm) e51
                                              · exact absurd (h16.trans h26.symm) e48
                                            · exact absurd (h1.trans h2.symm) e3
                                            · exact absurd (h2.trans h22.symm) e8
                                        · exact absurd (h17.trans h24.symm) e50
                                      · exact absurd (h7.trans h14.symm) e26
                                      · exact absurd (h6.trans h14.symm) e21
                                    · exact absurd (h3.trans h12.symm) e9
                                    · exact absurd (h6.trans h12.symm) e20
                              · skip
                                rcases fin3 (col 9) with h9 | h9 | h9
                                · exact absurd (h9.trans h30.symm) e33
                                · exact absurd (h5.trans h9.symm) e17
                                · skip
                                  rcases fin3 (col 23) with h23 | h23 | h23
                                  · skip
                                    rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact absurd (h22.trans h23.symm) e57
                                    · exact absurd (h5.trans h22.symm) e18
                                    · skip
                                      rcases fin3 (col 2) with h2 | h2 | h2
                                      · skip
                                        rcases fin3 (col 16) with h16 | h16 | h16
                                        · exact absurd (h2.trans h16.symm) e7
                                        · skip
                                          rcases fin3 (col 18) with h18 | h18 | h18
                                          · skip
                                            rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact absurd (h14.trans h18.symm) e44
                                            · exact absurd (h7.trans h14.symm) e26
                                            · skip
                                              rcases fin3 (col 6) with h6 | h6 | h6
                                              · skip
                                                rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact absurd (h6.trans h12.symm) e20
                                                · exact absurd (h3.trans h12.symm) e9
                                                · skip
                                                  rcases fin3 (col 28) with h28 | h28 | h28
                                                  · exact absurd (h6.trans h28.symm) e23
                                                  · skip
                                                    rcases fin3 (col 29) with h29 | h29 | h29
                                                    · exact absurd (h25.trans h29.symm) e59
                                                    · exact absurd (h28.trans h29.symm) e62
                                                    · exact absurd (h12.trans h29.symm) e41
                                                  · exact absurd (h26.trans h28.symm) e60
                                              · exact absurd (h6.trans h16.symm) e22
                                              · exact absurd (h6.trans h14.symm) e21
                                          · exact absurd (h16.trans h18.symm) e47
                                          · exact absurd (h18.trans h22.symm) e51
                                        · exact absurd (h16.trans h26.symm) e48
                                      · exact absurd (h1.trans h2.symm) e3
                                      · exact absurd (h2.trans h22.symm) e8
                                  · exact absurd (h1.trans h23.symm) e4
                                  · exact absurd (h9.trans h23.symm) e32
                              · skip
                                rcases fin3 (col 9) with h9 | h9 | h9
                                · exact absurd (h9.trans h30.symm) e33
                                · skip
                                  rcases fin3 (col 4) with h4 | h4 | h4
                                  · skip
                                    rcases fin3 (col 24) with h24 | h24 | h24
                                    · exact absurd (h4.trans h24.symm) e16
                                    · exact absurd (h7.trans h24.symm) e27
                                    · exact absurd (h5.trans h24.symm) e19
                                  · exact absurd (h4.trans h9.symm) e13
                                  · exact absurd (h4.trans h10.symm) e14
                                · exact absurd (h5.trans h9.symm) e17
                            · exact absurd (h7.trans h13.symm) e25
                          · exact absurd (h3.trans h21.symm) e12
                    · skip
                      rcases fin3 (col 26) with h26 | h26 | h26
                      · skip
                        rcases fin3 (col 28) with h28 | h28 | h28
                        · exact absurd (h26.trans h28.symm) e60
                        · skip
                          rcases fin3 (col 29) with h29 | h29 | h29
                          · exact absurd (h25.trans h29.symm) e59
                          · exact absurd (h28.trans h29.symm) e62
                          · skip
                            rcases fin3 (col 19) with h19 | h19 | h19
                            · skip
                              rcases fin3 (col 3) with h3 | h3 | h3
                              · exact absurd (h3.trans h19.symm) e11
                              · skip
                                rcases fin3 (col 12) with h12 | h12 | h12
                                · skip
                                  rcases fin3 (col 6) with h6 | h6 | h6
                                  · exact absurd (h6.trans h12.symm) e20
                                  · exact absurd (h6.trans h28.symm) e23
                                  · skip
                                    rcases fin3 (col 13) with h13 | h13 | h13
                                    · exact absurd (h13.trans h20.symm) e42
                                    · exact absurd (h3.trans h13.symm) e10
                                    · skip
                                      rcases fin3 (col 7) with h7 | h7 | h7
                                      · exact absurd (h7.trans h12.symm) e24
                                      · skip
                                        rcases fin3 (col 14) with h14 | h14 | h14
                                        · skip
                                          rcases fin3 (col 16) with h16 | h16 | h16
                                          · exact absurd (h16.trans h26.symm) e48
                                          · skip
                                            rcases fin3 (col 2) with h2 | h2 | h2
                                            · skip
                                              rcases fin3 (col 18) with h18 | h18 | h18
                                              · exact absurd (h14.trans h18.symm) e44
                                              · exact absurd (h16.trans h18.symm) e47
                                              · skip
                                                rcases fin3 (col 22) with h22 | h22 | h22
                                                · exact absurd (h2.trans h22.symm) e8
                                                · skip
                                                  rcases fin3 (col 17) with h17 | h17 | h17
                                                  · exact absurd (h14.trans h17.symm) e43
                                                  · exact absurd (h17.trans h22.symm) e49
                                                  · skip
                                                    rcases fin3 (col 23) with h23 | h23 | h23
                                                    · skip
                                                      rcases fin3 (col 24) with h24 | h24 | h24
                                                      · skip
                                                        rcases fin3 (col 4) with h4 | h4 | h4
                                                        · exact absurd (h4.trans h24.symm) e16
                                                        · skip
                                                          rcases fin3 (col 5) with h5 | h5 | h5
                                                          · exact absurd (h5.trans h24.symm) e19
                                                          · exact absurd (h5.trans h22.symm) e18
                                                          · skip
                                                            rcases fin3 (col 9) with h9 | h9 | h9
                                                            · exact absurd (h9.trans h30.symm) e33
                                                            · exact absurd (h4.trans h9.symm) e13
                                                            · exact absurd (h5.trans h9.symm) e17
                                                        · exact absurd (h4.trans h10.symm) e14
                                                      · exact absurd (h7.trans h24.symm) e27
                                                      · exact absurd (h17.trans h24.symm) e50
                                                    · exact absurd (h22.trans h23.symm) e57
                                                    · exact absurd (h1.trans h23.symm) e4
                                                · exact absurd (h18.trans h22.symm) e51
                                            · exact absurd (h2.trans h16.symm) e7
                                            · exact absurd (h1.trans h2.symm) e3
                                          · exact absurd (h6.trans h16.symm) e22
                                        · exact absurd (h7.trans h14.symm) e26
                                        · exact absurd (h6.trans h14.symm) e21
                                      · exact absurd (h7.trans h13.symm) e25
                                · exact absurd (h3.trans h12.symm) e9
                                · exact absurd (h12.trans h29.symm) e41
                              · exact absurd (h3.trans h21.symm) e12
                            · exact absurd (h11.trans h19.symm) e38
                            · exact absurd (h19.trans h29.symm) e53
                        · exact absurd (h15.trans h28.symm) e46
                      · exact absurd (h8.trans h26.symm) e29
                      · exact absurd (h1.trans h26.symm) e5
                  · exact absurd (h8.trans h30.symm) e30
                  · exact absurd (h10.trans h30.symm) e35
              · exact absurd (h11.trans h15.symm) e37
          · skip
            rcases fin3 (col 15) with h15 | h15 | h15
            · exact absurd (h0.trans h15.symm) e1
            · skip
              rcases fin3 (col 11) with h11 | h11 | h11
              · exact absurd (h11.trans h31.symm) e40
              · exact absurd (h11.trans h15.symm) e37
              · skip
                rcases fin3 (col 19) with h19 | h19 | h19
                · skip
                  rcases fin3 (col 21) with h21 | h21 | h21
                  · exact absurd (h21.trans h25.symm) e56
                  · skip
                    rcases fin3 (col 3) with h3 | h3 | h3
                    · exact absurd (h3.trans h19.symm) e11
                    · exact absurd (h3.trans h21.symm) e12
                    · skip
                      rcases fin3 (col 13) with h13 | h13 | h13
                      · exact absurd (h13.trans h20.symm) e42
                      · skip
                        rcases fin3 (col 4) with h4 | h4 | h4
                        · skip
                          rcases fin3 (col 24) with h24 | h24 | h24
                          · exact absurd (h4.trans h24.symm) e16
                          · skip
                            rcases fin3 (col 26) with h26 | h26 | h26
                            · skip
                              rcases fin3 (col 28) with h28 | h28 | h28
                              · exact absurd (h26.trans h28.symm) e60
                              · exact absurd (h15.trans h28.symm) e46
                              · skip
                                rcases fin3 (col 29) with h29 | h29 | h29
                                · exact absurd (h25.trans h29.symm) e59
                                · skip
                                  rcases fin3 (col 12) with h12 | h12 | h12
                                  · skip
                                    rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact absurd (h6.trans h12.symm) e20
                                    · skip
                                      rcases fin3 (col 7) with h7 | h7 | h7
                                      · exact absurd (h7.trans h12.symm) e24
                                      · exact absurd (h7.trans h24.symm) e27
                                      · skip
                                        rcases fin3 (col 14) with h14 | h14 | h14
                                        · skip
                                          rcases fin3 (col 16) with h16 | h16 | h16
                                          · exact absurd (h16.trans h26.symm) e48
                                          · exact absurd (h6.trans h16.symm) e22
                                          · skip
                                            rcases fin3 (col 17) with h17 | h17 | h17
                                            · exact absurd (h14.trans h17.symm) e43
                                            · exact absurd (h17.trans h24.symm) e50
                                            · skip
                                              rcases fin3 (col 18) with h18 | h18 | h18
                                              · exact absurd (h14.trans h18.symm) e44
                                              · skip
                                                rcases fin3 (col 22) with h22 | h22 | h22
                                                · skip
                                                  rcases fin3 (col 2) with h2 | h2 | h2
                                                  · exact absurd (h2.trans h22.symm) e8
                                                  · skip
                                                    rcases fin3 (col 1) with h1 | h1 | h1
                                                    · exact absurd (h1.trans h26.symm) e5
                                                    · exact absurd (h1.trans h2.symm) e3
                                                    · skip
                                                      rcases fin3 (col 5) with h5 | h5 | h5
                                                      · exact absurd (h5.trans h22.symm) e18
                                                      · exact absurd (h5.trans h24.symm) e19
                                                      · skip
                                                        rcases fin3 (col 9) with h9 | h9 | h9
                                                        · exact absurd (h4.trans h9.symm) e13
                                                        · skip
                                                          rcases fin3 (col 23) with h23 | h23 | h23
                                                          · exact absurd (h22.trans h23.symm) e57
                                                          · exact absurd (h9.trans h23.symm) e32
                                                          · exact absurd (h1.trans h23.symm) e4
                                                        · exact absurd (h5.trans h9.symm) e17
                                                  · exact absurd (h2.trans h16.symm) e7
                                                · exact absurd (h18.trans h22.symm) e51
                                                · exact absurd (h17.trans h22.symm) e49
                                              · exact absurd (h16.trans h18.symm) e47
                                        · exact absurd (h6.trans h14.symm) e21
                                        · exact absurd (h7.trans h14.symm) e26
                                    · exact absurd (h6.trans h28.symm) e23
                                  · exact absurd (h12.trans h29.symm) e41
                                  · exact absurd (h3.trans h12.symm) e9
                                · exact absurd (h28.trans h29.symm) e62
                            · skip
                              rcases fin3 (col 5) with h5 | h5 | h5
                              · skip
                                rcases fin3 (col 6) with h6 | h6 | h6
                                · skip
                                  rcases fin3 (col 12) with h12 | h12 | h12
                                  · exact absurd (h6.trans h12.symm) e20
                                  · skip
                                    rcases fin3 (col 16) with h16 | h16 | h16
                                    · exact absurd (h6.trans h16.symm) e22
                                    · exact absurd (h16.trans h26.symm) e48
                                    · skip
                                      rcases fin3 (col 28) with h28 | h28 | h28
                                      · exact absurd (h6.trans h28.symm) e23
                                      · exact absurd (h26.trans h28.symm) e60
                                      · skip
                                        rcases fin3 (col 29) with h29 | h29 | h29
                                        · exact absurd (h25.trans h29.symm) e59
                                        · exact absurd (h12.trans h29.symm) e41
                                        · exact absurd (h28.trans h29.symm) e62
                                  · exact absurd (h3.trans h12.symm) e9
                                · skip
                                  rcases fin3 (col 12) with h12 | h12 | h12
                                  · skip
                                    rcases fin3 (col 7) with h7 | h7 | h7
                                    · exact absurd (h7.trans h12.symm) e24
                                    · exact absurd (h7.trans h24.symm) e27
                                    · skip
                                      rcases fin3 (col 14) with h14 | h14 | h14
                                      · skip
                                        rcases fin3 (col 17) with h17 | h17 | h17
                                        · exact absurd (h14.trans h17.symm) e43
                                        · exact absurd (h17.trans h24.symm) e50
                                        · skip
                                          rcases fin3 (col 22) with h22 | h22 | h22
                                          · exact absurd (h5.trans h22.symm) e18
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · exact absurd (h14.trans h18.symm) e44
                                            · exact absurd (h18.trans h22.symm) e51
                                            · skip
                                              rcases fin3 (col 16) with h16 | h16 | h16
                                              · skip
                                                rcases fin3 (col 2) with h2 | h2 | h2
                                                · exact absurd (h2.trans h16.symm) e7
                                                · exact absurd (h2.trans h22.symm) e8
                                                · skip
                                                  rcases fin3 (col 1) with h1 | h1 | h1
                                                  · skip
                                                    rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact absurd (h1.trans h23.symm) e4
                                                    · exact absurd (h22.trans h23.symm) e57
                                                    · skip
                                                      rcases fin3 (col 9) with h9 | h9 | h9
                                                      · exact absurd (h4.trans h9.symm) e13
                                                      · skip
                                                        rcases fin3 (col 30) with h30 | h30 | h30
                                                        · exact absurd (h1.trans h30.symm) e6
                                                        · exact absurd (h9.trans h30.symm) e33
                                                        · exact absurd (h8.trans h30.symm) e30
                                                      · exact absurd (h9.trans h23.symm) e32
                                                  · exact absurd (h1.trans h26.symm) e5
                                                  · exact absurd (h1.trans h2.symm) e3
                                              · exact absurd (h16.trans h26.symm) e48
                                              · exact absurd (h16.trans h18.symm) e47
                                          · exact absurd (h17.trans h22.symm) e49
                                      · exact absurd (h6.trans h14.symm) e21
                                      · exact absurd (h7.trans h14.symm) e26
                                  · exact absurd (h6.trans h12.symm) e20
                                  · exact absurd (h3.trans h12.symm) e9
                                · skip
                                  rcases fin3 (col 16) with h16 | h16 | h16
                                  · skip
                                    rcases fin3 (col 28) with h28 | h28 | h28
                                    · skip
                                      rcases fin3 (col 1) with h1 | h1 | h1
                                      · skip
                                        rcases fin3 (col 30) with h30 | h30 | h30
                                        · exact absurd (h1.trans h30.symm) e6
                                        · skip
                                          rcases fin3 (col 9) with h9 | h9 | h9
                                          · exact absurd (h4.trans h9.symm) e13
                                          · exact absurd (h9.trans h30.symm) e33
                                          · skip
                                            rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact absurd (h1.trans h23.symm) e4
                                            · skip
                                              rcases fin3 (col 22) with h22 | h22 | h22
                                              · exact absurd (h5.trans h22.symm) e18
                                              · exact absurd (h22.trans h23.symm) e57
                                              · skip
                                                rcases fin3 (col 2) with h2 | h2 | h2
                                                · exact absurd (h2.trans h16.symm) e7
                                                · skip
                                                  rcases fin3 (col 17) with h17 | h17 | h17
                                                  · skip
                                                    rcases fin3 (col 14) with h14 | h14 | h14
                                                    · exact absurd (h14.trans h17.symm) e43
                                                    · skip
                                                      rcases fin3 (col 18) with h18 | h18 | h18
                                                      · exact absurd (h16.trans h18.symm) e47
                                                      · exact absurd (h14.trans h18.symm) e44
                                                      · exact absurd (h18.trans h22.symm) e51
                                                    · exact absurd (h6.trans h14.symm) e21
                                                  · exact absurd (h17.trans h24.symm) e50
                                                  · exact absurd (h17.trans h22.symm) e49
                                                · exact absurd (h2.trans h22.symm) e8
                                            · exact absurd (h9.trans h23.symm) e32
                                        · exact absurd (h8.trans h30.symm) e30
                                      · exact absurd (h1.trans h26.symm) e5
                                      · skip
                                        rcases fin3 (col 2) with h2 | h2 | h2
                                        · exact absurd (h2.trans h16.symm) e7
                                        · skip
                                          rcases fin3 (col 22) with h22 | h22 | h22
                                          · exact absurd (h5.trans h22.symm) e18
                                          · exact absurd (h2.trans h22.symm) e8
                                          · skip
                                            rcases fin3 (col 17) with h17 | h17 | h17
                                            · skip
                                              rcases fin3 (col 14) with h14 | h14 | h14
                                              · exact absurd (h14.trans h17.symm) e43
                                              · skip
                                                rcases fin3 (col 18) with h18 | h18 | h18
                                                · exact absurd (h16.trans h18.symm) e47
                                                · exact absurd (h14.trans h18.symm) e44
                                                · exact absurd (h18.trans h22.symm) e51
                                              · exact absurd (h6.trans h14.symm) e21
                                            · exact absurd (h17.trans h24.symm) e50
                                            · exact absurd (h17.trans h22.symm) e49
                                        · exact absurd (h1.trans h2.symm) e3
                                    · exact absurd (h26.trans h28.symm) e60
                                    · exact absurd (h6.trans h28.symm) e23
                                  · exact absurd (h16.trans h26.symm) e48
                                  · exact absurd (h6.trans h16.symm) e22
                              · exact absurd (h5.trans h24.symm) e19
                              · skip
                                rcases fin3 (col 9) with h9 | h9 | h9
                                · exact absurd (h4.trans h9.symm) e13
                                · skip
                                  rcases fin3 (col 30) with h30 | h30 | h30
                                  · skip
                                    rcases fin3 (col 1) with h1 | h1 | h1
                                    · exact absurd (h1.trans h30.symm) e6
                                    · exact absurd (h1.trans h26.symm) e5
                                    · skip
                                      rcases fin3 (col 23) with h23 | h23 | h23
                                      · skip
                                        rcases fin3 (col 22) with h22 | h22 | h22
                                        · exact absurd (h22.trans h23.symm) e57
                                        · skip
                                          rcases fin3 (col 2) with h2 | h2 | h2
                                          · skip
                                            rcases fin3 (col 16) with h16 | h16 | h16
                                            · exact absurd (h2.trans h16.symm) e7
                                            · exact absurd (h16.trans h26.symm) e48
                                            · skip
                                              rcases fin3 (col 18) with h18 | h18 | h18
                                              · skip
                                                rcases fin3 (col 6) with h6 | h6 | h6
                                                · skip
                                                  rcases fin3 (col 12) with h12 | h12 | h12
                                                  · exact absurd (h6.trans h12.symm) e20
                                                  · skip
                                                    rcases fin3 (col 28) with h28 | h28 | h28
                                                    · exact absurd (h6.trans h28.symm) e23
                                                    · exact absurd (h26.trans h28.symm) e60
                                                    · skip
                                                      rcases fin3 (col 29) with h29 | h29 | h29
                                                      · exact absurd (h25.trans h29.symm) e59
                                                      · exact absurd (h12.trans h29.symm) e41
                                                      · exact absurd (h28.trans h29.symm) e62
                                                  · exact absurd (h3.trans h12.symm) e9
                                                · skip
                                                  rcases fin3 (col 12) with h12 | h12 | h12
                                                  · skip
                                                    rcases fin3 (col 7) with h7 | h7 | h7
                                                    · exact absurd (h7.trans h12.symm) e24
                                                    · exact absurd (h7.trans h24.symm) e27
                                                    · skip
                                                      rcases fin3 (col 14) with h14 | h14 | h14
                                                      · exact absurd (h14.trans h18.symm) e44
                                                      · exact absurd (h6.trans h14.symm) e21
                                                      · exact absurd (h7.trans h14.symm) e26
                                                  · exact absurd (h6.trans h12.symm) e20
                                                  · exact absurd (h3.trans h12.symm) e9
                                                · exact absurd (h6.trans h16.symm) e22
                                              · exact absurd (h18.trans h22.symm) e51
                                              · exact absurd (h16.trans h18.symm) e47
                                          · exact absurd (h2.trans h22.symm) e8
                                          · exact absurd (h1.trans h2.symm) e3
                                        · exact absurd (h5.trans h22.symm) e18
                                      · exact absurd (h9.trans h23.symm) e32
                                      · exact absurd (h1.trans h23.symm) e4
                                  · exact absurd (h9.trans h30.symm) e33
                                  · exact absurd (h8.trans h30.symm) e30
                                · exact absurd (h5.trans h9.symm) e17
                            · exact absurd (h8.trans h26.symm) e29
                          · skip
                            rcases fin3 (col 7) with h7 | h7 | h7
                            · skip
                              rcases fin3 (col 12) with h12 | h12 | h12
                              · exact absurd (h7.trans h12.symm) e24
                              · skip
                                rcases fin3 (col 29) with h29 | h29 | h29
                                · exact absurd (h25.trans h29.symm) e59
                                · exact absurd (h12.trans h29.symm) e41
                                · skip
                                  rcases fin3 (col 28) with h28 | h28 | h28
                                  · skip
                                    rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact absurd (h6.trans h28.symm) e23
                                    · exact absurd (h6.trans h12.symm) e20
                                    · skip
                                      rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact absurd (h7.trans h14.symm) e26
                                      · skip
                                        rcases fin3 (col 17) with h17 | h17 | h17
                                        · skip
                                          rcases fin3 (col 26) with h26 | h26 | h26
                                          · exact absurd (h26.trans h28.symm) e60
                                          · skip
                                            rcases fin3 (col 16) with h16 | h16 | h16
                                            · skip
                                              rcases fin3 (col 18) with h18 | h18 | h18
                                              · exact absurd (h16.trans h18.symm) e47
                                              · exact absurd (h14.trans h18.symm) e44
                                              · skip
                                                rcases fin3 (col 22) with h22 | h22 | h22
                                                · exact absurd (h17.trans h22.symm) e49
                                                · skip
                                                  rcases fin3 (col 2) with h2 | h2 | h2
                                                  · exact absurd (h2.trans h16.symm) e7
                                                  · exact absurd (h2.trans h22.symm) e8
                                                  · skip
                                                    rcases fin3 (col 1) with h1 | h1 | h1
                                                    · skip
                                                      rcases fin3 (col 5) with h5 | h5 | h5
                                                      · skip
                                                        rcases fin3 (col 23) with h23 | h23 | h23
                                                        · exact absurd (h1.trans h23.symm) e4
                                                        · exact absurd (h22.trans h23.symm) e57
                                                        · skip
                                                          rcases fin3 (col 9) with h9 | h9 | h9
                                                          · exact absurd (h4.trans h9.symm) e13
                                                          · skip
                                                            rcases fin3 (col 30) with h30 | h30 | h30
                                                            · exact absurd (h1.trans h30.symm) e6
                                                            · exact absurd (h9.trans h30.symm) e33
                                                            · exact absurd (h8.trans h30.symm) e30
                                                          · exact absurd (h9.trans h23.symm) e32
                                                      · exact absurd (h5.trans h22.symm) e18
                                                      · exact absurd (h5.trans h24.symm) e19
                                                    · exact absurd (h1.trans h26.symm) e5
                                                    · exact absurd (h1.trans h2.symm) e3
                                                · exact absurd (h18.trans h22.symm) e51
                                            · exact absurd (h16.trans h26.symm) e48
                                            · exact absurd (h6.trans h16.symm) e22
                                          · exact absurd (h8.trans h26.symm) e29
                                        · exact absurd (h14.trans h17.symm) e43
                                        · exact absurd (h17.trans h24.symm) e50
                                      · exact absurd (h6.trans h14.symm) e21
                                  · exact absurd (h15.trans h28.symm) e46
                                  · exact absurd (h28.trans h29.symm) e62
                              · exact absurd (h3.trans h12.symm) e9
                            · exact absurd (h7.trans h13.symm) e25
                            · exact absurd (h7.trans h24.symm) e27
                        · exact absurd (h4.trans h13.symm) e15
                        · exact absurd (h4.trans h10.symm) e14
                      · exact absurd (h3.trans h13.symm) e10
                  · exact absurd (h11.trans h21.symm) e39
                · exact absurd (h19.trans h27.symm) e52
                · exact absurd (h11.trans h19.symm) e38
            · exact absurd (h8.trans h15.symm) e28
        · exact absurd (h27.trans h31.symm) e61
        · exact absurd (h10.trans h31.symm) e36
      · exact absurd (h20.trans h27.symm) e55
      · exact absurd (h10.trans h20.symm) e34
  · exact absurd (h0.trans h27.symm) e2
  · skip
    rcases fin3 (col 15) with h15 | h15 | h15
    · exact absurd (h15.trans h25.symm) e45
    · skip
      rcases fin3 (col 10) with h10 | h10 | h10
      · skip
        rcases fin3 (col 20) with h20 | h20 | h20
        · exact absurd (h10.trans h20.symm) e34
        · exact absurd (h20.trans h27.symm) e55
        · skip
          rcases fin3 (col 21) with h21 | h21 | h21
          · exact absurd (h21.trans h25.symm) e56
          · skip
            rcases fin3 (col 31) with h31 | h31 | h31
            · exact absurd (h10.trans h31.symm) e36
            · exact absurd (h27.trans h31.symm) e61
            · skip
              rcases fin3 (col 8) with h8 | h8 | h8
              · skip
                rcases fin3 (col 11) with h11 | h11 | h11
                · skip
                  rcases fin3 (col 19) with h19 | h19 | h19
                  · exact absurd (h11.trans h19.symm) e38
                  · exact absurd (h19.trans h27.symm) e52
                  · skip
                    rcases fin3 (col 3) with h3 | h3 | h3
                    · skip
                      rcases fin3 (col 13) with h13 | h13 | h13
                      · exact absurd (h3.trans h13.symm) e10
                      · skip
                        rcases fin3 (col 4) with h4 | h4 | h4
                        · exact absurd (h4.trans h10.symm) e14
                        · exact absurd (h4.trans h13.symm) e15
                        · skip
                          rcases fin3 (col 29) with h29 | h29 | h29
                          · exact absurd (h25.trans h29.symm) e59
                          · skip
                            rcases fin3 (col 12) with h12 | h12 | h12
                            · exact absurd (h3.trans h12.symm) e9
                            · exact absurd (h12.trans h29.symm) e41
                            · skip
                              rcases fin3 (col 7) with h7 | h7 | h7
                              · skip
                                rcases fin3 (col 24) with h24 | h24 | h24
                                · exact absurd (h7.trans h24.symm) e27
                                · skip
                                  rcases fin3 (col 16) with h16 | h16 | h16
                                  · skip
                                    rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact absurd (h6.trans h16.symm) e22
                                    · skip
                                      rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact absurd (h7.trans h14.symm) e26
                                      · exact absurd (h6.trans h14.symm) e21
                                      · skip
                                        rcases fin3 (col 17) with h17 | h17 | h17
                                        · skip
                                          rcases fin3 (col 18) with h18 | h18 | h18
                                          · exact absurd (h16.trans h18.symm) e47
                                          · skip
                                            rcases fin3 (col 22) with h22 | h22 | h22
                                            · exact absurd (h17.trans h22.symm) e49
                                            · exact absurd (h18.trans h22.symm) e51
                                            · skip
                                              rcases fin3 (col 2) with h2 | h2 | h2
                                              · exact absurd (h2.trans h16.symm) e7
                                              · skip
                                                rcases fin3 (col 5) with h5 | h5 | h5
                                                · skip
                                                  rcases fin3 (col 9) with h9 | h9 | h9
                                                  · exact absurd (h5.trans h9.symm) e17
                                                  · skip
                                                    rcases fin3 (col 23) with h23 | h23 | h23
                                                    · skip
                                                      rcases fin3 (col 1) with h1 | h1 | h1
                                                      · exact absurd (h1.trans h23.symm) e4
                                                      · exact absurd (h1.trans h2.symm) e3
                                                      · skip
                                                        rcases fin3 (col 30) with h30 | h30 | h30
                                                        · exact absurd (h8.trans h30.symm) e30
                                                        · exact absurd (h9.trans h30.symm) e33
                                                        · exact absurd (h1.trans h30.symm) e6
                                                    · exact absurd (h9.trans h23.symm) e32
                                                    · exact absurd (h22.trans h23.symm) e57
                                                  · exact absurd (h4.trans h9.symm) e13
                                                · exact absurd (h5.trans h24.symm) e19
                                                · exact absurd (h5.trans h22.symm) e18
                                              · exact absurd (h2.trans h22.symm) e8
                                          · exact absurd (h14.trans h18.symm) e44
                                        · exact absurd (h17.trans h24.symm) e50
                                        · exact absurd (h14.trans h17.symm) e43
                                    · exact absurd (h6.trans h12.symm) e20
                                  · skip
                                    rcases fin3 (col 6) with h6 | h6 | h6
                                    · skip
                                      rcases fin3 (col 26) with h26 | h26 | h26
                                      · exact absurd (h8.trans h26.symm) e29
                                      · exact absurd (h16.trans h26.symm) e48
                                      · skip
                                        rcases fin3 (col 28) with h28 | h28 | h28
                                        · exact absurd (h6.trans h28.symm) e23
                                        · exact absurd (h28.trans h29.symm) e62
                                        · exact absurd (h26.trans h28.symm) e60
                                    · exact absurd (h6.trans h16.symm) e22
                                    · exact absurd (h6.trans h12.symm) e20
                                  · skip
                                    rcases fin3 (col 26) with h26 | h26 | h26
                                    · exact absurd (h8.trans h26.symm) e29
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · skip
                                        rcases fin3 (col 2) with h2 | h2 | h2
                                        · exact absurd (h2.trans h22.symm) e8
                                        · skip
                                          rcases fin3 (col 5) with h5 | h5 | h5
                                          · exact absurd (h5.trans h22.symm) e18
                                          · exact absurd (h5.trans h24.symm) e19
                                          · skip
                                            rcases fin3 (col 17) with h17 | h17 | h17
                                            · exact absurd (h17.trans h22.symm) e49
                                            · exact absurd (h17.trans h24.symm) e50
                                            · skip
                                              rcases fin3 (col 14) with h14 | h14 | h14
                                              · exact absurd (h7.trans h14.symm) e26
                                              · skip
                                                rcases fin3 (col 18) with h18 | h18 | h18
                                                · exact absurd (h18.trans h22.symm) e51
                                                · exact absurd (h14.trans h18.symm) e44
                                                · exact absurd (h16.trans h18.symm) e47
                                              · exact absurd (h14.trans h17.symm) e43
                                        · exact absurd (h2.trans h16.symm) e7
                                      · skip
                                        rcases fin3 (col 2) with h2 | h2 | h2
                                        · skip
                                          rcases fin3 (col 1) with h1 | h1 | h1
                                          · exact absurd (h1.trans h2.symm) e3
                                          · exact absurd (h1.trans h26.symm) e5
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · skip
                                              rcases fin3 (col 23) with h23 | h23 | h23
                                              · skip
                                                rcases fin3 (col 9) with h9 | h9 | h9
                                                · exact absurd (h9.trans h23.symm) e32
                                                · skip
                                                  rcases fin3 (col 30) with h30 | h30 | h30
                                                  · exact absurd (h8.trans h30.symm) e30
                                                  · exact absurd (h9.trans h30.symm) e33
                                                  · exact absurd (h1.trans h30.symm) e6
                                                · exact absurd (h4.trans h9.symm) e13
                                              · exact absurd (h22.trans h23.symm) e57
                                              · exact absurd (h1.trans h23.symm) e4
                                            · exact absurd (h18.trans h22.symm) e51
                                            · exact absurd (h16.trans h18.symm) e47
                                        · exact absurd (h2.trans h22.symm) e8
                                        · exact absurd (h2.trans h16.symm) e7
                                      · skip
                                        rcases fin3 (col 5) with h5 | h5 | h5
                                        · skip
                                          rcases fin3 (col 9) with h9 | h9 | h9
                                          · exact absurd (h5.trans h9.symm) e17
                                          · skip
                                            rcases fin3 (col 17) with h17 | h17 | h17
                                            · skip
                                              rcases fin3 (col 23) with h23 | h23 | h23
                                              · skip
                                                rcases fin3 (col 1) with h1 | h1 | h1
                                                · exact absurd (h1.trans h23.symm) e4
                                                · exact absurd (h1.trans h26.symm) e5
                                                · skip
                                                  rcases fin3 (col 30) with h30 | h30 | h30
                                                  · exact absurd (h8.trans h30.symm) e30
                                                  · exact absurd (h9.trans h30.symm) e33
                                                  · exact absurd (h1.trans h30.symm) e6
                                              · exact absurd (h9.trans h23.symm) e32
                                              · exact absurd (h22.trans h23.symm) e57
                                            · exact absurd (h17.trans h24.symm) e50
                                            · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h4.trans h9.symm) e13
                                        · exact absurd (h5.trans h24.symm) e19
                                        · exact absurd (h5.trans h22.symm) e18
                                    · exact absurd (h16.trans h26.symm) e48
                                · exact absurd (h4.trans h24.symm) e16
                              · exact absurd (h7.trans h13.symm) e25
                              · exact absurd (h7.trans h12.symm) e24
                          · exact absurd (h19.trans h29.symm) e53
                      · exact absurd (h13.trans h20.symm) e42
                    · exact absurd (h3.trans h21.symm) e12
                    · exact absurd (h3.trans h19.symm) e11
                · exact absurd (h11.trans h21.symm) e39
                · exact absurd (h11.trans h31.symm) e40
              · exact absurd (h8.trans h15.symm) e28
              · exact absurd (h8.trans h31.symm) e31
          · exact absurd (h20.trans h21.symm) e54
      · skip
        rcases fin3 (col 8) with h8 | h8 | h8
        · skip
          rcases fin3 (col 30) with h30 | h30 | h30
          · exact absurd (h8.trans h30.symm) e30
          · exact absurd (h10.trans h30.symm) e35
          · skip
            rcases fin3 (col 31) with h31 | h31 | h31
            · exact absurd (h8.trans h31.symm) e31
            · exact absurd (h27.trans h31.symm) e61
            · skip
              rcases fin3 (col 11) with h11 | h11 | h11
              · skip
                rcases fin3 (col 19) with h19 | h19 | h19
                · exact absurd (h11.trans h19.symm) e38
                · exact absurd (h19.trans h27.symm) e52
                · skip
                  rcases fin3 (col 29) with h29 | h29 | h29
                  · exact absurd (h25.trans h29.symm) e59
                  · skip
                    rcases fin3 (col 12) with h12 | h12 | h12
                    · skip
                      rcases fin3 (col 3) with h3 | h3 | h3
                      · exact absurd (h3.trans h12.symm) e9
                      · skip
                        rcases fin3 (col 21) with h21 | h21 | h21
                        · exact absurd (h11.trans h21.symm) e39
                        · exact absurd (h3.trans h21.symm) e12
                        · skip
                          rcases fin3 (col 20) with h20 | h20 | h20
                          · skip
                            rcases fin3 (col 13) with h13 | h13 | h13
                            · exact absurd (h13.trans h20.symm) e42
                            · exact absurd (h3.trans h13.symm) e10
                            · skip
                              rcases fin3 (col 4) with h4 | h4 | h4
                              · skip
                                rcases fin3 (col 7) with h7 | h7 | h7
                                · exact absurd (h7.trans h12.symm) e24
                                · skip
                                  rcases fin3 (col 9) with h9 | h9 | h9
                                  · exact absurd (h4.trans h9.symm) e13
                                  · skip
                                    rcases fin3 (col 24) with h24 | h24 | h24
                                    · exact absurd (h4.trans h24.symm) e16
                                    · exact absurd (h7.trans h24.symm) e27
                                    · skip
                                      rcases fin3 (col 5) with h5 | h5 | h5
                                      · skip
                                        rcases fin3 (col 2) with h2 | h2 | h2
                                        · skip
                                          rcases fin3 (col 1) with h1 | h1 | h1
                                          · exact absurd (h1.trans h2.symm) e3
                                          · skip
                                            rcases fin3 (col 26) with h26 | h26 | h26
                                            · exact absurd (h8.trans h26.symm) e29
                                            · exact absurd (h1.trans h26.symm) e5
                                            · skip
                                              rcases fin3 (col 16) with h16 | h16 | h16
                                              · exact absurd (h2.trans h16.symm) e7
                                              · skip
                                                rcases fin3 (col 6) with h6 | h6 | h6
                                                · exact absurd (h6.trans h12.symm) e20
                                                · exact absurd (h6.trans h16.symm) e22
                                                · skip
                                                  rcases fin3 (col 14) with h14 | h14 | h14
                                                  · skip
                                                    rcases fin3 (col 17) with h17 | h17 | h17
                                                    · exact absurd (h14.trans h17.symm) e43
                                                    · skip
                                                      rcases fin3 (col 18) with h18 | h18 | h18
                                                      · exact absurd (h14.trans h18.symm) e44
                                                      · exact absurd (h16.trans h18.symm) e47
                                                      · skip
                                                        rcases fin3 (col 22) with h22 | h22 | h22
                                                        · exact absurd (h2.trans h22.symm) e8
                                                        · exact absurd (h17.trans h22.symm) e49
                                                        · exact absurd (h18.trans h22.symm) e51
                                                    · exact absurd (h17.trans h24.symm) e50
                                                  · exact absurd (h7.trans h14.symm) e26
                                                  · exact absurd (h6.trans h14.symm) e21
                                              · exact absurd (h16.trans h26.symm) e48
                                          · exact absurd (h1.trans h30.symm) e6
                                        · skip
                                          rcases fin3 (col 1) with h1 | h1 | h1
                                          · skip
                                            rcases fin3 (col 22) with h22 | h22 | h22
                                            · exact absurd (h5.trans h22.symm) e18
                                            · exact absurd (h2.trans h22.symm) e8
                                            · skip
                                              rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact absurd (h1.trans h23.symm) e4
                                              · exact absurd (h9.trans h23.symm) e32
                                              · exact absurd (h22.trans h23.symm) e57
                                          · exact absurd (h1.trans h2.symm) e3
                                          · exact absurd (h1.trans h30.symm) e6
                                        · skip
                                          rcases fin3 (col 22) with h22 | h22 | h22
                                          · exact absurd (h5.trans h22.symm) e18
                                          · skip
                                            rcases fin3 (col 17) with h17 | h17 | h17
                                            · skip
                                              rcases fin3 (col 14) with h14 | h14 | h14
                                              · exact absurd (h14.trans h17.symm) e43
                                              · exact absurd (h7.trans h14.symm) e26
                                              · skip
                                                rcases fin3 (col 6) with h6 | h6 | h6
                                                · exact absurd (h6.trans h12.symm) e20
                                                · skip
                                                  rcases fin3 (col 16) with h16 | h16 | h16
                                                  · skip
                                                    rcases fin3 (col 18) with h18 | h18 | h18
                                                    · exact absurd (h16.trans h18.symm) e47
                                                    · exact absurd (h18.trans h22.symm) e51
                                                    · exact absurd (h14.trans h18.symm) e44
                                                  · exact absurd (h6.trans h16.symm) e22
                                                  · exact absurd (h2.trans h16.symm) e7
                                                · exact absurd (h6.trans h14.symm) e21
                                            · exact absurd (h17.trans h22.symm) e49
                                            · exact absurd (h17.trans h24.symm) e50
                                          · exact absurd (h2.trans h22.symm) e8
                                      · exact absurd (h5.trans h9.symm) e17
                                      · exact absurd (h5.trans h24.symm) e19
                                  · exact absurd (h9.trans h30.symm) e33
                                · exact absurd (h7.trans h13.symm) e25
                              · exact absurd (h4.trans h10.symm) e14
                              · exact absurd (h4.trans h13.symm) e15
                          · exact absurd (h20.trans h27.symm) e55
                          · exact absurd (h20.trans h21.symm) e54
                      · exact absurd (h3.trans h19.symm) e11
                    · exact absurd (h12.trans h29.symm) e41
                    · skip
                      rcases fin3 (col 1) with h1 | h1 | h1
                      · skip
                        rcases fin3 (col 24) with h24 | h24 | h24
                        · skip
                          rcases fin3 (col 4) with h4 | h4 | h4
                          · exact absurd (h4.trans h24.symm) e16
                          · exact absurd (h4.trans h10.symm) e14
                          · skip
                            rcases fin3 (col 7) with h7 | h7 | h7
                            · exact absurd (h7.trans h24.symm) e27
                            · skip
                              rcases fin3 (col 13) with h13 | h13 | h13
                              · skip
                                rcases fin3 (col 3) with h3 | h3 | h3
                                · exact absurd (h3.trans h13.symm) e10
                                · skip
                                  rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact absurd (h13.trans h20.symm) e42
                                  · exact absurd (h20.trans h27.symm) e55
                                  · skip
                                    rcases fin3 (col 21) with h21 | h21 | h21
                                    · exact absurd (h11.trans h21.symm) e39
                                    · exact absurd (h3.trans h21.symm) e12
                                    · exact absurd (h20.trans h21.symm) e54
                                · exact absurd (h3.trans h19.symm) e11
                              · exact absurd (h7.trans h13.symm) e25
                              · exact absurd (h4.trans h13.symm) e15
                            · exact absurd (h7.trans h12.symm) e24
                        · skip
                          rcases fin3 (col 7) with h7 | h7 | h7
                          · skip
                            rcases fin3 (col 16) with h16 | h16 | h16
                            · skip
                              rcases fin3 (col 6) with h6 | h6 | h6
                              · exact absurd (h6.trans h16.symm) e22
                              · skip
                                rcases fin3 (col 14) with h14 | h14 | h14
                                · exact absurd (h7.trans h14.symm) e26
                                · exact absurd (h6.trans h14.symm) e21
                                · skip
                                  rcases fin3 (col 17) with h17 | h17 | h17
                                  · skip
                                    rcases fin3 (col 18) with h18 | h18 | h18
                                    · exact absurd (h16.trans h18.symm) e47
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h17.trans h22.symm) e49
                                      · exact absurd (h18.trans h22.symm) e51
                                      · skip
                                        rcases fin3 (col 2) with h2 | h2 | h2
                                        · exact absurd (h2.trans h16.symm) e7
                                        · skip
                                          rcases fin3 (col 5) with h5 | h5 | h5
                                          · skip
                                            rcases fin3 (col 9) with h9 | h9 | h9
                                            · exact absurd (h5.trans h9.symm) e17
                                            · skip
                                              rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact absurd (h1.trans h23.symm) e4
                                              · exact absurd (h9.trans h23.symm) e32
                                              · exact absurd (h22.trans h23.symm) e57
                                            · exact absurd (h9.trans h30.symm) e33
                                          · exact absurd (h5.trans h24.symm) e19
                                          · exact absurd (h5.trans h22.symm) e18
                                        · exact absurd (h2.trans h22.symm) e8
                                    · exact absurd (h14.trans h18.symm) e44
                                  · exact absurd (h17.trans h24.symm) e50
                                  · exact absurd (h14.trans h17.symm) e43
                              · exact absurd (h6.trans h12.symm) e20
                            · skip
                              rcases fin3 (col 2) with h2 | h2 | h2
                              · exact absurd (h1.trans h2.symm) e3
                              · exact absurd (h2.trans h16.symm) e7
                              · skip
                                rcases fin3 (col 6) with h6 | h6 | h6
                                · skip
                                  rcases fin3 (col 26) with h26 | h26 | h26
                                  · exact absurd (h8.trans h26.symm) e29
                                  · exact absurd (h16.trans h26.symm) e48
                                  · skip
                                    rcases fin3 (col 28) with h28 | h28 | h28
                                    · exact absurd (h6.trans h28.symm) e23
                                    · exact absurd (h28.trans h29.symm) e62
                                    · exact absurd (h26.trans h28.symm) e60
                                · exact absurd (h6.trans h16.symm) e22
                                · exact absurd (h6.trans h12.symm) e20
                            · skip
                              rcases fin3 (col 2) with h2 | h2 | h2
                              · exact absurd (h1.trans h2.symm) e3
                              · skip
                                rcases fin3 (col 26) with h26 | h26 | h26
                                · exact absurd (h8.trans h26.symm) e29
                                · skip
                                  rcases fin3 (col 5) with h5 | h5 | h5
                                  · skip
                                    rcases fin3 (col 9) with h9 | h9 | h9
                                    · exact absurd (h5.trans h9.symm) e17
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h5.trans h22.symm) e18
                                      · exact absurd (h2.trans h22.symm) e8
                                      · skip
                                        rcases fin3 (col 23) with h23 | h23 | h23
                                        · exact absurd (h1.trans h23.symm) e4
                                        · exact absurd (h9.trans h23.symm) e32
                                        · exact absurd (h22.trans h23.symm) e57
                                    · exact absurd (h9.trans h30.symm) e33
                                  · exact absurd (h5.trans h24.symm) e19
                                  · skip
                                    rcases fin3 (col 22) with h22 | h22 | h22
                                    · skip
                                      rcases fin3 (col 17) with h17 | h17 | h17
                                      · exact absurd (h17.trans h22.symm) e49
                                      · exact absurd (h17.trans h24.symm) e50
                                      · skip
                                        rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact absurd (h7.trans h14.symm) e26
                                        · skip
                                          rcases fin3 (col 18) with h18 | h18 | h18
                                          · exact absurd (h18.trans h22.symm) e51
                                          · exact absurd (h14.trans h18.symm) e44
                                          · exact absurd (h16.trans h18.symm) e47
                                        · exact absurd (h14.trans h17.symm) e43
                                    · exact absurd (h2.trans h22.symm) e8
                                    · exact absurd (h5.trans h22.symm) e18
                                · exact absurd (h16.trans h26.symm) e48
                              · exact absurd (h2.trans h16.symm) e7
                          · exact absurd (h7.trans h24.symm) e27
                          · exact absurd (h7.trans h12.symm) e24
                        · skip
                          rcases fin3 (col 4) with h4 | h4 | h4
                          · skip
                            rcases fin3 (col 9) with h9 | h9 | h9
                            · exact absurd (h4.trans h9.symm) e13
                            · skip
                              rcases fin3 (col 5) with h5 | h5 | h5
                              · skip
                                rcases fin3 (col 23) with h23 | h23 | h23
                                · exact absurd (h1.trans h23.symm) e4
                                · exact absurd (h9.trans h23.symm) e32
                                · skip
                                  rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact absurd (h5.trans h22.symm) e18
                                  · skip
                                    rcases fin3 (col 2) with h2 | h2 | h2
                                    · exact absurd (h1.trans h2.symm) e3
                                    · exact absurd (h2.trans h22.symm) e8
                                    · skip
                                      rcases fin3 (col 17) with h17 | h17 | h17
                                      · skip
                                        rcases fin3 (col 6) with h6 | h6 | h6
                                        · skip
                                          rcases fin3 (col 16) with h16 | h16 | h16
                                          · exact absurd (h6.trans h16.symm) e22
                                          · skip
                                            rcases fin3 (col 26) with h26 | h26 | h26
                                            · exact absurd (h8.trans h26.symm) e29
                                            · exact absurd (h16.trans h26.symm) e48
                                            · skip
                                              rcases fin3 (col 28) with h28 | h28 | h28
                                              · exact absurd (h6.trans h28.symm) e23
                                              · exact absurd (h28.trans h29.symm) e62
                                              · exact absurd (h26.trans h28.symm) e60
                                          · exact absurd (h2.trans h16.symm) e7
                                        · skip
                                          rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact absurd (h14.trans h17.symm) e43
                                          · exact absurd (h6.trans h14.symm) e21
                                          · skip
                                            rcases fin3 (col 16) with h16 | h16 | h16
                                            · skip
                                              rcases fin3 (col 18) with h18 | h18 | h18
                                              · exact absurd (h16.trans h18.symm) e47
                                              · exact absurd (h18.trans h22.symm) e51
                                              · exact absurd (h14.trans h18.symm) e44
                                            · exact absurd (h6.trans h16.symm) e22
                                            · exact absurd (h2.trans h16.symm) e7
                                        · exact absurd (h6.trans h12.symm) e20
                                      · exact absurd (h17.trans h22.symm) e49
                                      · exact absurd (h17.trans h24.symm) e50
                                  · exact absurd (h22.trans h23.symm) e57
                              · exact absurd (h5.trans h9.symm) e17
                              · exact absurd (h5.trans h24.symm) e19
                            · exact absurd (h9.trans h30.symm) e33
                          · exact absurd (h4.trans h10.symm) e14
                          · exact absurd (h4.trans h24.symm) e16
                      · skip
                        rcases fin3 (col 26) with h26 | h26 | h26
                        · exact absurd (h8.trans h26.symm) e29
                        · exact absurd (h1.trans h26.symm) e5
                        · skip
                          rcases fin3 (col 28) with h28 | h28 | h28
                          · skip
                            rcases fin3 (col 6) with h6 | h6 | h6
                            · exact absurd (h6.trans h28.symm) e23
                            · skip
                              rcases fin3 (col 16) with h16 | h16 | h16
                              · skip
                                rcases fin3 (col 2) with h2 | h2 | h2
                                · exact absurd (h2.trans h16.symm) e7
                                · exact absurd (h1.trans h2.symm) e3
                                · skip
                                  rcases fin3 (col 24) with h24 | h24 | h24
                                  · skip
                                    rcases fin3 (col 4) with h4 | h4 | h4
                                    · exact absurd (h4.trans h24.symm) e16
                                    · exact absurd (h4.trans h10.symm) e14
                                    · skip
                                      rcases fin3 (col 7) with h7 | h7 | h7
                                      · exact absurd (h7.trans h24.symm) e27
                                      · skip
                                        rcases fin3 (col 13) with h13 | h13 | h13
                                        · skip
                                          rcases fin3 (col 3) with h3 | h3 | h3
                                          · exact absurd (h3.trans h13.symm) e10
                                          · skip
                                            rcases fin3 (col 20) with h20 | h20 | h20
                                            · exact absurd (h13.trans h20.symm) e42
                                            · exact absurd (h20.trans h27.symm) e55
                                            · skip
                                              rcases fin3 (col 21) with h21 | h21 | h21
                                              · exact absurd (h11.trans h21.symm) e39
                                              · exact absurd (h3.trans h21.symm) e12
                                              · exact absurd (h20.trans h21.symm) e54
                                          · exact absurd (h3.trans h19.symm) e11
                                        · exact absurd (h7.trans h13.symm) e25
                                        · exact absurd (h4.trans h13.symm) e15
                                      · exact absurd (h7.trans h12.symm) e24
                                  · skip
                                    rcases fin3 (col 7) with h7 | h7 | h7
                                    · skip
                                      rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact absurd (h7.trans h14.symm) e26
                                      · exact absurd (h6.trans h14.symm) e21
                                      · skip
                                        rcases fin3 (col 17) with h17 | h17 | h17
                                        · skip
                                          rcases fin3 (col 18) with h18 | h18 | h18
                                          · exact absurd (h16.trans h18.symm) e47
                                          · skip
                                            rcases fin3 (col 22) with h22 | h22 | h22
                                            · exact absurd (h17.trans h22.symm) e49
                                            · exact absurd (h18.trans h22.symm) e51
                                            · exact absurd (h2.trans h22.symm) e8
                                          · exact absurd (h14.trans h18.symm) e44
                                        · exact absurd (h17.trans h24.symm) e50
                                        · exact absurd (h14.trans h17.symm) e43
                                    · exact absurd (h7.trans h24.symm) e27
                                    · exact absurd (h7.trans h12.symm) e24
                                  · skip
                                    rcases fin3 (col 4) with h4 | h4 | h4
                                    · skip
                                      rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact absurd (h4.trans h9.symm) e13
                                      · skip
                                        rcases fin3 (col 5) with h5 | h5 | h5
                                        · skip
                                          rcases fin3 (col 22) with h22 | h22 | h22
                                          · exact absurd (h5.trans h22.symm) e18
                                          · skip
                                            rcases fin3 (col 17) with h17 | h17 | h17
                                            · skip
                                              rcases fin3 (col 14) with h14 | h14 | h14
                                              · exact absurd (h14.trans h17.symm) e43
                                              · exact absurd (h6.trans h14.symm) e21
                                              · skip
                                                rcases fin3 (col 18) with h18 | h18 | h18
                                                · exact absurd (h16.trans h18.symm) e47
                                                · exact absurd (h18.trans h22.symm) e51
                                                · exact absurd (h14.trans h18.symm) e44
                                            · exact absurd (h17.trans h22.symm) e49
                                            · exact absurd (h17.trans h24.symm) e50
                                          · exact absurd (h2.trans h22.symm) e8
                                        · exact absurd (h5.trans h9.symm) e17
                                        · exact absurd (h5.trans h24.symm) e19
                                      · exact absurd (h9.trans h30.symm) e33
                                    · exact absurd (h4.trans h10.symm) e14
                                    · exact absurd (h4.trans h24.symm) e16
                              · exact absurd (h6.trans h16.symm) e22
                              · exact absurd (h16.trans h26.symm) e48
                            · exact absurd (h6.trans h12.symm) e20
                          · exact absurd (h28.trans h29.symm) e62
                          · exact absurd (h26.trans h28.symm) e60
                      · exact absurd (h1.trans h30.symm) e6
                  · exact absurd (h19.trans h29.symm) e53
              · exact absurd (h11.trans h15.symm) e37
              · exact absurd (h11.trans h31.symm) e40
        · exact absurd (h8.trans h15.symm) e28
        · skip
          rcases fin3 (col 30) with h30 | h30 | h30
          · skip
            rcases fin3 (col 31) with h31 | h31 | h31
            · skip
              rcases fin3 (col 11) with h11 | h11 | h11
              · exact absurd (h11.trans h31.symm) e40
              · exact absurd (h11.trans h15.symm) e37
              · skip
                rcases fin3 (col 19) with h19 | h19 | h19
                · skip
                  rcases fin3 (col 21) with h21 | h21 | h21
                  · exact absurd (h21.trans h25.symm) e56
                  · skip
                    rcases fin3 (col 3) with h3 | h3 | h3
                    · exact absurd (h3.trans h19.symm) e11
                    · exact absurd (h3.trans h21.symm) e12
                    · skip
                      rcases fin3 (col 1) with h1 | h1 | h1
                      · exact absurd (h1.trans h30.symm) e6
                      · skip
                        rcases fin3 (col 26) with h26 | h26 | h26
                        · skip
                          rcases fin3 (col 28) with h28 | h28 | h28
                          · exact absurd (h26.trans h28.symm) e60
                          · exact absurd (h15.trans h28.symm) e46
                          · skip
                            rcases fin3 (col 29) with h29 | h29 | h29
                            · exact absurd (h25.trans h29.symm) e59
                            · skip
                              rcases fin3 (col 12) with h12 | h12 | h12
                              · skip
                                rcases fin3 (col 6) with h6 | h6 | h6
                                · exact absurd (h6.trans h12.symm) e20
                                · skip
                                  rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact absurd (h16.trans h26.symm) e48
                                  · exact absurd (h6.trans h16.symm) e22
                                  · skip
                                    rcases fin3 (col 2) with h2 | h2 | h2
                                    · skip
                                      rcases fin3 (col 7) with h7 | h7 | h7
                                      · exact absurd (h7.trans h12.symm) e24
                                      · skip
                                        rcases fin3 (col 13) with h13 | h13 | h13
                                        · skip
                                          rcases fin3 (col 4) with h4 | h4 | h4
                                          · exact absurd (h4.trans h13.symm) e15
                                          · exact absurd (h4.trans h10.symm) e14
                                          · skip
                                            rcases fin3 (col 9) with h9 | h9 | h9
                                            · exact absurd (h9.trans h30.symm) e33
                                            · skip
                                              rcases fin3 (col 20) with h20 | h20 | h20
                                              · exact absurd (h13.trans h20.symm) e42
                                              · exact absurd (h20.trans h27.symm) e55
                                              · skip
                                                rcases fin3 (col 24) with h24 | h24 | h24
                                                · skip
                                                  rcases fin3 (col 5) with h5 | h5 | h5
                                                  · exact absurd (h5.trans h24.symm) e19
                                                  · exact absurd (h5.trans h9.symm) e17
                                                  · skip
                                                    rcases fin3 (col 22) with h22 | h22 | h22
                                                    · exact absurd (h2.trans h22.symm) e8
                                                    · skip
                                                      rcases fin3 (col 17) with h17 | h17 | h17
                                                      · exact absurd (h17.trans h24.symm) e50
                                                      · exact absurd (h17.trans h22.symm) e49
                                                      · skip
                                                        rcases fin3 (col 14) with h14 | h14 | h14
                                                        · skip
                                                          rcases fin3 (col 18) with h18 | h18 | h18
                                                          · exact absurd (h14.trans h18.symm) e44
                                                          · exact absurd (h18.trans h22.symm) e51
                                                          · exact absurd (h16.trans h18.symm) e47
                                                        · exact absurd (h6.trans h14.symm) e21
                                                        · exact absurd (h14.trans h17.symm) e43
                                                    · exact absurd (h5.trans h22.symm) e18
                                                · exact absurd (h7.trans h24.symm) e27
                                                · exact absurd (h4.trans h24.symm) e16
                                            · exact absurd (h4.trans h9.symm) e13
                                        · exact absurd (h7.trans h13.symm) e25
                                        · exact absurd (h3.trans h13.symm) e10
                                      · skip
                                        rcases fin3 (col 14) with h14 | h14 | h14
                                        · skip
                                          rcases fin3 (col 18) with h18 | h18 | h18
                                          · exact absurd (h14.trans h18.symm) e44
                                          · skip
                                            rcases fin3 (col 22) with h22 | h22 | h22
                                            · exact absurd (h2.trans h22.symm) e8
                                            · exact absurd (h18.trans h22.symm) e51
                                            · skip
                                              rcases fin3 (col 17) with h17 | h17 | h17
                                              · exact absurd (h14.trans h17.symm) e43
                                              · skip
                                                rcases fin3 (col 23) with h23 | h23 | h23
                                                · skip
                                                  rcases fin3 (col 24) with h24 | h24 | h24
                                                  · skip
                                                    rcases fin3 (col 4) with h4 | h4 | h4
                                                    · exact absurd (h4.trans h24.symm) e16
                                                    · exact absurd (h4.trans h10.symm) e14
                                                    · skip
                                                      rcases fin3 (col 5) with h5 | h5 | h5
                                                      · exact absurd (h5.trans h24.symm) e19
                                                      · skip
                                                        rcases fin3 (col 9) with h9 | h9 | h9
                                                        · exact absurd (h9.trans h30.symm) e33
                                                        · exact absurd (h5.trans h9.symm) e17
                                                        · exact absurd (h4.trans h9.symm) e13
                                                      · exact absurd (h5.trans h22.symm) e18
                                                  · exact absurd (h17.trans h24.symm) e50
                                                  · exact absurd (h7.trans h24.symm) e27
                                                · exact absurd (h1.trans h23.symm) e4
                                                · exact absurd (h22.trans h23.symm) e57
                                              · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h16.trans h18.symm) e47
                                        · exact absurd (h6.trans h14.symm) e21
                                        · exact absurd (h7.trans h14.symm) e26
                                    · exact absurd (h1.trans h2.symm) e3
                                    · exact absurd (h2.trans h16.symm) e7
                                · exact absurd (h6.trans h28.symm) e23
                              · exact absurd (h12.trans h29.symm) e41
                              · exact absurd (h3.trans h12.symm) e9
                            · exact absurd (h28.trans h29.symm) e62
                        · exact absurd (h1.trans h26.symm) e5
                        · exact absurd (h8.trans h26.symm) e29
                      · skip
                        rcases fin3 (col 7) with h7 | h7 | h7
                        · skip
                          rcases fin3 (col 12) with h12 | h12 | h12
                          · exact absurd (h7.trans h12.symm) e24
                          · skip
                            rcases fin3 (col 13) with h13 | h13 | h13
                            · exact absurd (h7.trans h13.symm) e25
                            · skip
                              rcases fin3 (col 29) with h29 | h29 | h29
                              · exact absurd (h25.trans h29.symm) e59
                              · exact absurd (h12.trans h29.symm) e41
                              · skip
                                rcases fin3 (col 28) with h28 | h28 | h28
                                · skip
                                  rcases fin3 (col 6) with h6 | h6 | h6
                                  · exact absurd (h6.trans h28.symm) e23
                                  · exact absurd (h6.trans h12.symm) e20
                                  · skip
                                    rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact absurd (h7.trans h14.symm) e26
                                    · skip
                                      rcases fin3 (col 26) with h26 | h26 | h26
                                      · exact absurd (h26.trans h28.symm) e60
                                      · skip
                                        rcases fin3 (col 16) with h16 | h16 | h16
                                        · skip
                                          rcases fin3 (col 2) with h2 | h2 | h2
                                          · exact absurd (h2.trans h16.symm) e7
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · exact absurd (h16.trans h18.symm) e47
                                            · exact absurd (h14.trans h18.symm) e44
                                            · skip
                                              rcases fin3 (col 22) with h22 | h22 | h22
                                              · skip
                                                rcases fin3 (col 17) with h17 | h17 | h17
                                                · exact absurd (h17.trans h22.symm) e49
                                                · exact absurd (h14.trans h17.symm) e43
                                                · skip
                                                  rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact absurd (h22.trans h23.symm) e57
                                                  · skip
                                                    rcases fin3 (col 9) with h9 | h9 | h9
                                                    · exact absurd (h9.trans h30.symm) e33
                                                    · exact absurd (h9.trans h23.symm) e32
                                                    · skip
                                                      rcases fin3 (col 4) with h4 | h4 | h4
                                                      · skip
                                                        rcases fin3 (col 5) with h5 | h5 | h5
                                                        · exact absurd (h5.trans h22.symm) e18
                                                        · skip
                                                          rcases fin3 (col 24) with h24 | h24 | h24
                                                          · exact absurd (h4.trans h24.symm) e16
                                                          · exact absurd (h5.trans h24.symm) e19
                                                          · exact absurd (h17.trans h24.symm) e50
                                                        · exact absurd (h5.trans h9.symm) e17
                                                      · exact absurd (h4.trans h10.symm) e14
                                                      · exact absurd (h4.trans h9.symm) e13
                                                  · exact absurd (h1.trans h23.symm) e4
                                              · exact absurd (h2.trans h22.symm) e8
                                              · exact absurd (h18.trans h22.symm) e51
                                          · exact absurd (h1.trans h2.symm) e3
                                        · exact absurd (h16.trans h26.symm) e48
                                        · exact absurd (h6.trans h16.symm) e22
                                      · exact absurd (h8.trans h26.symm) e29
                                    · exact absurd (h6.trans h14.symm) e21
                                · exact absurd (h15.trans h28.symm) e46
                                · exact absurd (h28.trans h29.symm) e62
                            · exact absurd (h3.trans h13.symm) e10
                          · exact absurd (h3.trans h12.symm) e9
                        · skip
                          rcases fin3 (col 12) with h12 | h12 | h12
                          · skip
                            rcases fin3 (col 13) with h13 | h13 | h13
                            · skip
                              rcases fin3 (col 4) with h4 | h4 | h4
                              · exact absurd (h4.trans h13.symm) e15
                              · exact absurd (h4.trans h10.symm) e14
                              · skip
                                rcases fin3 (col 9) with h9 | h9 | h9
                                · exact absurd (h9.trans h30.symm) e33
                                · skip
                                  rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact absurd (h13.trans h20.symm) e42
                                  · exact absurd (h20.trans h27.symm) e55
                                  · skip
                                    rcases fin3 (col 23) with h23 | h23 | h23
                                    · skip
                                      rcases fin3 (col 24) with h24 | h24 | h24
                                      · skip
                                        rcases fin3 (col 5) with h5 | h5 | h5
                                        · exact absurd (h5.trans h24.symm) e19
                                        · exact absurd (h5.trans h9.symm) e17
                                        · skip
                                          rcases fin3 (col 22) with h22 | h22 | h22
                                          · exact absurd (h22.trans h23.symm) e57
                                          · skip
                                            rcases fin3 (col 2) with h2 | h2 | h2
                                            · skip
                                              rcases fin3 (col 17) with h17 | h17 | h17
                                              · exact absurd (h17.trans h24.symm) e50
                                              · exact absurd (h17.trans h22.symm) e49
                                              · skip
                                                rcases fin3 (col 14) with h14 | h14 | h14
                                                · skip
                                                  rcases fin3 (col 18) with h18 | h18 | h18
                                                  · exact absurd (h14.trans h18.symm) e44
                                                  · exact absurd (h18.trans h22.symm) e51
                                                  · skip
                                                    rcases fin3 (col 16) with h16 | h16 | h16
                                                    · exact absurd (h2.trans h16.symm) e7
                                                    · skip
                                                      rcases fin3 (col 6) with h6 | h6 | h6
                                                      · exact absurd (h6.trans h12.symm) e20
                                                      · exact absurd (h6.trans h16.symm) e22
                                                      · skip
                                                        rcases fin3 (col 26) with h26 | h26 | h26
                                                        · skip
                                                          rcases fin3 (col 28) with h28 | h28 | h28
                                                          · exact absurd (h26.trans h28.symm) e60
                                                          · exact absurd (h15.trans h28.symm) e46
                                                          · exact absurd (h6.trans h28.symm) e23
                                                        · exact absurd (h16.trans h26.symm) e48
                                                        · exact absurd (h8.trans h26.symm) e29
                                                    · exact absurd (h16.trans h18.symm) e47
                                                · exact absurd (h7.trans h14.symm) e26
                                                · exact absurd (h14.trans h17.symm) e43
                                            · exact absurd (h2.trans h22.symm) e8
                                            · exact absurd (h1.trans h2.symm) e3
                                          · exact absurd (h5.trans h22.symm) e18
                                      · exact absurd (h7.trans h24.symm) e27
                                      · exact absurd (h4.trans h24.symm) e16
                                    · exact absurd (h9.trans h23.symm) e32
                                    · exact absurd (h1.trans h23.symm) e4
                                · exact absurd (h4.trans h9.symm) e13
                            · exact absurd (h7.trans h13.symm) e25
                            · exact absurd (h3.trans h13.symm) e10
                          · exact absurd (h7.trans h12.symm) e24
                          · exact absurd (h3.trans h12.symm) e9
                        · skip
                          rcases fin3 (col 23) with h23 | h23 | h23
                          · skip
                            rcases fin3 (col 6) with h6 | h6 | h6
                            · skip
                              rcases fin3 (col 12) with h12 | h12 | h12
                              · exact absurd (h6.trans h12.symm) e20
                              · skip
                                rcases fin3 (col 14) with h14 | h14 | h14
                                · exact absurd (h6.trans h14.symm) e21
                                · skip
                                  rcases fin3 (col 28) with h28 | h28 | h28
                                  · exact absurd (h6.trans h28.symm) e23
                                  · exact absurd (h15.trans h28.symm) e46
                                  · skip
                                    rcases fin3 (col 29) with h29 | h29 | h29
                                    · exact absurd (h25.trans h29.symm) e59
                                    · exact absurd (h12.trans h29.symm) e41
                                    · exact absurd (h28.trans h29.symm) e62
                                · exact absurd (h7.trans h14.symm) e26
                              · exact absurd (h3.trans h12.symm) e9
                            · skip
                              rcases fin3 (col 12) with h12 | h12 | h12
                              · skip
                                rcases fin3 (col 14) with h14 | h14 | h14
                                · skip
                                  rcases fin3 (col 2) with h2 | h2 | h2
                                  · skip
                                    rcases fin3 (col 16) with h16 | h16 | h16
                                    · exact absurd (h2.trans h16.symm) e7
                                    · exact absurd (h6.trans h16.symm) e22
                                    · skip
                                      rcases fin3 (col 18) with h18 | h18 | h18
                                      · exact absurd (h14.trans h18.symm) e44
                                      · skip
                                        rcases fin3 (col 22) with h22 | h22 | h22
                                        · exact absurd (h2.trans h22.symm) e8
                                        · exact absurd (h18.trans h22.symm) e51
                                        · skip
                                          rcases fin3 (col 17) with h17 | h17 | h17
                                          · exact absurd (h14.trans h17.symm) e43
                                          · skip
                                            rcases fin3 (col 24) with h24 | h24 | h24
                                            · skip
                                              rcases fin3 (col 4) with h4 | h4 | h4
                                              · exact absurd (h4.trans h24.symm) e16
                                              · exact absurd (h4.trans h10.symm) e14
                                              · skip
                                                rcases fin3 (col 5) with h5 | h5 | h5
                                                · exact absurd (h5.trans h24.symm) e19
                                                · skip
                                                  rcases fin3 (col 9) with h9 | h9 | h9
                                                  · exact absurd (h9.trans h30.symm) e33
                                                  · exact absurd (h5.trans h9.symm) e17
                                                  · exact absurd (h4.trans h9.symm) e13
                                                · exact absurd (h5.trans h22.symm) e18
                                            · exact absurd (h17.trans h24.symm) e50
                                            · exact absurd (h7.trans h24.symm) e27
                                          · exact absurd (h17.trans h22.symm) e49
                                      · exact absurd (h16.trans h18.symm) e47
                                  · skip
                                    rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact absurd (h22.trans h23.symm) e57
                                    · exact absurd (h2.trans h22.symm) e8
                                    · skip
                                      rcases fin3 (col 17) with h17 | h17 | h17
                                      · exact absurd (h14.trans h17.symm) e43
                                      · skip
                                        rcases fin3 (col 18) with h18 | h18 | h18
                                        · exact absurd (h14.trans h18.symm) e44
                                        · skip
                                          rcases fin3 (col 24) with h24 | h24 | h24
                                          · skip
                                            rcases fin3 (col 4) with h4 | h4 | h4
                                            · exact absurd (h4.trans h24.symm) e16
                                            · exact absurd (h4.trans h10.symm) e14
                                            · skip
                                              rcases fin3 (col 5) with h5 | h5 | h5
                                              · exact absurd (h5.trans h24.symm) e19
                                              · skip
                                                rcases fin3 (col 9) with h9 | h9 | h9
                                                · exact absurd (h9.trans h30.symm) e33
                                                · exact absurd (h5.trans h9.symm) e17
                                                · exact absurd (h4.trans h9.symm) e13
                                              · exact absurd (h5.trans h22.symm) e18
                                          · exact absurd (h17.trans h24.symm) e50
                                          · exact absurd (h7.trans h24.symm) e27
                                        · exact absurd (h18.trans h22.symm) e51
                                      · exact absurd (h17.trans h22.symm) e49
                                  · exact absurd (h1.trans h2.symm) e3
                                · exact absurd (h6.trans h14.symm) e21
                                · exact absurd (h7.trans h14.symm) e26
                              · exact absurd (h6.trans h12.symm) e20
                              · exact absurd (h3.trans h12.symm) e9
                            · skip
                              rcases fin3 (col 28) with h28 | h28 | h28
                              · skip
                                rcases fin3 (col 26) with h26 | h26 | h26
                                · exact absurd (h26.trans h28.symm) e60
                                · skip
                                  rcases fin3 (col 16) with h16 | h16 | h16
                                  · skip
                                    rcases fin3 (col 2) with h2 | h2 | h2
                                    · exact absurd (h2.trans h16.symm) e7
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h22.trans h23.symm) e57
                                      · exact absurd (h2.trans h22.symm) e8
                                      · skip
                                        rcases fin3 (col 18) with h18 | h18 | h18
                                        · exact absurd (h16.trans h18.symm) e47
                                        · skip
                                          rcases fin3 (col 14) with h14 | h14 | h14
                                          · skip
                                            rcases fin3 (col 17) with h17 | h17 | h17
                                            · exact absurd (h14.trans h17.symm) e43
                                            · skip
                                              rcases fin3 (col 24) with h24 | h24 | h24
                                              · skip
                                                rcases fin3 (col 4) with h4 | h4 | h4
                                                · exact absurd (h4.trans h24.symm) e16
                                                · exact absurd (h4.trans h10.symm) e14
                                                · skip
                                                  rcases fin3 (col 5) with h5 | h5 | h5
                                                  · exact absurd (h5.trans h24.symm) e19
                                                  · skip
                                                    rcases fin3 (col 9) with h9 | h9 | h9
                                                    · exact absurd (h9.trans h30.symm) e33
                                                    · exact absurd (h5.trans h9.symm) e17
                                                    · exact absurd (h4.trans h9.symm) e13
                                                  · exact absurd (h5.trans h22.symm) e18
                                              · exact absurd (h17.trans h24.symm) e50
                                              · exact absurd (h7.trans h24.symm) e27
                                            · exact absurd (h17.trans h22.symm) e49
                                          · exact absurd (h14.trans h18.symm) e44
                                          · exact absurd (h6.trans h14.symm) e21
                                        · exact absurd (h18.trans h22.symm) e51
                                    · exact absurd (h1.trans h2.symm) e3
                                  · exact absurd (h16.trans h26.symm) e48
                                  · exact absurd (h6.trans h16.symm) e22
                                · exact absurd (h8.trans h26.symm) e29
                              · exact absurd (h15.trans h28.symm) e46
                              · exact absurd (h6.trans h28.symm) e23
                          · skip
                            rcases fin3 (col 9) with h9 | h9 | h9
                            · exact absurd (h9.trans h30.symm) e33
                            · exact absurd (h9.trans h23.symm) e32
                            · skip
                              rcases fin3 (col 4) with h4 | h4 | h4
                              · skip
                                rcases fin3 (col 13) with h13 | h13 | h13
                                · exact absurd (h4.trans h13.symm) e15
                                · skip
                                  rcases fin3 (col 24) with h24 | h24 | h24
                                  · exact absurd (h4.trans h24.symm) e16
                                  · skip
                                    rcases fin3 (col 5) with h5 | h5 | h5
                                    · skip
                                      rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact absurd (h5.trans h22.symm) e18
                                      · exact absurd (h22.trans h23.symm) e57
                                      · skip
                                        rcases fin3 (col 17) with h17 | h17 | h17
                                        · skip
                                          rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact absurd (h14.trans h17.symm) e43
                                          · skip
                                            rcases fin3 (col 18) with h18 | h18 | h18
                                            · skip
                                              rcases fin3 (col 6) with h6 | h6 | h6
                                              · skip
                                                rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact absurd (h6.trans h12.symm) e20
                                                · skip
                                                  rcases fin3 (col 28) with h28 | h28 | h28
                                                  · exact absurd (h6.trans h28.symm) e23
                                                  · exact absurd (h15.trans h28.symm) e46
                                                  · skip
                                                    rcases fin3 (col 29) with h29 | h29 | h29
                                                    · exact absurd (h25.trans h29.symm) e59
                                                    · exact absurd (h12.trans h29.symm) e41
                                                    · exact absurd (h28.trans h29.symm) e62
                                                · exact absurd (h3.trans h12.symm) e9
                                              · exact absurd (h6.trans h14.symm) e21
                                              · skip
                                                rcases fin3 (col 16) with h16 | h16 | h16
                                                · exact absurd (h16.trans h18.symm) e47
                                                · skip
                                                  rcases fin3 (col 2) with h2 | h2 | h2
                                                  · skip
                                                    rcases fin3 (col 26) with h26 | h26 | h26
                                                    · skip
                                                      rcases fin3 (col 28) with h28 | h28 | h28
                                                      · exact absurd (h26.trans h28.symm) e60
                                                      · exact absurd (h15.trans h28.symm) e46
                                                      · exact absurd (h6.trans h28.symm) e23
                                                    · exact absurd (h16.trans h26.symm) e48
                                                    · exact absurd (h8.trans h26.symm) e29
                                                  · exact absurd (h2.trans h16.symm) e7
                                                  · exact absurd (h1.trans h2.symm) e3
                                                · exact absurd (h6.trans h16.symm) e22
                                            · exact absurd (h14.trans h18.symm) e44
                                            · exact absurd (h18.trans h22.symm) e51
                                          · exact absurd (h7.trans h14.symm) e26
                                        · exact absurd (h17.trans h24.symm) e50
                                        · exact absurd (h17.trans h22.symm) e49
                                    · exact absurd (h5.trans h24.symm) e19
                                    · exact absurd (h5.trans h9.symm) e17
                                  · exact absurd (h7.trans h24.symm) e27
                                · exact absurd (h3.trans h13.symm) e10
                              · exact absurd (h4.trans h10.symm) e14
                              · exact absurd (h4.trans h9.symm) e13
                          · exact absurd (h1.trans h23.symm) e4
                  · exact absurd (h11.trans h21.symm) e39
                · exact absurd (h19.trans h27.symm) e52
                · exact absurd (h11.trans h19.symm) e38
            · exact absurd (h27.trans h31.symm) e61
            · exact absurd (h8.trans h31.symm) e31
          · exact absurd (h10.trans h30.symm) e35
          · exact absurd (h8.trans h30.symm) e30
      · exact absurd (h0.trans h10.symm) e0
    · exact absurd (h0.trans h15.symm) e1

end PEqualNP.Outside.L_lib_27384_aux

open PEqualNP.Outside.L_lib_27384_aux in
theorem PEqualNP.Outside.L_lib_27384 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 10), (0, 15), (0, 27), (1, 2), (1, 23), (1, 26), (1, 30), (2, 16), (2, 22), (3, 12), (3, 13), (3, 19), (3, 21), (4, 9), (4, 10), (4, 13), (4, 24), (5, 9), (5, 22), (5, 24), (6, 12), (6, 14), (6, 16), (6, 28), (7, 12), (7, 13), (7, 14), (7, 24), (8, 15), (8, 26), (8, 30), (8, 31), (9, 23), (9, 30), (10, 20), (10, 30), (10, 31), (11, 15), (11, 19), (11, 21), (11, 31), (12, 29), (13, 20), (14, 17), (14, 18), (15, 25), (15, 28), (16, 18), (16, 26), (17, 22), (17, 24), (18, 22), (19, 27), (19, 29), (20, 21), (20, 27), (21, 25), (22, 23), (25, 27), (25, 29), (26, 28), (27, 31), (28, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have hne : col 25 ≠ col 27 := h (25, 27) (by simp)
  refine key (fun n => if col n = col 25 then (0 : Fin 3) else if col n = col 27 then 1 else 2)
    (fun e he heq => h e he (relabel_inj _ _ _ _ hne heq)) (by simp) (by simp [Ne.symm hne])
