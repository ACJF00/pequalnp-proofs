import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27452_aux

def f (a b x : Fin 3) : Fin 3 := if x = a then 0 else if x = b then 1 else 2

theorem fprop : ∀ a b : Fin 3, a ≠ b → (∀ x y, f a b x = f a b y → x = y) ∧ f a b a = 0 ∧ f a b b = 1 := by
  unfold f; decide

set_option maxHeartbeats 0 in
theorem key (col : ℕ → Fin 3) (hcol : ∀ e ∈ [(0, 4), (0, 19), (0, 35), (0, 36), (1, 4), (1, 5), (1, 16), (1, 18), (1, 35), (2, 7), (2, 23), (2, 29), (2, 31), (3, 15), (3, 16), (3, 21), (4, 6), (4, 30), (5, 18), (6, 9), (6, 13), (6, 36), (7, 15), (7, 27), (7, 28), (8, 24), (8, 25), (8, 28), (8, 34), (9, 11), (9, 21), (9, 24), (10, 17), (10, 25), (10, 26), (10, 27), (10, 28), (10, 32), (11, 14), (11, 33), (11, 36), (12, 19), (12, 22), (12, 26), (12, 27), (13, 24), (13, 30), (13, 34), (14, 16), (14, 20), (15, 31), (15, 37), (16, 22), (16, 23), (16, 25), (16, 26), (16, 30), (16, 31), (16, 33), (16, 34), (17, 32), (19, 20), (19, 29), (20, 22), (20, 36), (21, 33), (21, 37), (23, 35), (24, 37), (27, 29), (28, 37), (29, 35)], col e.1 ≠ col e.2)
    (h16 : col 16 = 0) (h22 : col 22 = 1) : False := by
  have hfin : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have e0 : col 0 ≠ col 4 := hcol (0, 4) (by simp)
  have e1 : col 0 ≠ col 19 := hcol (0, 19) (by simp)
  have e2 : col 0 ≠ col 35 := hcol (0, 35) (by simp)
  have e3 : col 0 ≠ col 36 := hcol (0, 36) (by simp)
  have e4 : col 1 ≠ col 4 := hcol (1, 4) (by simp)
  have e6 : col 1 ≠ col 16 := hcol (1, 16) (by simp)
  have e8 : col 1 ≠ col 35 := hcol (1, 35) (by simp)
  have e9 : col 2 ≠ col 7 := hcol (2, 7) (by simp)
  have e10 : col 2 ≠ col 23 := hcol (2, 23) (by simp)
  have e11 : col 2 ≠ col 29 := hcol (2, 29) (by simp)
  have e12 : col 2 ≠ col 31 := hcol (2, 31) (by simp)
  have e13 : col 3 ≠ col 15 := hcol (3, 15) (by simp)
  have e14 : col 3 ≠ col 16 := hcol (3, 16) (by simp)
  have e15 : col 3 ≠ col 21 := hcol (3, 21) (by simp)
  have e16 : col 4 ≠ col 6 := hcol (4, 6) (by simp)
  have e17 : col 4 ≠ col 30 := hcol (4, 30) (by simp)
  have e19 : col 6 ≠ col 9 := hcol (6, 9) (by simp)
  have e20 : col 6 ≠ col 13 := hcol (6, 13) (by simp)
  have e21 : col 6 ≠ col 36 := hcol (6, 36) (by simp)
  have e22 : col 7 ≠ col 15 := hcol (7, 15) (by simp)
  have e23 : col 7 ≠ col 27 := hcol (7, 27) (by simp)
  have e24 : col 7 ≠ col 28 := hcol (7, 28) (by simp)
  have e25 : col 8 ≠ col 24 := hcol (8, 24) (by simp)
  have e26 : col 8 ≠ col 25 := hcol (8, 25) (by simp)
  have e27 : col 8 ≠ col 28 := hcol (8, 28) (by simp)
  have e28 : col 8 ≠ col 34 := hcol (8, 34) (by simp)
  have e29 : col 9 ≠ col 11 := hcol (9, 11) (by simp)
  have e30 : col 9 ≠ col 21 := hcol (9, 21) (by simp)
  have e31 : col 9 ≠ col 24 := hcol (9, 24) (by simp)
  have e33 : col 10 ≠ col 25 := hcol (10, 25) (by simp)
  have e34 : col 10 ≠ col 26 := hcol (10, 26) (by simp)
  have e35 : col 10 ≠ col 27 := hcol (10, 27) (by simp)
  have e36 : col 10 ≠ col 28 := hcol (10, 28) (by simp)
  have e38 : col 11 ≠ col 14 := hcol (11, 14) (by simp)
  have e39 : col 11 ≠ col 33 := hcol (11, 33) (by simp)
  have e40 : col 11 ≠ col 36 := hcol (11, 36) (by simp)
  have e41 : col 12 ≠ col 19 := hcol (12, 19) (by simp)
  have e42 : col 12 ≠ col 22 := hcol (12, 22) (by simp)
  have e43 : col 12 ≠ col 26 := hcol (12, 26) (by simp)
  have e44 : col 12 ≠ col 27 := hcol (12, 27) (by simp)
  have e45 : col 13 ≠ col 24 := hcol (13, 24) (by simp)
  have e46 : col 13 ≠ col 30 := hcol (13, 30) (by simp)
  have e47 : col 13 ≠ col 34 := hcol (13, 34) (by simp)
  have e48 : col 14 ≠ col 16 := hcol (14, 16) (by simp)
  have e49 : col 14 ≠ col 20 := hcol (14, 20) (by simp)
  have e50 : col 15 ≠ col 31 := hcol (15, 31) (by simp)
  have e51 : col 15 ≠ col 37 := hcol (15, 37) (by simp)
  have e52 : col 16 ≠ col 22 := hcol (16, 22) (by simp)
  have e53 : col 16 ≠ col 23 := hcol (16, 23) (by simp)
  have e54 : col 16 ≠ col 25 := hcol (16, 25) (by simp)
  have e55 : col 16 ≠ col 26 := hcol (16, 26) (by simp)
  have e56 : col 16 ≠ col 30 := hcol (16, 30) (by simp)
  have e57 : col 16 ≠ col 31 := hcol (16, 31) (by simp)
  have e58 : col 16 ≠ col 33 := hcol (16, 33) (by simp)
  have e59 : col 16 ≠ col 34 := hcol (16, 34) (by simp)
  have e61 : col 19 ≠ col 20 := hcol (19, 20) (by simp)
  have e62 : col 19 ≠ col 29 := hcol (19, 29) (by simp)
  have e63 : col 20 ≠ col 22 := hcol (20, 22) (by simp)
  have e64 : col 20 ≠ col 36 := hcol (20, 36) (by simp)
  have e65 : col 21 ≠ col 33 := hcol (21, 33) (by simp)
  have e66 : col 21 ≠ col 37 := hcol (21, 37) (by simp)
  have e67 : col 23 ≠ col 35 := hcol (23, 35) (by simp)
  have e68 : col 24 ≠ col 37 := hcol (24, 37) (by simp)
  have e69 : col 27 ≠ col 29 := hcol (27, 29) (by simp)
  have e70 : col 28 ≠ col 37 := hcol (28, 37) (by simp)
  have e71 : col 29 ≠ col 35 := hcol (29, 35) (by simp)
  rcases hfin (col 0) with h0 | h0 | h0
  · skip
    rcases hfin (col 2) with h2 | h2 | h2
    · skip
      rcases hfin (col 4) with h4 | h4 | h4
      · exact e0 (h0.trans h4.symm)
      · skip
        rcases hfin (col 1) with h1 | h1 | h1
        · exact e6 (h1.trans h16.symm)
        · exact e4 (h1.trans h4.symm)
        · skip
          rcases hfin (col 35) with h35 | h35 | h35
          · exact e2 (h0.trans h35.symm)
          · skip
            rcases hfin (col 29) with h29 | h29 | h29
            · exact e11 (h2.trans h29.symm)
            · exact e71 (h29.trans h35.symm)
            · skip
              rcases hfin (col 19) with h19 | h19 | h19
              · exact e1 (h0.trans h19.symm)
              · skip
                rcases hfin (col 23) with h23 | h23 | h23
                · exact e10 (h2.trans h23.symm)
                · exact e67 (h23.trans h35.symm)
                · skip
                  rcases hfin (col 30) with h30 | h30 | h30
                  · exact e56 (h16.trans h30.symm)
                  · exact e17 (h4.trans h30.symm)
                  · skip
                    rcases hfin (col 6) with h6 | h6 | h6
                    · skip
                      rcases hfin (col 13) with h13 | h13 | h13
                      · exact e20 (h6.trans h13.symm)
                      · skip
                        rcases hfin (col 34) with h34 | h34 | h34
                        · exact e59 (h16.trans h34.symm)
                        · exact e47 (h13.trans h34.symm)
                        · skip
                          rcases hfin (col 7) with h7 | h7 | h7
                          · exact e9 (h2.trans h7.symm)
                          · skip
                            rcases hfin (col 27) with h27 | h27 | h27
                            · skip
                              rcases hfin (col 12) with h12 | h12 | h12
                              · exact e44 (h12.trans h27.symm)
                              · exact e41 (h12.trans h19.symm)
                              · skip
                                rcases hfin (col 26) with h26 | h26 | h26
                                · exact e55 (h16.trans h26.symm)
                                · skip
                                  rcases hfin (col 10) with h10 | h10 | h10
                                  · exact e35 (h10.trans h27.symm)
                                  · exact e34 (h10.trans h26.symm)
                                  · skip
                                    rcases hfin (col 28) with h28 | h28 | h28
                                    · skip
                                      rcases hfin (col 8) with h8 | h8 | h8
                                      · exact e27 (h8.trans h28.symm)
                                      · skip
                                        rcases hfin (col 25) with h25 | h25 | h25
                                        · exact e54 (h16.trans h25.symm)
                                        · exact e26 (h8.trans h25.symm)
                                        · exact e33 (h10.trans h25.symm)
                                      · exact e28 (h8.trans h34.symm)
                                    · exact e24 (h7.trans h28.symm)
                                    · exact e36 (h10.trans h28.symm)
                                · exact e43 (h12.trans h26.symm)
                            · exact e23 (h7.trans h27.symm)
                            · exact e69 (h27.trans h29.symm)
                          · skip
                            rcases hfin (col 8) with h8 | h8 | h8
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e25 (h8.trans h24.symm)
                              · exact e45 (h13.trans h24.symm)
                              · skip
                                rcases hfin (col 9) with h9 | h9 | h9
                                · exact e19 (h6.trans h9.symm)
                                · skip
                                  rcases hfin (col 28) with h28 | h28 | h28
                                  · exact e27 (h8.trans h28.symm)
                                  · skip
                                    rcases hfin (col 37) with h37 | h37 | h37
                                    · skip
                                      rcases hfin (col 15) with h15 | h15 | h15
                                      · exact e51 (h15.trans h37.symm)
                                      · skip
                                        rcases hfin (col 21) with h21 | h21 | h21
                                        · exact e66 (h21.trans h37.symm)
                                        · exact e30 (h9.trans h21.symm)
                                        · skip
                                          rcases hfin (col 3) with h3 | h3 | h3
                                          · exact e14 (h3.trans h16.symm)
                                          · exact e13 (h3.trans h15.symm)
                                          · exact e15 (h3.trans h21.symm)
                                      · exact e22 (h7.trans h15.symm)
                                    · exact e70 (h28.trans h37.symm)
                                    · exact e68 (h24.trans h37.symm)
                                  · exact e24 (h7.trans h28.symm)
                                · exact e31 (h9.trans h24.symm)
                            · skip
                              rcases hfin (col 28) with h28 | h28 | h28
                              · skip
                                rcases hfin (col 25) with h25 | h25 | h25
                                · exact e54 (h16.trans h25.symm)
                                · exact e26 (h8.trans h25.symm)
                                · skip
                                  rcases hfin (col 10) with h10 | h10 | h10
                                  · exact e36 (h10.trans h28.symm)
                                  · skip
                                    rcases hfin (col 27) with h27 | h27 | h27
                                    · skip
                                      rcases hfin (col 12) with h12 | h12 | h12
                                      · exact e44 (h12.trans h27.symm)
                                      · exact e41 (h12.trans h19.symm)
                                      · skip
                                        rcases hfin (col 26) with h26 | h26 | h26
                                        · exact e55 (h16.trans h26.symm)
                                        · exact e34 (h10.trans h26.symm)
                                        · exact e43 (h12.trans h26.symm)
                                    · exact e35 (h10.trans h27.symm)
                                    · exact e23 (h7.trans h27.symm)
                                  · exact e33 (h10.trans h25.symm)
                              · exact e27 (h8.trans h28.symm)
                              · exact e24 (h7.trans h28.symm)
                            · exact e28 (h8.trans h34.symm)
                      · exact e46 (h13.trans h30.symm)
                    · exact e16 (h4.trans h6.symm)
                    · skip
                      rcases hfin (col 36) with h36 | h36 | h36
                      · exact e3 (h0.trans h36.symm)
                      · skip
                        rcases hfin (col 7) with h7 | h7 | h7
                        · exact e9 (h2.trans h7.symm)
                        · skip
                          rcases hfin (col 27) with h27 | h27 | h27
                          · skip
                            rcases hfin (col 12) with h12 | h12 | h12
                            · exact e44 (h12.trans h27.symm)
                            · exact e41 (h12.trans h19.symm)
                            · skip
                              rcases hfin (col 26) with h26 | h26 | h26
                              · exact e55 (h16.trans h26.symm)
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · exact e35 (h10.trans h27.symm)
                                · exact e34 (h10.trans h26.symm)
                                · skip
                                  rcases hfin (col 28) with h28 | h28 | h28
                                  · skip
                                    rcases hfin (col 25) with h25 | h25 | h25
                                    · exact e54 (h16.trans h25.symm)
                                    · skip
                                      rcases hfin (col 8) with h8 | h8 | h8
                                      · exact e27 (h8.trans h28.symm)
                                      · exact e26 (h8.trans h25.symm)
                                      · skip
                                        rcases hfin (col 34) with h34 | h34 | h34
                                        · exact e59 (h16.trans h34.symm)
                                        · skip
                                          rcases hfin (col 13) with h13 | h13 | h13
                                          · skip
                                            rcases hfin (col 24) with h24 | h24 | h24
                                            · exact e45 (h13.trans h24.symm)
                                            · skip
                                              rcases hfin (col 9) with h9 | h9 | h9
                                              · skip
                                                rcases hfin (col 11) with h11 | h11 | h11
                                                · exact e29 (h9.trans h11.symm)
                                                · exact e40 (h11.trans h36.symm)
                                                · skip
                                                  rcases hfin (col 37) with h37 | h37 | h37
                                                  · exact e70 (h28.trans h37.symm)
                                                  · exact e68 (h24.trans h37.symm)
                                                  · skip
                                                    rcases hfin (col 15) with h15 | h15 | h15
                                                    · skip
                                                      rcases hfin (col 21) with h21 | h21 | h21
                                                      · exact e30 (h9.trans h21.symm)
                                                      · skip
                                                        rcases hfin (col 33) with h33 | h33 | h33
                                                        · exact e58 (h16.trans h33.symm)
                                                        · exact e65 (h21.trans h33.symm)
                                                        · exact e39 (h11.trans h33.symm)
                                                      · exact e66 (h21.trans h37.symm)
                                                    · exact e22 (h7.trans h15.symm)
                                                    · exact e51 (h15.trans h37.symm)
                                              · exact e31 (h9.trans h24.symm)
                                              · exact e19 (h6.trans h9.symm)
                                            · exact e25 (h8.trans h24.symm)
                                          · exact e47 (h13.trans h34.symm)
                                          · exact e20 (h6.trans h13.symm)
                                        · exact e28 (h8.trans h34.symm)
                                    · exact e33 (h10.trans h25.symm)
                                  · exact e24 (h7.trans h28.symm)
                                  · exact e36 (h10.trans h28.symm)
                              · exact e43 (h12.trans h26.symm)
                          · exact e23 (h7.trans h27.symm)
                          · exact e69 (h27.trans h29.symm)
                        · skip
                          rcases hfin (col 8) with h8 | h8 | h8
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · exact e27 (h8.trans h28.symm)
                            · skip
                              rcases hfin (col 9) with h9 | h9 | h9
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e29 (h9.trans h11.symm)
                                · exact e40 (h11.trans h36.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · exact e65 (h21.trans h33.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · exact e51 (h15.trans h37.symm)
                                          · skip
                                            rcases hfin (col 3) with h3 | h3 | h3
                                            · exact e14 (h3.trans h16.symm)
                                            · exact e13 (h3.trans h15.symm)
                                            · exact e15 (h3.trans h21.symm)
                                          · exact e22 (h7.trans h15.symm)
                                        · exact e70 (h28.trans h37.symm)
                                        · exact e66 (h21.trans h37.symm)
                                    · exact e39 (h11.trans h33.symm)
                                  · exact e38 (h11.trans h14.symm)
                              · skip
                                rcases hfin (col 24) with h24 | h24 | h24
                                · exact e25 (h8.trans h24.symm)
                                · exact e31 (h9.trans h24.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · skip
                                    rcases hfin (col 15) with h15 | h15 | h15
                                    · exact e51 (h15.trans h37.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e66 (h21.trans h37.symm)
                                      · exact e30 (h9.trans h21.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e13 (h3.trans h15.symm)
                                        · exact e15 (h3.trans h21.symm)
                                    · exact e22 (h7.trans h15.symm)
                                  · exact e70 (h28.trans h37.symm)
                                  · exact e68 (h24.trans h37.symm)
                              · exact e19 (h6.trans h9.symm)
                            · exact e24 (h7.trans h28.symm)
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · skip
                              rcases hfin (col 25) with h25 | h25 | h25
                              · exact e54 (h16.trans h25.symm)
                              · exact e26 (h8.trans h25.symm)
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · exact e36 (h10.trans h28.symm)
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · exact e44 (h12.trans h27.symm)
                                    · exact e41 (h12.trans h19.symm)
                                    · skip
                                      rcases hfin (col 26) with h26 | h26 | h26
                                      · exact e55 (h16.trans h26.symm)
                                      · exact e34 (h10.trans h26.symm)
                                      · exact e43 (h12.trans h26.symm)
                                  · exact e35 (h10.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                · exact e33 (h10.trans h25.symm)
                            · exact e27 (h8.trans h28.symm)
                            · exact e24 (h7.trans h28.symm)
                          · skip
                            rcases hfin (col 25) with h25 | h25 | h25
                            · exact e54 (h16.trans h25.symm)
                            · skip
                              rcases hfin (col 34) with h34 | h34 | h34
                              · exact e59 (h16.trans h34.symm)
                              · skip
                                rcases hfin (col 13) with h13 | h13 | h13
                                · skip
                                  rcases hfin (col 24) with h24 | h24 | h24
                                  · exact e45 (h13.trans h24.symm)
                                  · skip
                                    rcases hfin (col 9) with h9 | h9 | h9
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e29 (h9.trans h11.symm)
                                      · exact e40 (h11.trans h36.symm)
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · skip
                                          rcases hfin (col 33) with h33 | h33 | h33
                                          · exact e58 (h16.trans h33.symm)
                                          · skip
                                            rcases hfin (col 21) with h21 | h21 | h21
                                            · exact e30 (h9.trans h21.symm)
                                            · exact e65 (h21.trans h33.symm)
                                            · skip
                                              rcases hfin (col 37) with h37 | h37 | h37
                                              · skip
                                                rcases hfin (col 15) with h15 | h15 | h15
                                                · exact e51 (h15.trans h37.symm)
                                                · skip
                                                  rcases hfin (col 3) with h3 | h3 | h3
                                                  · exact e14 (h3.trans h16.symm)
                                                  · exact e13 (h3.trans h15.symm)
                                                  · exact e15 (h3.trans h21.symm)
                                                · exact e22 (h7.trans h15.symm)
                                              · exact e68 (h24.trans h37.symm)
                                              · exact e66 (h21.trans h37.symm)
                                          · exact e39 (h11.trans h33.symm)
                                        · exact e38 (h11.trans h14.symm)
                                    · exact e31 (h9.trans h24.symm)
                                    · exact e19 (h6.trans h9.symm)
                                  · exact e25 (h8.trans h24.symm)
                                · exact e47 (h13.trans h34.symm)
                                · exact e20 (h6.trans h13.symm)
                              · exact e28 (h8.trans h34.symm)
                            · exact e26 (h8.trans h25.symm)
                      · exact e21 (h6.trans h36.symm)
              · exact e62 (h19.trans h29.symm)
          · exact e8 (h1.trans h35.symm)
      · skip
        rcases hfin (col 1) with h1 | h1 | h1
        · exact e6 (h1.trans h16.symm)
        · skip
          rcases hfin (col 35) with h35 | h35 | h35
          · exact e2 (h0.trans h35.symm)
          · exact e8 (h1.trans h35.symm)
          · skip
            rcases hfin (col 29) with h29 | h29 | h29
            · exact e11 (h2.trans h29.symm)
            · skip
              rcases hfin (col 19) with h19 | h19 | h19
              · exact e1 (h0.trans h19.symm)
              · exact e62 (h19.trans h29.symm)
              · skip
                rcases hfin (col 12) with h12 | h12 | h12
                · skip
                  rcases hfin (col 20) with h20 | h20 | h20
                  · skip
                    rcases hfin (col 27) with h27 | h27 | h27
                    · exact e44 (h12.trans h27.symm)
                    · exact e69 (h27.trans h29.symm)
                    · skip
                      rcases hfin (col 7) with h7 | h7 | h7
                      · exact e9 (h2.trans h7.symm)
                      · skip
                        rcases hfin (col 23) with h23 | h23 | h23
                        · exact e10 (h2.trans h23.symm)
                        · skip
                          rcases hfin (col 30) with h30 | h30 | h30
                          · exact e56 (h16.trans h30.symm)
                          · skip
                            rcases hfin (col 6) with h6 | h6 | h6
                            · skip
                              rcases hfin (col 13) with h13 | h13 | h13
                              · exact e20 (h6.trans h13.symm)
                              · exact e46 (h13.trans h30.symm)
                              · skip
                                rcases hfin (col 34) with h34 | h34 | h34
                                · exact e59 (h16.trans h34.symm)
                                · skip
                                  rcases hfin (col 8) with h8 | h8 | h8
                                  · skip
                                    rcases hfin (col 24) with h24 | h24 | h24
                                    · exact e25 (h8.trans h24.symm)
                                    · skip
                                      rcases hfin (col 9) with h9 | h9 | h9
                                      · exact e19 (h6.trans h9.symm)
                                      · exact e31 (h9.trans h24.symm)
                                      · skip
                                        rcases hfin (col 28) with h28 | h28 | h28
                                        · exact e27 (h8.trans h28.symm)
                                        · exact e24 (h7.trans h28.symm)
                                        · skip
                                          rcases hfin (col 37) with h37 | h37 | h37
                                          · skip
                                            rcases hfin (col 15) with h15 | h15 | h15
                                            · exact e51 (h15.trans h37.symm)
                                            · exact e22 (h7.trans h15.symm)
                                            · skip
                                              rcases hfin (col 21) with h21 | h21 | h21
                                              · exact e66 (h21.trans h37.symm)
                                              · skip
                                                rcases hfin (col 3) with h3 | h3 | h3
                                                · exact e14 (h3.trans h16.symm)
                                                · exact e15 (h3.trans h21.symm)
                                                · exact e13 (h3.trans h15.symm)
                                              · exact e30 (h9.trans h21.symm)
                                          · exact e68 (h24.trans h37.symm)
                                          · exact e70 (h28.trans h37.symm)
                                    · exact e45 (h13.trans h24.symm)
                                  · exact e28 (h8.trans h34.symm)
                                  · skip
                                    rcases hfin (col 28) with h28 | h28 | h28
                                    · skip
                                      rcases hfin (col 10) with h10 | h10 | h10
                                      · exact e36 (h10.trans h28.symm)
                                      · skip
                                        rcases hfin (col 25) with h25 | h25 | h25
                                        · exact e54 (h16.trans h25.symm)
                                        · exact e33 (h10.trans h25.symm)
                                        · exact e26 (h8.trans h25.symm)
                                      · exact e35 (h10.trans h27.symm)
                                    · exact e24 (h7.trans h28.symm)
                                    · exact e27 (h8.trans h28.symm)
                                · exact e47 (h13.trans h34.symm)
                            · skip
                              rcases hfin (col 36) with h36 | h36 | h36
                              · exact e3 (h0.trans h36.symm)
                              · exact e21 (h6.trans h36.symm)
                              · skip
                                rcases hfin (col 8) with h8 | h8 | h8
                                · skip
                                  rcases hfin (col 28) with h28 | h28 | h28
                                  · exact e27 (h8.trans h28.symm)
                                  · exact e24 (h7.trans h28.symm)
                                  · skip
                                    rcases hfin (col 9) with h9 | h9 | h9
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e29 (h9.trans h11.symm)
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · exact e38 (h11.trans h14.symm)
                                        · skip
                                          rcases hfin (col 33) with h33 | h33 | h33
                                          · exact e58 (h16.trans h33.symm)
                                          · exact e39 (h11.trans h33.symm)
                                          · skip
                                            rcases hfin (col 21) with h21 | h21 | h21
                                            · exact e30 (h9.trans h21.symm)
                                            · skip
                                              rcases hfin (col 37) with h37 | h37 | h37
                                              · skip
                                                rcases hfin (col 15) with h15 | h15 | h15
                                                · exact e51 (h15.trans h37.symm)
                                                · exact e22 (h7.trans h15.symm)
                                                · skip
                                                  rcases hfin (col 3) with h3 | h3 | h3
                                                  · exact e14 (h3.trans h16.symm)
                                                  · exact e15 (h3.trans h21.symm)
                                                  · exact e13 (h3.trans h15.symm)
                                              · exact e66 (h21.trans h37.symm)
                                              · exact e70 (h28.trans h37.symm)
                                            · exact e65 (h21.trans h33.symm)
                                      · exact e40 (h11.trans h36.symm)
                                    · exact e19 (h6.trans h9.symm)
                                    · skip
                                      rcases hfin (col 24) with h24 | h24 | h24
                                      · exact e25 (h8.trans h24.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · exact e51 (h15.trans h37.symm)
                                          · exact e22 (h7.trans h15.symm)
                                          · skip
                                            rcases hfin (col 21) with h21 | h21 | h21
                                            · exact e66 (h21.trans h37.symm)
                                            · skip
                                              rcases hfin (col 3) with h3 | h3 | h3
                                              · exact e14 (h3.trans h16.symm)
                                              · exact e15 (h3.trans h21.symm)
                                              · exact e13 (h3.trans h15.symm)
                                            · exact e30 (h9.trans h21.symm)
                                        · exact e68 (h24.trans h37.symm)
                                        · exact e70 (h28.trans h37.symm)
                                      · exact e31 (h9.trans h24.symm)
                                · skip
                                  rcases hfin (col 25) with h25 | h25 | h25
                                  · exact e54 (h16.trans h25.symm)
                                  · exact e26 (h8.trans h25.symm)
                                  · skip
                                    rcases hfin (col 34) with h34 | h34 | h34
                                    · exact e59 (h16.trans h34.symm)
                                    · exact e28 (h8.trans h34.symm)
                                    · skip
                                      rcases hfin (col 13) with h13 | h13 | h13
                                      · skip
                                        rcases hfin (col 24) with h24 | h24 | h24
                                        · exact e45 (h13.trans h24.symm)
                                        · exact e25 (h8.trans h24.symm)
                                        · skip
                                          rcases hfin (col 9) with h9 | h9 | h9
                                          · skip
                                            rcases hfin (col 11) with h11 | h11 | h11
                                            · exact e29 (h9.trans h11.symm)
                                            · skip
                                              rcases hfin (col 14) with h14 | h14 | h14
                                              · exact e48 (h14.trans h16.symm)
                                              · exact e38 (h11.trans h14.symm)
                                              · skip
                                                rcases hfin (col 33) with h33 | h33 | h33
                                                · exact e58 (h16.trans h33.symm)
                                                · exact e39 (h11.trans h33.symm)
                                                · skip
                                                  rcases hfin (col 21) with h21 | h21 | h21
                                                  · exact e30 (h9.trans h21.symm)
                                                  · skip
                                                    rcases hfin (col 37) with h37 | h37 | h37
                                                    · skip
                                                      rcases hfin (col 15) with h15 | h15 | h15
                                                      · exact e51 (h15.trans h37.symm)
                                                      · exact e22 (h7.trans h15.symm)
                                                      · skip
                                                        rcases hfin (col 3) with h3 | h3 | h3
                                                        · exact e14 (h3.trans h16.symm)
                                                        · exact e15 (h3.trans h21.symm)
                                                        · exact e13 (h3.trans h15.symm)
                                                    · exact e66 (h21.trans h37.symm)
                                                    · exact e68 (h24.trans h37.symm)
                                                  · exact e65 (h21.trans h33.symm)
                                            · exact e40 (h11.trans h36.symm)
                                          · exact e19 (h6.trans h9.symm)
                                          · exact e31 (h9.trans h24.symm)
                                      · exact e20 (h6.trans h13.symm)
                                      · exact e47 (h13.trans h34.symm)
                                · skip
                                  rcases hfin (col 28) with h28 | h28 | h28
                                  · skip
                                    rcases hfin (col 10) with h10 | h10 | h10
                                    · exact e36 (h10.trans h28.symm)
                                    · skip
                                      rcases hfin (col 25) with h25 | h25 | h25
                                      · exact e54 (h16.trans h25.symm)
                                      · exact e33 (h10.trans h25.symm)
                                      · exact e26 (h8.trans h25.symm)
                                    · exact e35 (h10.trans h27.symm)
                                  · exact e24 (h7.trans h28.symm)
                                  · exact e27 (h8.trans h28.symm)
                            · exact e16 (h4.trans h6.symm)
                          · exact e17 (h4.trans h30.symm)
                        · exact e67 (h23.trans h35.symm)
                      · exact e23 (h7.trans h27.symm)
                  · exact e63 (h20.trans h22.symm)
                  · exact e61 (h19.trans h20.symm)
                · exact e42 (h12.trans h22.symm)
                · exact e41 (h12.trans h19.symm)
            · exact e71 (h29.trans h35.symm)
        · exact e4 (h1.trans h4.symm)
    · skip
      rcases hfin (col 23) with h23 | h23 | h23
      · exact e53 (h16.trans h23.symm)
      · exact e10 (h2.trans h23.symm)
      · skip
        rcases hfin (col 35) with h35 | h35 | h35
        · exact e2 (h0.trans h35.symm)
        · skip
          rcases hfin (col 1) with h1 | h1 | h1
          · exact e6 (h1.trans h16.symm)
          · exact e8 (h1.trans h35.symm)
          · skip
            rcases hfin (col 4) with h4 | h4 | h4
            · exact e0 (h0.trans h4.symm)
            · skip
              rcases hfin (col 30) with h30 | h30 | h30
              · exact e56 (h16.trans h30.symm)
              · exact e17 (h4.trans h30.symm)
              · skip
                rcases hfin (col 31) with h31 | h31 | h31
                · exact e57 (h16.trans h31.symm)
                · exact e12 (h2.trans h31.symm)
                · skip
                  rcases hfin (col 6) with h6 | h6 | h6
                  · skip
                    rcases hfin (col 13) with h13 | h13 | h13
                    · exact e20 (h6.trans h13.symm)
                    · skip
                      rcases hfin (col 34) with h34 | h34 | h34
                      · exact e59 (h16.trans h34.symm)
                      · exact e47 (h13.trans h34.symm)
                      · skip
                        rcases hfin (col 7) with h7 | h7 | h7
                        · skip
                          rcases hfin (col 15) with h15 | h15 | h15
                          · exact e22 (h7.trans h15.symm)
                          · skip
                            rcases hfin (col 3) with h3 | h3 | h3
                            · exact e14 (h3.trans h16.symm)
                            · exact e13 (h3.trans h15.symm)
                            · skip
                              rcases hfin (col 8) with h8 | h8 | h8
                              · skip
                                rcases hfin (col 24) with h24 | h24 | h24
                                · exact e25 (h8.trans h24.symm)
                                · exact e45 (h13.trans h24.symm)
                                · skip
                                  rcases hfin (col 9) with h9 | h9 | h9
                                  · exact e19 (h6.trans h9.symm)
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · skip
                                      rcases hfin (col 37) with h37 | h37 | h37
                                      · exact e66 (h21.trans h37.symm)
                                      · exact e51 (h15.trans h37.symm)
                                      · exact e68 (h24.trans h37.symm)
                                    · exact e30 (h9.trans h21.symm)
                                    · exact e15 (h3.trans h21.symm)
                                  · exact e31 (h9.trans h24.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · exact e24 (h7.trans h28.symm)
                                · exact e27 (h8.trans h28.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · exact e66 (h21.trans h37.symm)
                                    · skip
                                      rcases hfin (col 9) with h9 | h9 | h9
                                      · exact e19 (h6.trans h9.symm)
                                      · exact e30 (h9.trans h21.symm)
                                      · skip
                                        rcases hfin (col 24) with h24 | h24 | h24
                                        · exact e68 (h24.trans h37.symm)
                                        · exact e25 (h8.trans h24.symm)
                                        · exact e31 (h9.trans h24.symm)
                                    · exact e15 (h3.trans h21.symm)
                                  · exact e51 (h15.trans h37.symm)
                                  · exact e70 (h28.trans h37.symm)
                              · exact e28 (h8.trans h34.symm)
                          · exact e50 (h15.trans h31.symm)
                        · exact e9 (h2.trans h7.symm)
                        · skip
                          rcases hfin (col 8) with h8 | h8 | h8
                          · skip
                            rcases hfin (col 24) with h24 | h24 | h24
                            · exact e25 (h8.trans h24.symm)
                            · exact e45 (h13.trans h24.symm)
                            · skip
                              rcases hfin (col 9) with h9 | h9 | h9
                              · exact e19 (h6.trans h9.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · exact e27 (h8.trans h28.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · skip
                                    rcases hfin (col 15) with h15 | h15 | h15
                                    · exact e51 (h15.trans h37.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e66 (h21.trans h37.symm)
                                      · exact e30 (h9.trans h21.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e13 (h3.trans h15.symm)
                                        · exact e15 (h3.trans h21.symm)
                                    · exact e22 (h7.trans h15.symm)
                                  · exact e70 (h28.trans h37.symm)
                                  · exact e68 (h24.trans h37.symm)
                                · exact e24 (h7.trans h28.symm)
                              · exact e31 (h9.trans h24.symm)
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · skip
                              rcases hfin (col 25) with h25 | h25 | h25
                              · exact e54 (h16.trans h25.symm)
                              · exact e26 (h8.trans h25.symm)
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · exact e36 (h10.trans h28.symm)
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · exact e44 (h12.trans h27.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · skip
                                      rcases hfin (col 26) with h26 | h26 | h26
                                      · exact e55 (h16.trans h26.symm)
                                      · exact e34 (h10.trans h26.symm)
                                      · exact e43 (h12.trans h26.symm)
                                  · exact e35 (h10.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                · exact e33 (h10.trans h25.symm)
                            · exact e27 (h8.trans h28.symm)
                            · exact e24 (h7.trans h28.symm)
                          · exact e28 (h8.trans h34.symm)
                    · exact e46 (h13.trans h30.symm)
                  · exact e16 (h4.trans h6.symm)
                  · skip
                    rcases hfin (col 36) with h36 | h36 | h36
                    · exact e3 (h0.trans h36.symm)
                    · skip
                      rcases hfin (col 7) with h7 | h7 | h7
                      · skip
                        rcases hfin (col 15) with h15 | h15 | h15
                        · exact e22 (h7.trans h15.symm)
                        · skip
                          rcases hfin (col 3) with h3 | h3 | h3
                          · exact e14 (h3.trans h16.symm)
                          · exact e13 (h3.trans h15.symm)
                          · skip
                            rcases hfin (col 8) with h8 | h8 | h8
                            · skip
                              rcases hfin (col 9) with h9 | h9 | h9
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e29 (h9.trans h11.symm)
                                · exact e40 (h11.trans h36.symm)
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · exact e30 (h9.trans h21.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · exact e65 (h21.trans h33.symm)
                                    · exact e39 (h11.trans h33.symm)
                                  · exact e15 (h3.trans h21.symm)
                              · skip
                                rcases hfin (col 21) with h21 | h21 | h21
                                · skip
                                  rcases hfin (col 24) with h24 | h24 | h24
                                  · exact e25 (h8.trans h24.symm)
                                  · exact e31 (h9.trans h24.symm)
                                  · skip
                                    rcases hfin (col 37) with h37 | h37 | h37
                                    · exact e66 (h21.trans h37.symm)
                                    · exact e51 (h15.trans h37.symm)
                                    · exact e68 (h24.trans h37.symm)
                                · exact e30 (h9.trans h21.symm)
                                · exact e15 (h3.trans h21.symm)
                              · exact e19 (h6.trans h9.symm)
                            · skip
                              rcases hfin (col 28) with h28 | h28 | h28
                              · exact e24 (h7.trans h28.symm)
                              · exact e27 (h8.trans h28.symm)
                              · skip
                                rcases hfin (col 37) with h37 | h37 | h37
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · exact e66 (h21.trans h37.symm)
                                  · skip
                                    rcases hfin (col 9) with h9 | h9 | h9
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e29 (h9.trans h11.symm)
                                      · exact e40 (h11.trans h36.symm)
                                      · skip
                                        rcases hfin (col 33) with h33 | h33 | h33
                                        · exact e58 (h16.trans h33.symm)
                                        · exact e65 (h21.trans h33.symm)
                                        · exact e39 (h11.trans h33.symm)
                                    · exact e30 (h9.trans h21.symm)
                                    · exact e19 (h6.trans h9.symm)
                                  · exact e15 (h3.trans h21.symm)
                                · exact e51 (h15.trans h37.symm)
                                · exact e70 (h28.trans h37.symm)
                            · skip
                              rcases hfin (col 28) with h28 | h28 | h28
                              · exact e24 (h7.trans h28.symm)
                              · skip
                                rcases hfin (col 25) with h25 | h25 | h25
                                · exact e54 (h16.trans h25.symm)
                                · skip
                                  rcases hfin (col 34) with h34 | h34 | h34
                                  · exact e59 (h16.trans h34.symm)
                                  · skip
                                    rcases hfin (col 13) with h13 | h13 | h13
                                    · skip
                                      rcases hfin (col 24) with h24 | h24 | h24
                                      · exact e45 (h13.trans h24.symm)
                                      · skip
                                        rcases hfin (col 9) with h9 | h9 | h9
                                        · skip
                                          rcases hfin (col 11) with h11 | h11 | h11
                                          · exact e29 (h9.trans h11.symm)
                                          · exact e40 (h11.trans h36.symm)
                                          · skip
                                            rcases hfin (col 21) with h21 | h21 | h21
                                            · exact e30 (h9.trans h21.symm)
                                            · skip
                                              rcases hfin (col 33) with h33 | h33 | h33
                                              · exact e58 (h16.trans h33.symm)
                                              · exact e65 (h21.trans h33.symm)
                                              · exact e39 (h11.trans h33.symm)
                                            · exact e15 (h3.trans h21.symm)
                                        · exact e31 (h9.trans h24.symm)
                                        · exact e19 (h6.trans h9.symm)
                                      · exact e25 (h8.trans h24.symm)
                                    · exact e47 (h13.trans h34.symm)
                                    · exact e20 (h6.trans h13.symm)
                                  · exact e28 (h8.trans h34.symm)
                                · exact e26 (h8.trans h25.symm)
                              · exact e27 (h8.trans h28.symm)
                        · exact e50 (h15.trans h31.symm)
                      · exact e9 (h2.trans h7.symm)
                      · skip
                        rcases hfin (col 8) with h8 | h8 | h8
                        · skip
                          rcases hfin (col 28) with h28 | h28 | h28
                          · exact e27 (h8.trans h28.symm)
                          · skip
                            rcases hfin (col 9) with h9 | h9 | h9
                            · skip
                              rcases hfin (col 11) with h11 | h11 | h11
                              · exact e29 (h9.trans h11.symm)
                              · exact e40 (h11.trans h36.symm)
                              · skip
                                rcases hfin (col 14) with h14 | h14 | h14
                                · exact e48 (h14.trans h16.symm)
                                · skip
                                  rcases hfin (col 33) with h33 | h33 | h33
                                  · exact e58 (h16.trans h33.symm)
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · exact e30 (h9.trans h21.symm)
                                    · exact e65 (h21.trans h33.symm)
                                    · skip
                                      rcases hfin (col 37) with h37 | h37 | h37
                                      · skip
                                        rcases hfin (col 15) with h15 | h15 | h15
                                        · exact e51 (h15.trans h37.symm)
                                        · skip
                                          rcases hfin (col 3) with h3 | h3 | h3
                                          · exact e14 (h3.trans h16.symm)
                                          · exact e13 (h3.trans h15.symm)
                                          · exact e15 (h3.trans h21.symm)
                                        · exact e22 (h7.trans h15.symm)
                                      · exact e70 (h28.trans h37.symm)
                                      · exact e66 (h21.trans h37.symm)
                                  · exact e39 (h11.trans h33.symm)
                                · exact e38 (h11.trans h14.symm)
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e25 (h8.trans h24.symm)
                              · exact e31 (h9.trans h24.symm)
                              · skip
                                rcases hfin (col 37) with h37 | h37 | h37
                                · skip
                                  rcases hfin (col 15) with h15 | h15 | h15
                                  · exact e51 (h15.trans h37.symm)
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · exact e66 (h21.trans h37.symm)
                                    · exact e30 (h9.trans h21.symm)
                                    · skip
                                      rcases hfin (col 3) with h3 | h3 | h3
                                      · exact e14 (h3.trans h16.symm)
                                      · exact e13 (h3.trans h15.symm)
                                      · exact e15 (h3.trans h21.symm)
                                  · exact e22 (h7.trans h15.symm)
                                · exact e70 (h28.trans h37.symm)
                                · exact e68 (h24.trans h37.symm)
                            · exact e19 (h6.trans h9.symm)
                          · exact e24 (h7.trans h28.symm)
                        · skip
                          rcases hfin (col 28) with h28 | h28 | h28
                          · skip
                            rcases hfin (col 25) with h25 | h25 | h25
                            · exact e54 (h16.trans h25.symm)
                            · exact e26 (h8.trans h25.symm)
                            · skip
                              rcases hfin (col 10) with h10 | h10 | h10
                              · exact e36 (h10.trans h28.symm)
                              · skip
                                rcases hfin (col 27) with h27 | h27 | h27
                                · skip
                                  rcases hfin (col 12) with h12 | h12 | h12
                                  · exact e44 (h12.trans h27.symm)
                                  · exact e42 (h12.trans h22.symm)
                                  · skip
                                    rcases hfin (col 26) with h26 | h26 | h26
                                    · exact e55 (h16.trans h26.symm)
                                    · exact e34 (h10.trans h26.symm)
                                    · exact e43 (h12.trans h26.symm)
                                · exact e35 (h10.trans h27.symm)
                                · exact e23 (h7.trans h27.symm)
                              · exact e33 (h10.trans h25.symm)
                          · exact e27 (h8.trans h28.symm)
                          · exact e24 (h7.trans h28.symm)
                        · skip
                          rcases hfin (col 25) with h25 | h25 | h25
                          · exact e54 (h16.trans h25.symm)
                          · skip
                            rcases hfin (col 34) with h34 | h34 | h34
                            · exact e59 (h16.trans h34.symm)
                            · skip
                              rcases hfin (col 13) with h13 | h13 | h13
                              · skip
                                rcases hfin (col 24) with h24 | h24 | h24
                                · exact e45 (h13.trans h24.symm)
                                · skip
                                  rcases hfin (col 9) with h9 | h9 | h9
                                  · skip
                                    rcases hfin (col 11) with h11 | h11 | h11
                                    · exact e29 (h9.trans h11.symm)
                                    · exact e40 (h11.trans h36.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · skip
                                        rcases hfin (col 33) with h33 | h33 | h33
                                        · exact e58 (h16.trans h33.symm)
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e30 (h9.trans h21.symm)
                                          · exact e65 (h21.trans h33.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · skip
                                              rcases hfin (col 15) with h15 | h15 | h15
                                              · exact e51 (h15.trans h37.symm)
                                              · skip
                                                rcases hfin (col 3) with h3 | h3 | h3
                                                · exact e14 (h3.trans h16.symm)
                                                · exact e13 (h3.trans h15.symm)
                                                · exact e15 (h3.trans h21.symm)
                                              · exact e22 (h7.trans h15.symm)
                                            · exact e68 (h24.trans h37.symm)
                                            · exact e66 (h21.trans h37.symm)
                                        · exact e39 (h11.trans h33.symm)
                                      · exact e38 (h11.trans h14.symm)
                                  · exact e31 (h9.trans h24.symm)
                                  · exact e19 (h6.trans h9.symm)
                                · exact e25 (h8.trans h24.symm)
                              · exact e47 (h13.trans h34.symm)
                              · exact e20 (h6.trans h13.symm)
                            · exact e28 (h8.trans h34.symm)
                          · exact e26 (h8.trans h25.symm)
                    · exact e21 (h6.trans h36.symm)
            · exact e4 (h1.trans h4.symm)
        · exact e67 (h23.trans h35.symm)
    · skip
      rcases hfin (col 23) with h23 | h23 | h23
      · exact e53 (h16.trans h23.symm)
      · skip
        rcases hfin (col 35) with h35 | h35 | h35
        · exact e2 (h0.trans h35.symm)
        · exact e67 (h23.trans h35.symm)
        · skip
          rcases hfin (col 1) with h1 | h1 | h1
          · exact e6 (h1.trans h16.symm)
          · skip
            rcases hfin (col 4) with h4 | h4 | h4
            · exact e0 (h0.trans h4.symm)
            · exact e4 (h1.trans h4.symm)
            · skip
              rcases hfin (col 30) with h30 | h30 | h30
              · exact e56 (h16.trans h30.symm)
              · skip
                rcases hfin (col 31) with h31 | h31 | h31
                · exact e57 (h16.trans h31.symm)
                · skip
                  rcases hfin (col 6) with h6 | h6 | h6
                  · skip
                    rcases hfin (col 13) with h13 | h13 | h13
                    · exact e20 (h6.trans h13.symm)
                    · exact e46 (h13.trans h30.symm)
                    · skip
                      rcases hfin (col 34) with h34 | h34 | h34
                      · exact e59 (h16.trans h34.symm)
                      · skip
                        rcases hfin (col 7) with h7 | h7 | h7
                        · skip
                          rcases hfin (col 15) with h15 | h15 | h15
                          · exact e22 (h7.trans h15.symm)
                          · exact e50 (h15.trans h31.symm)
                          · skip
                            rcases hfin (col 3) with h3 | h3 | h3
                            · exact e14 (h3.trans h16.symm)
                            · skip
                              rcases hfin (col 8) with h8 | h8 | h8
                              · skip
                                rcases hfin (col 24) with h24 | h24 | h24
                                · exact e25 (h8.trans h24.symm)
                                · skip
                                  rcases hfin (col 9) with h9 | h9 | h9
                                  · exact e19 (h6.trans h9.symm)
                                  · exact e31 (h9.trans h24.symm)
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · skip
                                      rcases hfin (col 37) with h37 | h37 | h37
                                      · exact e66 (h21.trans h37.symm)
                                      · exact e68 (h24.trans h37.symm)
                                      · exact e51 (h15.trans h37.symm)
                                    · exact e15 (h3.trans h21.symm)
                                    · exact e30 (h9.trans h21.symm)
                                · exact e45 (h13.trans h24.symm)
                              · exact e28 (h8.trans h34.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · exact e24 (h7.trans h28.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · exact e66 (h21.trans h37.symm)
                                    · exact e15 (h3.trans h21.symm)
                                    · skip
                                      rcases hfin (col 9) with h9 | h9 | h9
                                      · exact e19 (h6.trans h9.symm)
                                      · skip
                                        rcases hfin (col 24) with h24 | h24 | h24
                                        · exact e68 (h24.trans h37.symm)
                                        · exact e31 (h9.trans h24.symm)
                                        · exact e25 (h8.trans h24.symm)
                                      · exact e30 (h9.trans h21.symm)
                                  · exact e70 (h28.trans h37.symm)
                                  · exact e51 (h15.trans h37.symm)
                                · exact e27 (h8.trans h28.symm)
                            · exact e13 (h3.trans h15.symm)
                        · skip
                          rcases hfin (col 8) with h8 | h8 | h8
                          · skip
                            rcases hfin (col 24) with h24 | h24 | h24
                            · exact e25 (h8.trans h24.symm)
                            · skip
                              rcases hfin (col 9) with h9 | h9 | h9
                              · exact e19 (h6.trans h9.symm)
                              · exact e31 (h9.trans h24.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · exact e27 (h8.trans h28.symm)
                                · exact e24 (h7.trans h28.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · skip
                                    rcases hfin (col 15) with h15 | h15 | h15
                                    · exact e51 (h15.trans h37.symm)
                                    · exact e22 (h7.trans h15.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e66 (h21.trans h37.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e15 (h3.trans h21.symm)
                                        · exact e13 (h3.trans h15.symm)
                                      · exact e30 (h9.trans h21.symm)
                                  · exact e68 (h24.trans h37.symm)
                                  · exact e70 (h28.trans h37.symm)
                            · exact e45 (h13.trans h24.symm)
                          · exact e28 (h8.trans h34.symm)
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · skip
                              rcases hfin (col 25) with h25 | h25 | h25
                              · exact e54 (h16.trans h25.symm)
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · exact e36 (h10.trans h28.symm)
                                · exact e33 (h10.trans h25.symm)
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · exact e44 (h12.trans h27.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · skip
                                      rcases hfin (col 19) with h19 | h19 | h19
                                      · exact e1 (h0.trans h19.symm)
                                      · skip
                                        rcases hfin (col 29) with h29 | h29 | h29
                                        · exact e69 (h27.trans h29.symm)
                                        · exact e62 (h19.trans h29.symm)
                                        · exact e11 (h2.trans h29.symm)
                                      · exact e41 (h12.trans h19.symm)
                                  · exact e23 (h7.trans h27.symm)
                                  · exact e35 (h10.trans h27.symm)
                              · exact e26 (h8.trans h25.symm)
                            · exact e24 (h7.trans h28.symm)
                            · exact e27 (h8.trans h28.symm)
                        · exact e9 (h2.trans h7.symm)
                      · exact e47 (h13.trans h34.symm)
                  · skip
                    rcases hfin (col 36) with h36 | h36 | h36
                    · exact e3 (h0.trans h36.symm)
                    · exact e21 (h6.trans h36.symm)
                    · skip
                      rcases hfin (col 20) with h20 | h20 | h20
                      · skip
                        rcases hfin (col 7) with h7 | h7 | h7
                        · skip
                          rcases hfin (col 15) with h15 | h15 | h15
                          · exact e22 (h7.trans h15.symm)
                          · exact e50 (h15.trans h31.symm)
                          · skip
                            rcases hfin (col 3) with h3 | h3 | h3
                            · exact e14 (h3.trans h16.symm)
                            · skip
                              rcases hfin (col 8) with h8 | h8 | h8
                              · skip
                                rcases hfin (col 9) with h9 | h9 | h9
                                · skip
                                  rcases hfin (col 11) with h11 | h11 | h11
                                  · exact e29 (h9.trans h11.symm)
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · exact e30 (h9.trans h21.symm)
                                    · exact e15 (h3.trans h21.symm)
                                    · skip
                                      rcases hfin (col 33) with h33 | h33 | h33
                                      · exact e58 (h16.trans h33.symm)
                                      · exact e39 (h11.trans h33.symm)
                                      · exact e65 (h21.trans h33.symm)
                                  · exact e40 (h11.trans h36.symm)
                                · exact e19 (h6.trans h9.symm)
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · skip
                                    rcases hfin (col 24) with h24 | h24 | h24
                                    · exact e25 (h8.trans h24.symm)
                                    · skip
                                      rcases hfin (col 37) with h37 | h37 | h37
                                      · exact e66 (h21.trans h37.symm)
                                      · exact e68 (h24.trans h37.symm)
                                      · exact e51 (h15.trans h37.symm)
                                    · exact e31 (h9.trans h24.symm)
                                  · exact e15 (h3.trans h21.symm)
                                  · exact e30 (h9.trans h21.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · exact e24 (h7.trans h28.symm)
                                · exact e27 (h8.trans h28.symm)
                                · skip
                                  rcases hfin (col 25) with h25 | h25 | h25
                                  · exact e54 (h16.trans h25.symm)
                                  · exact e26 (h8.trans h25.symm)
                                  · skip
                                    rcases hfin (col 34) with h34 | h34 | h34
                                    · exact e59 (h16.trans h34.symm)
                                    · exact e28 (h8.trans h34.symm)
                                    · skip
                                      rcases hfin (col 13) with h13 | h13 | h13
                                      · skip
                                        rcases hfin (col 24) with h24 | h24 | h24
                                        · exact e45 (h13.trans h24.symm)
                                        · exact e25 (h8.trans h24.symm)
                                        · skip
                                          rcases hfin (col 9) with h9 | h9 | h9
                                          · skip
                                            rcases hfin (col 11) with h11 | h11 | h11
                                            · exact e29 (h9.trans h11.symm)
                                            · skip
                                              rcases hfin (col 21) with h21 | h21 | h21
                                              · exact e30 (h9.trans h21.symm)
                                              · exact e15 (h3.trans h21.symm)
                                              · skip
                                                rcases hfin (col 33) with h33 | h33 | h33
                                                · exact e58 (h16.trans h33.symm)
                                                · exact e39 (h11.trans h33.symm)
                                                · exact e65 (h21.trans h33.symm)
                                            · exact e40 (h11.trans h36.symm)
                                          · exact e19 (h6.trans h9.symm)
                                          · exact e31 (h9.trans h24.symm)
                                      · exact e20 (h6.trans h13.symm)
                                      · exact e47 (h13.trans h34.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · exact e24 (h7.trans h28.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · exact e66 (h21.trans h37.symm)
                                    · exact e15 (h3.trans h21.symm)
                                    · skip
                                      rcases hfin (col 9) with h9 | h9 | h9
                                      · skip
                                        rcases hfin (col 11) with h11 | h11 | h11
                                        · exact e29 (h9.trans h11.symm)
                                        · skip
                                          rcases hfin (col 33) with h33 | h33 | h33
                                          · exact e58 (h16.trans h33.symm)
                                          · exact e39 (h11.trans h33.symm)
                                          · exact e65 (h21.trans h33.symm)
                                        · exact e40 (h11.trans h36.symm)
                                      · exact e19 (h6.trans h9.symm)
                                      · exact e30 (h9.trans h21.symm)
                                  · exact e70 (h28.trans h37.symm)
                                  · exact e51 (h15.trans h37.symm)
                                · exact e27 (h8.trans h28.symm)
                            · exact e13 (h3.trans h15.symm)
                        · skip
                          rcases hfin (col 8) with h8 | h8 | h8
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · exact e27 (h8.trans h28.symm)
                            · exact e24 (h7.trans h28.symm)
                            · skip
                              rcases hfin (col 9) with h9 | h9 | h9
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e29 (h9.trans h11.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · exact e38 (h11.trans h14.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · exact e39 (h11.trans h33.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · exact e51 (h15.trans h37.symm)
                                          · exact e22 (h7.trans h15.symm)
                                          · skip
                                            rcases hfin (col 3) with h3 | h3 | h3
                                            · exact e14 (h3.trans h16.symm)
                                            · exact e15 (h3.trans h21.symm)
                                            · exact e13 (h3.trans h15.symm)
                                        · exact e66 (h21.trans h37.symm)
                                        · exact e70 (h28.trans h37.symm)
                                      · exact e65 (h21.trans h33.symm)
                                · exact e40 (h11.trans h36.symm)
                              · exact e19 (h6.trans h9.symm)
                              · skip
                                rcases hfin (col 24) with h24 | h24 | h24
                                · exact e25 (h8.trans h24.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · skip
                                    rcases hfin (col 15) with h15 | h15 | h15
                                    · exact e51 (h15.trans h37.symm)
                                    · exact e22 (h7.trans h15.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e66 (h21.trans h37.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e15 (h3.trans h21.symm)
                                        · exact e13 (h3.trans h15.symm)
                                      · exact e30 (h9.trans h21.symm)
                                  · exact e68 (h24.trans h37.symm)
                                  · exact e70 (h28.trans h37.symm)
                                · exact e31 (h9.trans h24.symm)
                          · skip
                            rcases hfin (col 25) with h25 | h25 | h25
                            · exact e54 (h16.trans h25.symm)
                            · exact e26 (h8.trans h25.symm)
                            · skip
                              rcases hfin (col 34) with h34 | h34 | h34
                              · exact e59 (h16.trans h34.symm)
                              · exact e28 (h8.trans h34.symm)
                              · skip
                                rcases hfin (col 13) with h13 | h13 | h13
                                · skip
                                  rcases hfin (col 24) with h24 | h24 | h24
                                  · exact e45 (h13.trans h24.symm)
                                  · exact e25 (h8.trans h24.symm)
                                  · skip
                                    rcases hfin (col 9) with h9 | h9 | h9
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e29 (h9.trans h11.symm)
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · exact e38 (h11.trans h14.symm)
                                        · skip
                                          rcases hfin (col 33) with h33 | h33 | h33
                                          · exact e58 (h16.trans h33.symm)
                                          · exact e39 (h11.trans h33.symm)
                                          · skip
                                            rcases hfin (col 21) with h21 | h21 | h21
                                            · exact e30 (h9.trans h21.symm)
                                            · skip
                                              rcases hfin (col 37) with h37 | h37 | h37
                                              · skip
                                                rcases hfin (col 15) with h15 | h15 | h15
                                                · exact e51 (h15.trans h37.symm)
                                                · exact e22 (h7.trans h15.symm)
                                                · skip
                                                  rcases hfin (col 3) with h3 | h3 | h3
                                                  · exact e14 (h3.trans h16.symm)
                                                  · exact e15 (h3.trans h21.symm)
                                                  · exact e13 (h3.trans h15.symm)
                                              · exact e66 (h21.trans h37.symm)
                                              · exact e68 (h24.trans h37.symm)
                                            · exact e65 (h21.trans h33.symm)
                                      · exact e40 (h11.trans h36.symm)
                                    · exact e19 (h6.trans h9.symm)
                                    · exact e31 (h9.trans h24.symm)
                                · exact e20 (h6.trans h13.symm)
                                · exact e47 (h13.trans h34.symm)
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · skip
                              rcases hfin (col 25) with h25 | h25 | h25
                              · exact e54 (h16.trans h25.symm)
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · exact e36 (h10.trans h28.symm)
                                · exact e33 (h10.trans h25.symm)
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · exact e44 (h12.trans h27.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · skip
                                      rcases hfin (col 19) with h19 | h19 | h19
                                      · exact e1 (h0.trans h19.symm)
                                      · skip
                                        rcases hfin (col 29) with h29 | h29 | h29
                                        · exact e69 (h27.trans h29.symm)
                                        · exact e62 (h19.trans h29.symm)
                                        · exact e11 (h2.trans h29.symm)
                                      · exact e41 (h12.trans h19.symm)
                                  · exact e23 (h7.trans h27.symm)
                                  · exact e35 (h10.trans h27.symm)
                              · exact e26 (h8.trans h25.symm)
                            · exact e24 (h7.trans h28.symm)
                            · exact e27 (h8.trans h28.symm)
                        · exact e9 (h2.trans h7.symm)
                      · exact e63 (h20.trans h22.symm)
                      · exact e64 (h20.trans h36.symm)
                  · exact e16 (h4.trans h6.symm)
                · exact e12 (h2.trans h31.symm)
              · exact e17 (h4.trans h30.symm)
          · exact e8 (h1.trans h35.symm)
      · exact e10 (h2.trans h23.symm)
  · skip
    rcases hfin (col 2) with h2 | h2 | h2
    · skip
      rcases hfin (col 4) with h4 | h4 | h4
      · skip
        rcases hfin (col 6) with h6 | h6 | h6
        · exact e16 (h4.trans h6.symm)
        · skip
          rcases hfin (col 7) with h7 | h7 | h7
          · exact e9 (h2.trans h7.symm)
          · skip
            rcases hfin (col 8) with h8 | h8 | h8
            · skip
              rcases hfin (col 28) with h28 | h28 | h28
              · exact e27 (h8.trans h28.symm)
              · exact e24 (h7.trans h28.symm)
              · skip
                rcases hfin (col 9) with h9 | h9 | h9
                · skip
                  rcases hfin (col 10) with h10 | h10 | h10
                  · skip
                    rcases hfin (col 27) with h27 | h27 | h27
                    · exact e35 (h10.trans h27.symm)
                    · exact e23 (h7.trans h27.symm)
                    · skip
                      rcases hfin (col 12) with h12 | h12 | h12
                      · skip
                        rcases hfin (col 19) with h19 | h19 | h19
                        · exact e41 (h12.trans h19.symm)
                        · exact e1 (h0.trans h19.symm)
                        · skip
                          rcases hfin (col 20) with h20 | h20 | h20
                          · skip
                            rcases hfin (col 29) with h29 | h29 | h29
                            · exact e11 (h2.trans h29.symm)
                            · skip
                              rcases hfin (col 36) with h36 | h36 | h36
                              · exact e64 (h20.trans h36.symm)
                              · exact e3 (h0.trans h36.symm)
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e29 (h9.trans h11.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · exact e38 (h11.trans h14.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · exact e39 (h11.trans h33.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · exact e51 (h15.trans h37.symm)
                                          · exact e22 (h7.trans h15.symm)
                                          · skip
                                            rcases hfin (col 3) with h3 | h3 | h3
                                            · exact e14 (h3.trans h16.symm)
                                            · exact e15 (h3.trans h21.symm)
                                            · exact e13 (h3.trans h15.symm)
                                        · exact e66 (h21.trans h37.symm)
                                        · exact e70 (h28.trans h37.symm)
                                      · exact e65 (h21.trans h33.symm)
                                · exact e40 (h11.trans h36.symm)
                            · exact e62 (h19.trans h29.symm)
                          · exact e63 (h20.trans h22.symm)
                          · exact e61 (h19.trans h20.symm)
                      · exact e42 (h12.trans h22.symm)
                      · exact e44 (h12.trans h27.symm)
                  · skip
                    rcases hfin (col 25) with h25 | h25 | h25
                    · exact e26 (h8.trans h25.symm)
                    · exact e33 (h10.trans h25.symm)
                    · skip
                      rcases hfin (col 26) with h26 | h26 | h26
                      · exact e55 (h16.trans h26.symm)
                      · exact e34 (h10.trans h26.symm)
                      · skip
                        rcases hfin (col 12) with h12 | h12 | h12
                        · skip
                          rcases hfin (col 19) with h19 | h19 | h19
                          · exact e41 (h12.trans h19.symm)
                          · exact e1 (h0.trans h19.symm)
                          · skip
                            rcases hfin (col 20) with h20 | h20 | h20
                            · skip
                              rcases hfin (col 27) with h27 | h27 | h27
                              · exact e44 (h12.trans h27.symm)
                              · exact e23 (h7.trans h27.symm)
                              · skip
                                rcases hfin (col 29) with h29 | h29 | h29
                                · exact e11 (h2.trans h29.symm)
                                · skip
                                  rcases hfin (col 36) with h36 | h36 | h36
                                  · exact e64 (h20.trans h36.symm)
                                  · exact e3 (h0.trans h36.symm)
                                  · skip
                                    rcases hfin (col 11) with h11 | h11 | h11
                                    · exact e29 (h9.trans h11.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · exact e38 (h11.trans h14.symm)
                                      · skip
                                        rcases hfin (col 33) with h33 | h33 | h33
                                        · exact e58 (h16.trans h33.symm)
                                        · exact e39 (h11.trans h33.symm)
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e30 (h9.trans h21.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · skip
                                              rcases hfin (col 15) with h15 | h15 | h15
                                              · exact e51 (h15.trans h37.symm)
                                              · exact e22 (h7.trans h15.symm)
                                              · skip
                                                rcases hfin (col 3) with h3 | h3 | h3
                                                · exact e14 (h3.trans h16.symm)
                                                · exact e15 (h3.trans h21.symm)
                                                · exact e13 (h3.trans h15.symm)
                                            · exact e66 (h21.trans h37.symm)
                                            · exact e70 (h28.trans h37.symm)
                                          · exact e65 (h21.trans h33.symm)
                                    · exact e40 (h11.trans h36.symm)
                                · exact e62 (h19.trans h29.symm)
                            · exact e63 (h20.trans h22.symm)
                            · exact e61 (h19.trans h20.symm)
                        · exact e42 (h12.trans h22.symm)
                        · exact e43 (h12.trans h26.symm)
                  · exact e36 (h10.trans h28.symm)
                · exact e19 (h6.trans h9.symm)
                · skip
                  rcases hfin (col 24) with h24 | h24 | h24
                  · exact e25 (h8.trans h24.symm)
                  · skip
                    rcases hfin (col 37) with h37 | h37 | h37
                    · skip
                      rcases hfin (col 15) with h15 | h15 | h15
                      · exact e51 (h15.trans h37.symm)
                      · exact e22 (h7.trans h15.symm)
                      · skip
                        rcases hfin (col 21) with h21 | h21 | h21
                        · exact e66 (h21.trans h37.symm)
                        · skip
                          rcases hfin (col 3) with h3 | h3 | h3
                          · exact e14 (h3.trans h16.symm)
                          · exact e15 (h3.trans h21.symm)
                          · exact e13 (h3.trans h15.symm)
                        · exact e30 (h9.trans h21.symm)
                    · exact e68 (h24.trans h37.symm)
                    · exact e70 (h28.trans h37.symm)
                  · exact e31 (h9.trans h24.symm)
            · skip
              rcases hfin (col 25) with h25 | h25 | h25
              · exact e54 (h16.trans h25.symm)
              · exact e26 (h8.trans h25.symm)
              · skip
                rcases hfin (col 34) with h34 | h34 | h34
                · exact e59 (h16.trans h34.symm)
                · exact e28 (h8.trans h34.symm)
                · skip
                  rcases hfin (col 13) with h13 | h13 | h13
                  · skip
                    rcases hfin (col 24) with h24 | h24 | h24
                    · exact e45 (h13.trans h24.symm)
                    · exact e25 (h8.trans h24.symm)
                    · skip
                      rcases hfin (col 9) with h9 | h9 | h9
                      · skip
                        rcases hfin (col 10) with h10 | h10 | h10
                        · skip
                          rcases hfin (col 27) with h27 | h27 | h27
                          · exact e35 (h10.trans h27.symm)
                          · exact e23 (h7.trans h27.symm)
                          · skip
                            rcases hfin (col 12) with h12 | h12 | h12
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e41 (h12.trans h19.symm)
                              · exact e1 (h0.trans h19.symm)
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · skip
                                  rcases hfin (col 28) with h28 | h28 | h28
                                  · exact e36 (h10.trans h28.symm)
                                  · exact e24 (h7.trans h28.symm)
                                  · skip
                                    rcases hfin (col 29) with h29 | h29 | h29
                                    · exact e11 (h2.trans h29.symm)
                                    · skip
                                      rcases hfin (col 36) with h36 | h36 | h36
                                      · exact e64 (h20.trans h36.symm)
                                      · exact e3 (h0.trans h36.symm)
                                      · skip
                                        rcases hfin (col 11) with h11 | h11 | h11
                                        · exact e29 (h9.trans h11.symm)
                                        · skip
                                          rcases hfin (col 14) with h14 | h14 | h14
                                          · exact e48 (h14.trans h16.symm)
                                          · exact e38 (h11.trans h14.symm)
                                          · skip
                                            rcases hfin (col 33) with h33 | h33 | h33
                                            · exact e58 (h16.trans h33.symm)
                                            · exact e39 (h11.trans h33.symm)
                                            · skip
                                              rcases hfin (col 21) with h21 | h21 | h21
                                              · exact e30 (h9.trans h21.symm)
                                              · skip
                                                rcases hfin (col 37) with h37 | h37 | h37
                                                · skip
                                                  rcases hfin (col 15) with h15 | h15 | h15
                                                  · exact e51 (h15.trans h37.symm)
                                                  · exact e22 (h7.trans h15.symm)
                                                  · skip
                                                    rcases hfin (col 3) with h3 | h3 | h3
                                                    · exact e14 (h3.trans h16.symm)
                                                    · exact e15 (h3.trans h21.symm)
                                                    · exact e13 (h3.trans h15.symm)
                                                · exact e66 (h21.trans h37.symm)
                                                · exact e68 (h24.trans h37.symm)
                                              · exact e65 (h21.trans h33.symm)
                                        · exact e40 (h11.trans h36.symm)
                                    · exact e62 (h19.trans h29.symm)
                                · exact e63 (h20.trans h22.symm)
                                · exact e61 (h19.trans h20.symm)
                            · exact e42 (h12.trans h22.symm)
                            · exact e44 (h12.trans h27.symm)
                        · skip
                          rcases hfin (col 26) with h26 | h26 | h26
                          · exact e55 (h16.trans h26.symm)
                          · exact e34 (h10.trans h26.symm)
                          · skip
                            rcases hfin (col 12) with h12 | h12 | h12
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e41 (h12.trans h19.symm)
                              · exact e1 (h0.trans h19.symm)
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e44 (h12.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                  · skip
                                    rcases hfin (col 29) with h29 | h29 | h29
                                    · exact e11 (h2.trans h29.symm)
                                    · skip
                                      rcases hfin (col 36) with h36 | h36 | h36
                                      · exact e64 (h20.trans h36.symm)
                                      · exact e3 (h0.trans h36.symm)
                                      · skip
                                        rcases hfin (col 11) with h11 | h11 | h11
                                        · exact e29 (h9.trans h11.symm)
                                        · skip
                                          rcases hfin (col 14) with h14 | h14 | h14
                                          · exact e48 (h14.trans h16.symm)
                                          · exact e38 (h11.trans h14.symm)
                                          · skip
                                            rcases hfin (col 33) with h33 | h33 | h33
                                            · exact e58 (h16.trans h33.symm)
                                            · exact e39 (h11.trans h33.symm)
                                            · skip
                                              rcases hfin (col 21) with h21 | h21 | h21
                                              · exact e30 (h9.trans h21.symm)
                                              · skip
                                                rcases hfin (col 37) with h37 | h37 | h37
                                                · skip
                                                  rcases hfin (col 15) with h15 | h15 | h15
                                                  · exact e51 (h15.trans h37.symm)
                                                  · exact e22 (h7.trans h15.symm)
                                                  · skip
                                                    rcases hfin (col 3) with h3 | h3 | h3
                                                    · exact e14 (h3.trans h16.symm)
                                                    · exact e15 (h3.trans h21.symm)
                                                    · exact e13 (h3.trans h15.symm)
                                                · exact e66 (h21.trans h37.symm)
                                                · exact e68 (h24.trans h37.symm)
                                              · exact e65 (h21.trans h33.symm)
                                        · exact e40 (h11.trans h36.symm)
                                    · exact e62 (h19.trans h29.symm)
                                · exact e63 (h20.trans h22.symm)
                                · exact e61 (h19.trans h20.symm)
                            · exact e42 (h12.trans h22.symm)
                            · exact e43 (h12.trans h26.symm)
                        · exact e33 (h10.trans h25.symm)
                      · exact e19 (h6.trans h9.symm)
                      · exact e31 (h9.trans h24.symm)
                  · exact e20 (h6.trans h13.symm)
                  · exact e47 (h13.trans h34.symm)
            · skip
              rcases hfin (col 28) with h28 | h28 | h28
              · skip
                rcases hfin (col 25) with h25 | h25 | h25
                · exact e54 (h16.trans h25.symm)
                · skip
                  rcases hfin (col 10) with h10 | h10 | h10
                  · exact e36 (h10.trans h28.symm)
                  · exact e33 (h10.trans h25.symm)
                  · skip
                    rcases hfin (col 27) with h27 | h27 | h27
                    · skip
                      rcases hfin (col 12) with h12 | h12 | h12
                      · exact e44 (h12.trans h27.symm)
                      · exact e42 (h12.trans h22.symm)
                      · skip
                        rcases hfin (col 19) with h19 | h19 | h19
                        · skip
                          rcases hfin (col 20) with h20 | h20 | h20
                          · exact e61 (h19.trans h20.symm)
                          · exact e63 (h20.trans h22.symm)
                          · skip
                            rcases hfin (col 36) with h36 | h36 | h36
                            · skip
                              rcases hfin (col 14) with h14 | h14 | h14
                              · exact e48 (h14.trans h16.symm)
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e40 (h11.trans h36.symm)
                                · exact e38 (h11.trans h14.symm)
                                · skip
                                  rcases hfin (col 9) with h9 | h9 | h9
                                  · skip
                                    rcases hfin (col 24) with h24 | h24 | h24
                                    · exact e31 (h9.trans h24.symm)
                                    · skip
                                      rcases hfin (col 37) with h37 | h37 | h37
                                      · exact e70 (h28.trans h37.symm)
                                      · exact e68 (h24.trans h37.symm)
                                      · skip
                                        rcases hfin (col 15) with h15 | h15 | h15
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e30 (h9.trans h21.symm)
                                          · skip
                                            rcases hfin (col 33) with h33 | h33 | h33
                                            · exact e58 (h16.trans h33.symm)
                                            · exact e65 (h21.trans h33.symm)
                                            · exact e39 (h11.trans h33.symm)
                                          · exact e66 (h21.trans h37.symm)
                                        · exact e22 (h7.trans h15.symm)
                                        · exact e51 (h15.trans h37.symm)
                                    · exact e25 (h8.trans h24.symm)
                                  · exact e19 (h6.trans h9.symm)
                                  · exact e29 (h9.trans h11.symm)
                              · exact e49 (h14.trans h20.symm)
                            · exact e3 (h0.trans h36.symm)
                            · exact e64 (h20.trans h36.symm)
                        · exact e1 (h0.trans h19.symm)
                        · exact e41 (h12.trans h19.symm)
                    · exact e23 (h7.trans h27.symm)
                    · exact e35 (h10.trans h27.symm)
                · exact e26 (h8.trans h25.symm)
              · exact e24 (h7.trans h28.symm)
              · exact e27 (h8.trans h28.symm)
          · skip
            rcases hfin (col 8) with h8 | h8 | h8
            · skip
              rcases hfin (col 28) with h28 | h28 | h28
              · exact e27 (h8.trans h28.symm)
              · skip
                rcases hfin (col 9) with h9 | h9 | h9
                · skip
                  rcases hfin (col 10) with h10 | h10 | h10
                  · skip
                    rcases hfin (col 27) with h27 | h27 | h27
                    · exact e35 (h10.trans h27.symm)
                    · skip
                      rcases hfin (col 29) with h29 | h29 | h29
                      · exact e11 (h2.trans h29.symm)
                      · exact e69 (h27.trans h29.symm)
                      · skip
                        rcases hfin (col 19) with h19 | h19 | h19
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · exact e41 (h12.trans h19.symm)
                          · exact e42 (h12.trans h22.symm)
                          · skip
                            rcases hfin (col 20) with h20 | h20 | h20
                            · exact e61 (h19.trans h20.symm)
                            · exact e63 (h20.trans h22.symm)
                            · skip
                              rcases hfin (col 35) with h35 | h35 | h35
                              · skip
                                rcases hfin (col 36) with h36 | h36 | h36
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · skip
                                    rcases hfin (col 11) with h11 | h11 | h11
                                    · exact e29 (h9.trans h11.symm)
                                    · exact e38 (h11.trans h14.symm)
                                    · skip
                                      rcases hfin (col 26) with h26 | h26 | h26
                                      · exact e34 (h10.trans h26.symm)
                                      · skip
                                        rcases hfin (col 33) with h33 | h33 | h33
                                        · exact e58 (h16.trans h33.symm)
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e30 (h9.trans h21.symm)
                                          · exact e65 (h21.trans h33.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · skip
                                              rcases hfin (col 15) with h15 | h15 | h15
                                              · exact e51 (h15.trans h37.symm)
                                              · skip
                                                rcases hfin (col 3) with h3 | h3 | h3
                                                · exact e14 (h3.trans h16.symm)
                                                · exact e13 (h3.trans h15.symm)
                                                · exact e15 (h3.trans h21.symm)
                                              · exact e22 (h7.trans h15.symm)
                                            · exact e70 (h28.trans h37.symm)
                                            · exact e66 (h21.trans h37.symm)
                                        · exact e39 (h11.trans h33.symm)
                                      · exact e43 (h12.trans h26.symm)
                                  · exact e49 (h14.trans h20.symm)
                                · exact e3 (h0.trans h36.symm)
                                · exact e64 (h20.trans h36.symm)
                              · exact e2 (h0.trans h35.symm)
                              · exact e71 (h29.trans h35.symm)
                        · exact e1 (h0.trans h19.symm)
                        · exact e62 (h19.trans h29.symm)
                    · exact e23 (h7.trans h27.symm)
                  · exact e36 (h10.trans h28.symm)
                  · skip
                    rcases hfin (col 25) with h25 | h25 | h25
                    · exact e26 (h8.trans h25.symm)
                    · skip
                      rcases hfin (col 26) with h26 | h26 | h26
                      · exact e55 (h16.trans h26.symm)
                      · skip
                        rcases hfin (col 11) with h11 | h11 | h11
                        · exact e29 (h9.trans h11.symm)
                        · skip
                          rcases hfin (col 14) with h14 | h14 | h14
                          · exact e48 (h14.trans h16.symm)
                          · exact e38 (h11.trans h14.symm)
                          · skip
                            rcases hfin (col 20) with h20 | h20 | h20
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e61 (h19.trans h20.symm)
                              · exact e1 (h0.trans h19.symm)
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e44 (h12.trans h27.symm)
                                  · skip
                                    rcases hfin (col 29) with h29 | h29 | h29
                                    · exact e11 (h2.trans h29.symm)
                                    · exact e69 (h27.trans h29.symm)
                                    · exact e62 (h19.trans h29.symm)
                                  · exact e23 (h7.trans h27.symm)
                                · exact e42 (h12.trans h22.symm)
                                · exact e41 (h12.trans h19.symm)
                            · exact e63 (h20.trans h22.symm)
                            · exact e49 (h14.trans h20.symm)
                        · skip
                          rcases hfin (col 36) with h36 | h36 | h36
                          · skip
                            rcases hfin (col 20) with h20 | h20 | h20
                            · exact e64 (h20.trans h36.symm)
                            · exact e63 (h20.trans h22.symm)
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · exact e41 (h12.trans h19.symm)
                                · exact e42 (h12.trans h22.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · exact e65 (h21.trans h33.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · exact e51 (h15.trans h37.symm)
                                          · skip
                                            rcases hfin (col 3) with h3 | h3 | h3
                                            · exact e14 (h3.trans h16.symm)
                                            · exact e13 (h3.trans h15.symm)
                                            · exact e15 (h3.trans h21.symm)
                                          · exact e22 (h7.trans h15.symm)
                                        · exact e70 (h28.trans h37.symm)
                                        · exact e66 (h21.trans h37.symm)
                                    · exact e39 (h11.trans h33.symm)
                                  · exact e38 (h11.trans h14.symm)
                              · exact e1 (h0.trans h19.symm)
                              · exact e61 (h19.trans h20.symm)
                          · exact e3 (h0.trans h36.symm)
                          · exact e40 (h11.trans h36.symm)
                      · exact e34 (h10.trans h26.symm)
                    · exact e33 (h10.trans h25.symm)
                · exact e19 (h6.trans h9.symm)
                · skip
                  rcases hfin (col 24) with h24 | h24 | h24
                  · exact e25 (h8.trans h24.symm)
                  · skip
                    rcases hfin (col 10) with h10 | h10 | h10
                    · skip
                      rcases hfin (col 27) with h27 | h27 | h27
                      · exact e35 (h10.trans h27.symm)
                      · skip
                        rcases hfin (col 29) with h29 | h29 | h29
                        · exact e11 (h2.trans h29.symm)
                        · exact e69 (h27.trans h29.symm)
                        · skip
                          rcases hfin (col 19) with h19 | h19 | h19
                          · skip
                            rcases hfin (col 12) with h12 | h12 | h12
                            · exact e41 (h12.trans h19.symm)
                            · exact e42 (h12.trans h22.symm)
                            · skip
                              rcases hfin (col 20) with h20 | h20 | h20
                              · exact e61 (h19.trans h20.symm)
                              · exact e63 (h20.trans h22.symm)
                              · skip
                                rcases hfin (col 35) with h35 | h35 | h35
                                · skip
                                  rcases hfin (col 36) with h36 | h36 | h36
                                  · skip
                                    rcases hfin (col 11) with h11 | h11 | h11
                                    · exact e40 (h11.trans h36.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · exact e38 (h11.trans h14.symm)
                                      · exact e49 (h14.trans h20.symm)
                                    · exact e29 (h9.trans h11.symm)
                                  · exact e3 (h0.trans h36.symm)
                                  · exact e64 (h20.trans h36.symm)
                                · exact e2 (h0.trans h35.symm)
                                · exact e71 (h29.trans h35.symm)
                          · exact e1 (h0.trans h19.symm)
                          · exact e62 (h19.trans h29.symm)
                      · exact e23 (h7.trans h27.symm)
                    · exact e36 (h10.trans h28.symm)
                    · skip
                      rcases hfin (col 25) with h25 | h25 | h25
                      · exact e26 (h8.trans h25.symm)
                      · skip
                        rcases hfin (col 26) with h26 | h26 | h26
                        · exact e55 (h16.trans h26.symm)
                        · skip
                          rcases hfin (col 11) with h11 | h11 | h11
                          · skip
                            rcases hfin (col 36) with h36 | h36 | h36
                            · exact e40 (h11.trans h36.symm)
                            · exact e3 (h0.trans h36.symm)
                            · skip
                              rcases hfin (col 20) with h20 | h20 | h20
                              · skip
                                rcases hfin (col 19) with h19 | h19 | h19
                                · exact e61 (h19.trans h20.symm)
                                · exact e1 (h0.trans h19.symm)
                                · skip
                                  rcases hfin (col 12) with h12 | h12 | h12
                                  · skip
                                    rcases hfin (col 27) with h27 | h27 | h27
                                    · exact e44 (h12.trans h27.symm)
                                    · skip
                                      rcases hfin (col 29) with h29 | h29 | h29
                                      · exact e11 (h2.trans h29.symm)
                                      · exact e69 (h27.trans h29.symm)
                                      · exact e62 (h19.trans h29.symm)
                                    · exact e23 (h7.trans h27.symm)
                                  · exact e42 (h12.trans h22.symm)
                                  · exact e41 (h12.trans h19.symm)
                              · exact e63 (h20.trans h22.symm)
                              · exact e64 (h20.trans h36.symm)
                          · skip
                            rcases hfin (col 14) with h14 | h14 | h14
                            · exact e48 (h14.trans h16.symm)
                            · exact e38 (h11.trans h14.symm)
                            · skip
                              rcases hfin (col 20) with h20 | h20 | h20
                              · skip
                                rcases hfin (col 19) with h19 | h19 | h19
                                · exact e61 (h19.trans h20.symm)
                                · exact e1 (h0.trans h19.symm)
                                · skip
                                  rcases hfin (col 12) with h12 | h12 | h12
                                  · skip
                                    rcases hfin (col 27) with h27 | h27 | h27
                                    · exact e44 (h12.trans h27.symm)
                                    · skip
                                      rcases hfin (col 29) with h29 | h29 | h29
                                      · exact e11 (h2.trans h29.symm)
                                      · exact e69 (h27.trans h29.symm)
                                      · exact e62 (h19.trans h29.symm)
                                    · exact e23 (h7.trans h27.symm)
                                  · exact e42 (h12.trans h22.symm)
                                  · exact e41 (h12.trans h19.symm)
                              · exact e63 (h20.trans h22.symm)
                              · exact e49 (h14.trans h20.symm)
                          · exact e29 (h9.trans h11.symm)
                        · exact e34 (h10.trans h26.symm)
                      · exact e33 (h10.trans h25.symm)
                  · exact e31 (h9.trans h24.symm)
              · exact e24 (h7.trans h28.symm)
            · skip
              rcases hfin (col 28) with h28 | h28 | h28
              · skip
                rcases hfin (col 25) with h25 | h25 | h25
                · exact e54 (h16.trans h25.symm)
                · exact e26 (h8.trans h25.symm)
                · skip
                  rcases hfin (col 10) with h10 | h10 | h10
                  · exact e36 (h10.trans h28.symm)
                  · skip
                    rcases hfin (col 27) with h27 | h27 | h27
                    · skip
                      rcases hfin (col 12) with h12 | h12 | h12
                      · exact e44 (h12.trans h27.symm)
                      · exact e42 (h12.trans h22.symm)
                      · skip
                        rcases hfin (col 26) with h26 | h26 | h26
                        · exact e55 (h16.trans h26.symm)
                        · exact e34 (h10.trans h26.symm)
                        · exact e43 (h12.trans h26.symm)
                    · exact e35 (h10.trans h27.symm)
                    · exact e23 (h7.trans h27.symm)
                  · exact e33 (h10.trans h25.symm)
              · exact e27 (h8.trans h28.symm)
              · exact e24 (h7.trans h28.symm)
            · skip
              rcases hfin (col 25) with h25 | h25 | h25
              · exact e54 (h16.trans h25.symm)
              · skip
                rcases hfin (col 34) with h34 | h34 | h34
                · exact e59 (h16.trans h34.symm)
                · skip
                  rcases hfin (col 9) with h9 | h9 | h9
                  · skip
                    rcases hfin (col 24) with h24 | h24 | h24
                    · exact e31 (h9.trans h24.symm)
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · exact e35 (h10.trans h27.symm)
                        · skip
                          rcases hfin (col 28) with h28 | h28 | h28
                          · exact e36 (h10.trans h28.symm)
                          · skip
                            rcases hfin (col 29) with h29 | h29 | h29
                            · exact e11 (h2.trans h29.symm)
                            · exact e69 (h27.trans h29.symm)
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · exact e41 (h12.trans h19.symm)
                                · exact e42 (h12.trans h22.symm)
                                · skip
                                  rcases hfin (col 20) with h20 | h20 | h20
                                  · exact e61 (h19.trans h20.symm)
                                  · exact e63 (h20.trans h22.symm)
                                  · skip
                                    rcases hfin (col 35) with h35 | h35 | h35
                                    · skip
                                      rcases hfin (col 36) with h36 | h36 | h36
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · skip
                                          rcases hfin (col 11) with h11 | h11 | h11
                                          · exact e29 (h9.trans h11.symm)
                                          · exact e38 (h11.trans h14.symm)
                                          · skip
                                            rcases hfin (col 26) with h26 | h26 | h26
                                            · exact e34 (h10.trans h26.symm)
                                            · skip
                                              rcases hfin (col 33) with h33 | h33 | h33
                                              · exact e58 (h16.trans h33.symm)
                                              · skip
                                                rcases hfin (col 21) with h21 | h21 | h21
                                                · exact e30 (h9.trans h21.symm)
                                                · exact e65 (h21.trans h33.symm)
                                                · skip
                                                  rcases hfin (col 37) with h37 | h37 | h37
                                                  · skip
                                                    rcases hfin (col 15) with h15 | h15 | h15
                                                    · exact e51 (h15.trans h37.symm)
                                                    · skip
                                                      rcases hfin (col 3) with h3 | h3 | h3
                                                      · exact e14 (h3.trans h16.symm)
                                                      · exact e13 (h3.trans h15.symm)
                                                      · exact e15 (h3.trans h21.symm)
                                                    · exact e22 (h7.trans h15.symm)
                                                  · exact e68 (h24.trans h37.symm)
                                                  · exact e66 (h21.trans h37.symm)
                                              · exact e39 (h11.trans h33.symm)
                                            · exact e43 (h12.trans h26.symm)
                                        · exact e49 (h14.trans h20.symm)
                                      · exact e3 (h0.trans h36.symm)
                                      · exact e64 (h20.trans h36.symm)
                                    · exact e2 (h0.trans h35.symm)
                                    · exact e71 (h29.trans h35.symm)
                              · exact e1 (h0.trans h19.symm)
                              · exact e62 (h19.trans h29.symm)
                          · exact e24 (h7.trans h28.symm)
                        · exact e23 (h7.trans h27.symm)
                      · exact e33 (h10.trans h25.symm)
                      · skip
                        rcases hfin (col 26) with h26 | h26 | h26
                        · exact e55 (h16.trans h26.symm)
                        · skip
                          rcases hfin (col 11) with h11 | h11 | h11
                          · exact e29 (h9.trans h11.symm)
                          · skip
                            rcases hfin (col 14) with h14 | h14 | h14
                            · exact e48 (h14.trans h16.symm)
                            · exact e38 (h11.trans h14.symm)
                            · skip
                              rcases hfin (col 20) with h20 | h20 | h20
                              · skip
                                rcases hfin (col 19) with h19 | h19 | h19
                                · exact e61 (h19.trans h20.symm)
                                · exact e1 (h0.trans h19.symm)
                                · skip
                                  rcases hfin (col 12) with h12 | h12 | h12
                                  · skip
                                    rcases hfin (col 27) with h27 | h27 | h27
                                    · exact e44 (h12.trans h27.symm)
                                    · skip
                                      rcases hfin (col 29) with h29 | h29 | h29
                                      · exact e11 (h2.trans h29.symm)
                                      · exact e69 (h27.trans h29.symm)
                                      · exact e62 (h19.trans h29.symm)
                                    · exact e23 (h7.trans h27.symm)
                                  · exact e42 (h12.trans h22.symm)
                                  · exact e41 (h12.trans h19.symm)
                              · exact e63 (h20.trans h22.symm)
                              · exact e49 (h14.trans h20.symm)
                          · skip
                            rcases hfin (col 36) with h36 | h36 | h36
                            · skip
                              rcases hfin (col 20) with h20 | h20 | h20
                              · exact e64 (h20.trans h36.symm)
                              · exact e63 (h20.trans h22.symm)
                              · skip
                                rcases hfin (col 19) with h19 | h19 | h19
                                · skip
                                  rcases hfin (col 12) with h12 | h12 | h12
                                  · exact e41 (h12.trans h19.symm)
                                  · exact e42 (h12.trans h22.symm)
                                  · skip
                                    rcases hfin (col 14) with h14 | h14 | h14
                                    · exact e48 (h14.trans h16.symm)
                                    · skip
                                      rcases hfin (col 33) with h33 | h33 | h33
                                      · exact e58 (h16.trans h33.symm)
                                      · skip
                                        rcases hfin (col 21) with h21 | h21 | h21
                                        · exact e30 (h9.trans h21.symm)
                                        · exact e65 (h21.trans h33.symm)
                                        · skip
                                          rcases hfin (col 37) with h37 | h37 | h37
                                          · skip
                                            rcases hfin (col 15) with h15 | h15 | h15
                                            · exact e51 (h15.trans h37.symm)
                                            · skip
                                              rcases hfin (col 3) with h3 | h3 | h3
                                              · exact e14 (h3.trans h16.symm)
                                              · exact e13 (h3.trans h15.symm)
                                              · exact e15 (h3.trans h21.symm)
                                            · exact e22 (h7.trans h15.symm)
                                          · exact e68 (h24.trans h37.symm)
                                          · exact e66 (h21.trans h37.symm)
                                      · exact e39 (h11.trans h33.symm)
                                    · exact e38 (h11.trans h14.symm)
                                · exact e1 (h0.trans h19.symm)
                                · exact e61 (h19.trans h20.symm)
                            · exact e3 (h0.trans h36.symm)
                            · exact e40 (h11.trans h36.symm)
                        · exact e34 (h10.trans h26.symm)
                    · exact e25 (h8.trans h24.symm)
                  · exact e19 (h6.trans h9.symm)
                  · skip
                    rcases hfin (col 10) with h10 | h10 | h10
                    · skip
                      rcases hfin (col 27) with h27 | h27 | h27
                      · exact e35 (h10.trans h27.symm)
                      · skip
                        rcases hfin (col 28) with h28 | h28 | h28
                        · exact e36 (h10.trans h28.symm)
                        · skip
                          rcases hfin (col 29) with h29 | h29 | h29
                          · exact e11 (h2.trans h29.symm)
                          · exact e69 (h27.trans h29.symm)
                          · skip
                            rcases hfin (col 19) with h19 | h19 | h19
                            · skip
                              rcases hfin (col 12) with h12 | h12 | h12
                              · exact e41 (h12.trans h19.symm)
                              · exact e42 (h12.trans h22.symm)
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · exact e61 (h19.trans h20.symm)
                                · exact e63 (h20.trans h22.symm)
                                · skip
                                  rcases hfin (col 35) with h35 | h35 | h35
                                  · skip
                                    rcases hfin (col 36) with h36 | h36 | h36
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e40 (h11.trans h36.symm)
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · exact e38 (h11.trans h14.symm)
                                        · exact e49 (h14.trans h20.symm)
                                      · exact e29 (h9.trans h11.symm)
                                    · exact e3 (h0.trans h36.symm)
                                    · exact e64 (h20.trans h36.symm)
                                  · exact e2 (h0.trans h35.symm)
                                  · exact e71 (h29.trans h35.symm)
                            · exact e1 (h0.trans h19.symm)
                            · exact e62 (h19.trans h29.symm)
                        · exact e24 (h7.trans h28.symm)
                      · exact e23 (h7.trans h27.symm)
                    · exact e33 (h10.trans h25.symm)
                    · skip
                      rcases hfin (col 26) with h26 | h26 | h26
                      · exact e55 (h16.trans h26.symm)
                      · skip
                        rcases hfin (col 11) with h11 | h11 | h11
                        · skip
                          rcases hfin (col 36) with h36 | h36 | h36
                          · exact e40 (h11.trans h36.symm)
                          · exact e3 (h0.trans h36.symm)
                          · skip
                            rcases hfin (col 20) with h20 | h20 | h20
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e61 (h19.trans h20.symm)
                              · exact e1 (h0.trans h19.symm)
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e44 (h12.trans h27.symm)
                                  · skip
                                    rcases hfin (col 29) with h29 | h29 | h29
                                    · exact e11 (h2.trans h29.symm)
                                    · exact e69 (h27.trans h29.symm)
                                    · exact e62 (h19.trans h29.symm)
                                  · exact e23 (h7.trans h27.symm)
                                · exact e42 (h12.trans h22.symm)
                                · exact e41 (h12.trans h19.symm)
                            · exact e63 (h20.trans h22.symm)
                            · exact e64 (h20.trans h36.symm)
                        · skip
                          rcases hfin (col 14) with h14 | h14 | h14
                          · exact e48 (h14.trans h16.symm)
                          · exact e38 (h11.trans h14.symm)
                          · skip
                            rcases hfin (col 20) with h20 | h20 | h20
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e61 (h19.trans h20.symm)
                              · exact e1 (h0.trans h19.symm)
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e44 (h12.trans h27.symm)
                                  · skip
                                    rcases hfin (col 29) with h29 | h29 | h29
                                    · exact e11 (h2.trans h29.symm)
                                    · exact e69 (h27.trans h29.symm)
                                    · exact e62 (h19.trans h29.symm)
                                  · exact e23 (h7.trans h27.symm)
                                · exact e42 (h12.trans h22.symm)
                                · exact e41 (h12.trans h19.symm)
                            · exact e63 (h20.trans h22.symm)
                            · exact e49 (h14.trans h20.symm)
                        · exact e29 (h9.trans h11.symm)
                      · exact e34 (h10.trans h26.symm)
                · exact e28 (h8.trans h34.symm)
              · exact e26 (h8.trans h25.symm)
        · skip
          rcases hfin (col 36) with h36 | h36 | h36
          · skip
            rcases hfin (col 20) with h20 | h20 | h20
            · exact e64 (h20.trans h36.symm)
            · exact e63 (h20.trans h22.symm)
            · skip
              rcases hfin (col 19) with h19 | h19 | h19
              · skip
                rcases hfin (col 12) with h12 | h12 | h12
                · exact e41 (h12.trans h19.symm)
                · exact e42 (h12.trans h22.symm)
                · skip
                  rcases hfin (col 14) with h14 | h14 | h14
                  · exact e48 (h14.trans h16.symm)
                  · skip
                    rcases hfin (col 11) with h11 | h11 | h11
                    · exact e40 (h11.trans h36.symm)
                    · exact e38 (h11.trans h14.symm)
                    · skip
                      rcases hfin (col 26) with h26 | h26 | h26
                      · exact e55 (h16.trans h26.symm)
                      · skip
                        rcases hfin (col 33) with h33 | h33 | h33
                        · exact e58 (h16.trans h33.symm)
                        · skip
                          rcases hfin (col 7) with h7 | h7 | h7
                          · exact e9 (h2.trans h7.symm)
                          · skip
                            rcases hfin (col 27) with h27 | h27 | h27
                            · skip
                              rcases hfin (col 10) with h10 | h10 | h10
                              · exact e35 (h10.trans h27.symm)
                              · exact e34 (h10.trans h26.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · skip
                                  rcases hfin (col 25) with h25 | h25 | h25
                                  · exact e54 (h16.trans h25.symm)
                                  · skip
                                    rcases hfin (col 8) with h8 | h8 | h8
                                    · exact e27 (h8.trans h28.symm)
                                    · exact e26 (h8.trans h25.symm)
                                    · skip
                                      rcases hfin (col 34) with h34 | h34 | h34
                                      · exact e59 (h16.trans h34.symm)
                                      · skip
                                        rcases hfin (col 13) with h13 | h13 | h13
                                        · skip
                                          rcases hfin (col 24) with h24 | h24 | h24
                                          · exact e45 (h13.trans h24.symm)
                                          · skip
                                            rcases hfin (col 9) with h9 | h9 | h9
                                            · skip
                                              rcases hfin (col 21) with h21 | h21 | h21
                                              · exact e30 (h9.trans h21.symm)
                                              · exact e65 (h21.trans h33.symm)
                                              · skip
                                                rcases hfin (col 37) with h37 | h37 | h37
                                                · exact e70 (h28.trans h37.symm)
                                                · exact e68 (h24.trans h37.symm)
                                                · exact e66 (h21.trans h37.symm)
                                            · exact e31 (h9.trans h24.symm)
                                            · exact e19 (h6.trans h9.symm)
                                          · exact e25 (h8.trans h24.symm)
                                        · exact e47 (h13.trans h34.symm)
                                        · exact e20 (h6.trans h13.symm)
                                      · exact e28 (h8.trans h34.symm)
                                  · exact e33 (h10.trans h25.symm)
                                · exact e24 (h7.trans h28.symm)
                                · exact e36 (h10.trans h28.symm)
                            · exact e23 (h7.trans h27.symm)
                            · exact e44 (h12.trans h27.symm)
                          · skip
                            rcases hfin (col 8) with h8 | h8 | h8
                            · skip
                              rcases hfin (col 28) with h28 | h28 | h28
                              · exact e27 (h8.trans h28.symm)
                              · skip
                                rcases hfin (col 9) with h9 | h9 | h9
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · exact e30 (h9.trans h21.symm)
                                  · exact e65 (h21.trans h33.symm)
                                  · skip
                                    rcases hfin (col 37) with h37 | h37 | h37
                                    · skip
                                      rcases hfin (col 15) with h15 | h15 | h15
                                      · exact e51 (h15.trans h37.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e13 (h3.trans h15.symm)
                                        · exact e15 (h3.trans h21.symm)
                                      · exact e22 (h7.trans h15.symm)
                                    · exact e70 (h28.trans h37.symm)
                                    · exact e66 (h21.trans h37.symm)
                                · skip
                                  rcases hfin (col 24) with h24 | h24 | h24
                                  · exact e25 (h8.trans h24.symm)
                                  · exact e31 (h9.trans h24.symm)
                                  · skip
                                    rcases hfin (col 37) with h37 | h37 | h37
                                    · skip
                                      rcases hfin (col 15) with h15 | h15 | h15
                                      · exact e51 (h15.trans h37.symm)
                                      · skip
                                        rcases hfin (col 21) with h21 | h21 | h21
                                        · exact e66 (h21.trans h37.symm)
                                        · exact e30 (h9.trans h21.symm)
                                        · skip
                                          rcases hfin (col 3) with h3 | h3 | h3
                                          · exact e14 (h3.trans h16.symm)
                                          · exact e13 (h3.trans h15.symm)
                                          · exact e15 (h3.trans h21.symm)
                                      · exact e22 (h7.trans h15.symm)
                                    · exact e70 (h28.trans h37.symm)
                                    · exact e68 (h24.trans h37.symm)
                                · exact e19 (h6.trans h9.symm)
                              · exact e24 (h7.trans h28.symm)
                            · skip
                              rcases hfin (col 28) with h28 | h28 | h28
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · exact e36 (h10.trans h28.symm)
                                · exact e34 (h10.trans h26.symm)
                                · skip
                                  rcases hfin (col 25) with h25 | h25 | h25
                                  · exact e54 (h16.trans h25.symm)
                                  · exact e26 (h8.trans h25.symm)
                                  · exact e33 (h10.trans h25.symm)
                              · exact e27 (h8.trans h28.symm)
                              · exact e24 (h7.trans h28.symm)
                            · skip
                              rcases hfin (col 25) with h25 | h25 | h25
                              · exact e54 (h16.trans h25.symm)
                              · skip
                                rcases hfin (col 34) with h34 | h34 | h34
                                · exact e59 (h16.trans h34.symm)
                                · skip
                                  rcases hfin (col 13) with h13 | h13 | h13
                                  · skip
                                    rcases hfin (col 24) with h24 | h24 | h24
                                    · exact e45 (h13.trans h24.symm)
                                    · skip
                                      rcases hfin (col 9) with h9 | h9 | h9
                                      · skip
                                        rcases hfin (col 21) with h21 | h21 | h21
                                        · exact e30 (h9.trans h21.symm)
                                        · exact e65 (h21.trans h33.symm)
                                        · skip
                                          rcases hfin (col 37) with h37 | h37 | h37
                                          · skip
                                            rcases hfin (col 15) with h15 | h15 | h15
                                            · exact e51 (h15.trans h37.symm)
                                            · skip
                                              rcases hfin (col 3) with h3 | h3 | h3
                                              · exact e14 (h3.trans h16.symm)
                                              · exact e13 (h3.trans h15.symm)
                                              · exact e15 (h3.trans h21.symm)
                                            · exact e22 (h7.trans h15.symm)
                                          · exact e68 (h24.trans h37.symm)
                                          · exact e66 (h21.trans h37.symm)
                                      · exact e31 (h9.trans h24.symm)
                                      · exact e19 (h6.trans h9.symm)
                                    · exact e25 (h8.trans h24.symm)
                                  · exact e47 (h13.trans h34.symm)
                                  · exact e20 (h6.trans h13.symm)
                                · exact e28 (h8.trans h34.symm)
                              · exact e26 (h8.trans h25.symm)
                        · exact e39 (h11.trans h33.symm)
                      · exact e43 (h12.trans h26.symm)
                  · exact e49 (h14.trans h20.symm)
              · exact e1 (h0.trans h19.symm)
              · exact e61 (h19.trans h20.symm)
          · exact e3 (h0.trans h36.symm)
          · exact e21 (h6.trans h36.symm)
      · exact e0 (h0.trans h4.symm)
      · skip
        rcases hfin (col 1) with h1 | h1 | h1
        · exact e6 (h1.trans h16.symm)
        · skip
          rcases hfin (col 30) with h30 | h30 | h30
          · exact e56 (h16.trans h30.symm)
          · skip
            rcases hfin (col 6) with h6 | h6 | h6
            · skip
              rcases hfin (col 13) with h13 | h13 | h13
              · exact e20 (h6.trans h13.symm)
              · exact e46 (h13.trans h30.symm)
              · skip
                rcases hfin (col 36) with h36 | h36 | h36
                · exact e21 (h6.trans h36.symm)
                · exact e3 (h0.trans h36.symm)
                · skip
                  rcases hfin (col 20) with h20 | h20 | h20
                  · skip
                    rcases hfin (col 19) with h19 | h19 | h19
                    · exact e61 (h19.trans h20.symm)
                    · exact e1 (h0.trans h19.symm)
                    · skip
                      rcases hfin (col 12) with h12 | h12 | h12
                      · skip
                        rcases hfin (col 29) with h29 | h29 | h29
                        · exact e11 (h2.trans h29.symm)
                        · skip
                          rcases hfin (col 27) with h27 | h27 | h27
                          · exact e44 (h12.trans h27.symm)
                          · exact e69 (h27.trans h29.symm)
                          · skip
                            rcases hfin (col 7) with h7 | h7 | h7
                            · exact e9 (h2.trans h7.symm)
                            · skip
                              rcases hfin (col 34) with h34 | h34 | h34
                              · exact e59 (h16.trans h34.symm)
                              · skip
                                rcases hfin (col 8) with h8 | h8 | h8
                                · skip
                                  rcases hfin (col 24) with h24 | h24 | h24
                                  · exact e25 (h8.trans h24.symm)
                                  · skip
                                    rcases hfin (col 9) with h9 | h9 | h9
                                    · exact e19 (h6.trans h9.symm)
                                    · exact e31 (h9.trans h24.symm)
                                    · skip
                                      rcases hfin (col 28) with h28 | h28 | h28
                                      · exact e27 (h8.trans h28.symm)
                                      · exact e24 (h7.trans h28.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · exact e51 (h15.trans h37.symm)
                                          · exact e22 (h7.trans h15.symm)
                                          · skip
                                            rcases hfin (col 21) with h21 | h21 | h21
                                            · exact e66 (h21.trans h37.symm)
                                            · skip
                                              rcases hfin (col 3) with h3 | h3 | h3
                                              · exact e14 (h3.trans h16.symm)
                                              · exact e15 (h3.trans h21.symm)
                                              · exact e13 (h3.trans h15.symm)
                                            · exact e30 (h9.trans h21.symm)
                                        · exact e68 (h24.trans h37.symm)
                                        · exact e70 (h28.trans h37.symm)
                                  · exact e45 (h13.trans h24.symm)
                                · exact e28 (h8.trans h34.symm)
                                · skip
                                  rcases hfin (col 28) with h28 | h28 | h28
                                  · skip
                                    rcases hfin (col 10) with h10 | h10 | h10
                                    · exact e36 (h10.trans h28.symm)
                                    · skip
                                      rcases hfin (col 25) with h25 | h25 | h25
                                      · exact e54 (h16.trans h25.symm)
                                      · exact e33 (h10.trans h25.symm)
                                      · exact e26 (h8.trans h25.symm)
                                    · exact e35 (h10.trans h27.symm)
                                  · exact e24 (h7.trans h28.symm)
                                  · exact e27 (h8.trans h28.symm)
                              · exact e47 (h13.trans h34.symm)
                            · exact e23 (h7.trans h27.symm)
                        · exact e62 (h19.trans h29.symm)
                      · exact e42 (h12.trans h22.symm)
                      · exact e41 (h12.trans h19.symm)
                  · exact e63 (h20.trans h22.symm)
                  · exact e64 (h20.trans h36.symm)
            · skip
              rcases hfin (col 7) with h7 | h7 | h7
              · exact e9 (h2.trans h7.symm)
              · skip
                rcases hfin (col 8) with h8 | h8 | h8
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · exact e27 (h8.trans h28.symm)
                  · exact e24 (h7.trans h28.symm)
                  · skip
                    rcases hfin (col 9) with h9 | h9 | h9
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · exact e35 (h10.trans h27.symm)
                        · exact e23 (h7.trans h27.symm)
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · skip
                            rcases hfin (col 19) with h19 | h19 | h19
                            · exact e41 (h12.trans h19.symm)
                            · exact e1 (h0.trans h19.symm)
                            · skip
                              rcases hfin (col 20) with h20 | h20 | h20
                              · skip
                                rcases hfin (col 29) with h29 | h29 | h29
                                · exact e11 (h2.trans h29.symm)
                                · skip
                                  rcases hfin (col 36) with h36 | h36 | h36
                                  · exact e64 (h20.trans h36.symm)
                                  · exact e3 (h0.trans h36.symm)
                                  · skip
                                    rcases hfin (col 11) with h11 | h11 | h11
                                    · exact e29 (h9.trans h11.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · exact e38 (h11.trans h14.symm)
                                      · skip
                                        rcases hfin (col 33) with h33 | h33 | h33
                                        · exact e58 (h16.trans h33.symm)
                                        · exact e39 (h11.trans h33.symm)
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e30 (h9.trans h21.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · skip
                                              rcases hfin (col 15) with h15 | h15 | h15
                                              · exact e51 (h15.trans h37.symm)
                                              · exact e22 (h7.trans h15.symm)
                                              · skip
                                                rcases hfin (col 3) with h3 | h3 | h3
                                                · exact e14 (h3.trans h16.symm)
                                                · exact e15 (h3.trans h21.symm)
                                                · exact e13 (h3.trans h15.symm)
                                            · exact e66 (h21.trans h37.symm)
                                            · exact e70 (h28.trans h37.symm)
                                          · exact e65 (h21.trans h33.symm)
                                    · exact e40 (h11.trans h36.symm)
                                · exact e62 (h19.trans h29.symm)
                              · exact e63 (h20.trans h22.symm)
                              · exact e61 (h19.trans h20.symm)
                          · exact e42 (h12.trans h22.symm)
                          · exact e44 (h12.trans h27.symm)
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e26 (h8.trans h25.symm)
                        · exact e33 (h10.trans h25.symm)
                        · skip
                          rcases hfin (col 26) with h26 | h26 | h26
                          · exact e55 (h16.trans h26.symm)
                          · exact e34 (h10.trans h26.symm)
                          · skip
                            rcases hfin (col 12) with h12 | h12 | h12
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e41 (h12.trans h19.symm)
                              · exact e1 (h0.trans h19.symm)
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e44 (h12.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                  · skip
                                    rcases hfin (col 29) with h29 | h29 | h29
                                    · exact e11 (h2.trans h29.symm)
                                    · skip
                                      rcases hfin (col 36) with h36 | h36 | h36
                                      · exact e64 (h20.trans h36.symm)
                                      · exact e3 (h0.trans h36.symm)
                                      · skip
                                        rcases hfin (col 11) with h11 | h11 | h11
                                        · exact e29 (h9.trans h11.symm)
                                        · skip
                                          rcases hfin (col 14) with h14 | h14 | h14
                                          · exact e48 (h14.trans h16.symm)
                                          · exact e38 (h11.trans h14.symm)
                                          · skip
                                            rcases hfin (col 33) with h33 | h33 | h33
                                            · exact e58 (h16.trans h33.symm)
                                            · exact e39 (h11.trans h33.symm)
                                            · skip
                                              rcases hfin (col 21) with h21 | h21 | h21
                                              · exact e30 (h9.trans h21.symm)
                                              · skip
                                                rcases hfin (col 37) with h37 | h37 | h37
                                                · skip
                                                  rcases hfin (col 15) with h15 | h15 | h15
                                                  · exact e51 (h15.trans h37.symm)
                                                  · exact e22 (h7.trans h15.symm)
                                                  · skip
                                                    rcases hfin (col 3) with h3 | h3 | h3
                                                    · exact e14 (h3.trans h16.symm)
                                                    · exact e15 (h3.trans h21.symm)
                                                    · exact e13 (h3.trans h15.symm)
                                                · exact e66 (h21.trans h37.symm)
                                                · exact e70 (h28.trans h37.symm)
                                              · exact e65 (h21.trans h33.symm)
                                        · exact e40 (h11.trans h36.symm)
                                    · exact e62 (h19.trans h29.symm)
                                · exact e63 (h20.trans h22.symm)
                                · exact e61 (h19.trans h20.symm)
                            · exact e42 (h12.trans h22.symm)
                            · exact e43 (h12.trans h26.symm)
                      · exact e36 (h10.trans h28.symm)
                    · exact e19 (h6.trans h9.symm)
                    · skip
                      rcases hfin (col 24) with h24 | h24 | h24
                      · exact e25 (h8.trans h24.symm)
                      · skip
                        rcases hfin (col 37) with h37 | h37 | h37
                        · skip
                          rcases hfin (col 15) with h15 | h15 | h15
                          · exact e51 (h15.trans h37.symm)
                          · exact e22 (h7.trans h15.symm)
                          · skip
                            rcases hfin (col 21) with h21 | h21 | h21
                            · exact e66 (h21.trans h37.symm)
                            · skip
                              rcases hfin (col 3) with h3 | h3 | h3
                              · exact e14 (h3.trans h16.symm)
                              · exact e15 (h3.trans h21.symm)
                              · exact e13 (h3.trans h15.symm)
                            · exact e30 (h9.trans h21.symm)
                        · exact e68 (h24.trans h37.symm)
                        · exact e70 (h28.trans h37.symm)
                      · exact e31 (h9.trans h24.symm)
                · skip
                  rcases hfin (col 25) with h25 | h25 | h25
                  · exact e54 (h16.trans h25.symm)
                  · exact e26 (h8.trans h25.symm)
                  · skip
                    rcases hfin (col 34) with h34 | h34 | h34
                    · exact e59 (h16.trans h34.symm)
                    · exact e28 (h8.trans h34.symm)
                    · skip
                      rcases hfin (col 13) with h13 | h13 | h13
                      · skip
                        rcases hfin (col 24) with h24 | h24 | h24
                        · exact e45 (h13.trans h24.symm)
                        · exact e25 (h8.trans h24.symm)
                        · skip
                          rcases hfin (col 9) with h9 | h9 | h9
                          · skip
                            rcases hfin (col 10) with h10 | h10 | h10
                            · skip
                              rcases hfin (col 27) with h27 | h27 | h27
                              · exact e35 (h10.trans h27.symm)
                              · exact e23 (h7.trans h27.symm)
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · exact e41 (h12.trans h19.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · skip
                                      rcases hfin (col 28) with h28 | h28 | h28
                                      · exact e36 (h10.trans h28.symm)
                                      · exact e24 (h7.trans h28.symm)
                                      · skip
                                        rcases hfin (col 29) with h29 | h29 | h29
                                        · exact e11 (h2.trans h29.symm)
                                        · skip
                                          rcases hfin (col 36) with h36 | h36 | h36
                                          · exact e64 (h20.trans h36.symm)
                                          · exact e3 (h0.trans h36.symm)
                                          · skip
                                            rcases hfin (col 11) with h11 | h11 | h11
                                            · exact e29 (h9.trans h11.symm)
                                            · skip
                                              rcases hfin (col 14) with h14 | h14 | h14
                                              · exact e48 (h14.trans h16.symm)
                                              · exact e38 (h11.trans h14.symm)
                                              · skip
                                                rcases hfin (col 33) with h33 | h33 | h33
                                                · exact e58 (h16.trans h33.symm)
                                                · exact e39 (h11.trans h33.symm)
                                                · skip
                                                  rcases hfin (col 21) with h21 | h21 | h21
                                                  · exact e30 (h9.trans h21.symm)
                                                  · skip
                                                    rcases hfin (col 37) with h37 | h37 | h37
                                                    · skip
                                                      rcases hfin (col 15) with h15 | h15 | h15
                                                      · exact e51 (h15.trans h37.symm)
                                                      · exact e22 (h7.trans h15.symm)
                                                      · skip
                                                        rcases hfin (col 3) with h3 | h3 | h3
                                                        · exact e14 (h3.trans h16.symm)
                                                        · exact e15 (h3.trans h21.symm)
                                                        · exact e13 (h3.trans h15.symm)
                                                    · exact e66 (h21.trans h37.symm)
                                                    · exact e68 (h24.trans h37.symm)
                                                  · exact e65 (h21.trans h33.symm)
                                            · exact e40 (h11.trans h36.symm)
                                        · exact e62 (h19.trans h29.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · exact e61 (h19.trans h20.symm)
                                · exact e42 (h12.trans h22.symm)
                                · exact e44 (h12.trans h27.symm)
                            · skip
                              rcases hfin (col 26) with h26 | h26 | h26
                              · exact e55 (h16.trans h26.symm)
                              · exact e34 (h10.trans h26.symm)
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · exact e41 (h12.trans h19.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · skip
                                      rcases hfin (col 27) with h27 | h27 | h27
                                      · exact e44 (h12.trans h27.symm)
                                      · exact e23 (h7.trans h27.symm)
                                      · skip
                                        rcases hfin (col 29) with h29 | h29 | h29
                                        · exact e11 (h2.trans h29.symm)
                                        · skip
                                          rcases hfin (col 36) with h36 | h36 | h36
                                          · exact e64 (h20.trans h36.symm)
                                          · exact e3 (h0.trans h36.symm)
                                          · skip
                                            rcases hfin (col 11) with h11 | h11 | h11
                                            · exact e29 (h9.trans h11.symm)
                                            · skip
                                              rcases hfin (col 14) with h14 | h14 | h14
                                              · exact e48 (h14.trans h16.symm)
                                              · exact e38 (h11.trans h14.symm)
                                              · skip
                                                rcases hfin (col 33) with h33 | h33 | h33
                                                · exact e58 (h16.trans h33.symm)
                                                · exact e39 (h11.trans h33.symm)
                                                · skip
                                                  rcases hfin (col 21) with h21 | h21 | h21
                                                  · exact e30 (h9.trans h21.symm)
                                                  · skip
                                                    rcases hfin (col 37) with h37 | h37 | h37
                                                    · skip
                                                      rcases hfin (col 15) with h15 | h15 | h15
                                                      · exact e51 (h15.trans h37.symm)
                                                      · exact e22 (h7.trans h15.symm)
                                                      · skip
                                                        rcases hfin (col 3) with h3 | h3 | h3
                                                        · exact e14 (h3.trans h16.symm)
                                                        · exact e15 (h3.trans h21.symm)
                                                        · exact e13 (h3.trans h15.symm)
                                                    · exact e66 (h21.trans h37.symm)
                                                    · exact e68 (h24.trans h37.symm)
                                                  · exact e65 (h21.trans h33.symm)
                                            · exact e40 (h11.trans h36.symm)
                                        · exact e62 (h19.trans h29.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · exact e61 (h19.trans h20.symm)
                                · exact e42 (h12.trans h22.symm)
                                · exact e43 (h12.trans h26.symm)
                            · exact e33 (h10.trans h25.symm)
                          · exact e19 (h6.trans h9.symm)
                          · exact e31 (h9.trans h24.symm)
                      · exact e20 (h6.trans h13.symm)
                      · exact e47 (h13.trans h34.symm)
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · skip
                    rcases hfin (col 25) with h25 | h25 | h25
                    · exact e54 (h16.trans h25.symm)
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · exact e36 (h10.trans h28.symm)
                      · exact e33 (h10.trans h25.symm)
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · exact e44 (h12.trans h27.symm)
                          · exact e42 (h12.trans h22.symm)
                          · skip
                            rcases hfin (col 19) with h19 | h19 | h19
                            · skip
                              rcases hfin (col 20) with h20 | h20 | h20
                              · exact e61 (h19.trans h20.symm)
                              · exact e63 (h20.trans h22.symm)
                              · skip
                                rcases hfin (col 36) with h36 | h36 | h36
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · skip
                                    rcases hfin (col 11) with h11 | h11 | h11
                                    · exact e40 (h11.trans h36.symm)
                                    · exact e38 (h11.trans h14.symm)
                                    · skip
                                      rcases hfin (col 9) with h9 | h9 | h9
                                      · skip
                                        rcases hfin (col 24) with h24 | h24 | h24
                                        · exact e31 (h9.trans h24.symm)
                                        · skip
                                          rcases hfin (col 37) with h37 | h37 | h37
                                          · exact e70 (h28.trans h37.symm)
                                          · exact e68 (h24.trans h37.symm)
                                          · skip
                                            rcases hfin (col 15) with h15 | h15 | h15
                                            · skip
                                              rcases hfin (col 21) with h21 | h21 | h21
                                              · exact e30 (h9.trans h21.symm)
                                              · skip
                                                rcases hfin (col 33) with h33 | h33 | h33
                                                · exact e58 (h16.trans h33.symm)
                                                · exact e65 (h21.trans h33.symm)
                                                · exact e39 (h11.trans h33.symm)
                                              · exact e66 (h21.trans h37.symm)
                                            · exact e22 (h7.trans h15.symm)
                                            · exact e51 (h15.trans h37.symm)
                                        · exact e25 (h8.trans h24.symm)
                                      · exact e19 (h6.trans h9.symm)
                                      · exact e29 (h9.trans h11.symm)
                                  · exact e49 (h14.trans h20.symm)
                                · exact e3 (h0.trans h36.symm)
                                · exact e64 (h20.trans h36.symm)
                            · exact e1 (h0.trans h19.symm)
                            · exact e41 (h12.trans h19.symm)
                        · exact e23 (h7.trans h27.symm)
                        · exact e35 (h10.trans h27.symm)
                    · exact e26 (h8.trans h25.symm)
                  · exact e24 (h7.trans h28.symm)
                  · exact e27 (h8.trans h28.symm)
              · skip
                rcases hfin (col 8) with h8 | h8 | h8
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · exact e27 (h8.trans h28.symm)
                  · skip
                    rcases hfin (col 9) with h9 | h9 | h9
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · exact e35 (h10.trans h27.symm)
                        · skip
                          rcases hfin (col 29) with h29 | h29 | h29
                          · exact e11 (h2.trans h29.symm)
                          · exact e69 (h27.trans h29.symm)
                          · skip
                            rcases hfin (col 19) with h19 | h19 | h19
                            · skip
                              rcases hfin (col 12) with h12 | h12 | h12
                              · exact e41 (h12.trans h19.symm)
                              · exact e42 (h12.trans h22.symm)
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · exact e61 (h19.trans h20.symm)
                                · exact e63 (h20.trans h22.symm)
                                · skip
                                  rcases hfin (col 35) with h35 | h35 | h35
                                  · skip
                                    rcases hfin (col 36) with h36 | h36 | h36
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · skip
                                        rcases hfin (col 11) with h11 | h11 | h11
                                        · exact e29 (h9.trans h11.symm)
                                        · exact e38 (h11.trans h14.symm)
                                        · skip
                                          rcases hfin (col 26) with h26 | h26 | h26
                                          · exact e34 (h10.trans h26.symm)
                                          · skip
                                            rcases hfin (col 33) with h33 | h33 | h33
                                            · exact e58 (h16.trans h33.symm)
                                            · skip
                                              rcases hfin (col 21) with h21 | h21 | h21
                                              · exact e30 (h9.trans h21.symm)
                                              · exact e65 (h21.trans h33.symm)
                                              · skip
                                                rcases hfin (col 37) with h37 | h37 | h37
                                                · skip
                                                  rcases hfin (col 15) with h15 | h15 | h15
                                                  · exact e51 (h15.trans h37.symm)
                                                  · skip
                                                    rcases hfin (col 3) with h3 | h3 | h3
                                                    · exact e14 (h3.trans h16.symm)
                                                    · exact e13 (h3.trans h15.symm)
                                                    · exact e15 (h3.trans h21.symm)
                                                  · exact e22 (h7.trans h15.symm)
                                                · exact e70 (h28.trans h37.symm)
                                                · exact e66 (h21.trans h37.symm)
                                            · exact e39 (h11.trans h33.symm)
                                          · exact e43 (h12.trans h26.symm)
                                      · exact e49 (h14.trans h20.symm)
                                    · exact e3 (h0.trans h36.symm)
                                    · exact e64 (h20.trans h36.symm)
                                  · exact e2 (h0.trans h35.symm)
                                  · exact e71 (h29.trans h35.symm)
                            · exact e1 (h0.trans h19.symm)
                            · exact e62 (h19.trans h29.symm)
                        · exact e23 (h7.trans h27.symm)
                      · exact e36 (h10.trans h28.symm)
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e26 (h8.trans h25.symm)
                        · skip
                          rcases hfin (col 26) with h26 | h26 | h26
                          · exact e55 (h16.trans h26.symm)
                          · skip
                            rcases hfin (col 11) with h11 | h11 | h11
                            · exact e29 (h9.trans h11.symm)
                            · skip
                              rcases hfin (col 14) with h14 | h14 | h14
                              · exact e48 (h14.trans h16.symm)
                              · exact e38 (h11.trans h14.symm)
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · exact e61 (h19.trans h20.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · skip
                                      rcases hfin (col 27) with h27 | h27 | h27
                                      · exact e44 (h12.trans h27.symm)
                                      · skip
                                        rcases hfin (col 29) with h29 | h29 | h29
                                        · exact e11 (h2.trans h29.symm)
                                        · exact e69 (h27.trans h29.symm)
                                        · exact e62 (h19.trans h29.symm)
                                      · exact e23 (h7.trans h27.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · exact e41 (h12.trans h19.symm)
                                · exact e63 (h20.trans h22.symm)
                                · exact e49 (h14.trans h20.symm)
                            · skip
                              rcases hfin (col 36) with h36 | h36 | h36
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · exact e64 (h20.trans h36.symm)
                                · exact e63 (h20.trans h22.symm)
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · exact e41 (h12.trans h19.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · skip
                                        rcases hfin (col 33) with h33 | h33 | h33
                                        · exact e58 (h16.trans h33.symm)
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e30 (h9.trans h21.symm)
                                          · exact e65 (h21.trans h33.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · skip
                                              rcases hfin (col 15) with h15 | h15 | h15
                                              · exact e51 (h15.trans h37.symm)
                                              · skip
                                                rcases hfin (col 3) with h3 | h3 | h3
                                                · exact e14 (h3.trans h16.symm)
                                                · exact e13 (h3.trans h15.symm)
                                                · exact e15 (h3.trans h21.symm)
                                              · exact e22 (h7.trans h15.symm)
                                            · exact e70 (h28.trans h37.symm)
                                            · exact e66 (h21.trans h37.symm)
                                        · exact e39 (h11.trans h33.symm)
                                      · exact e38 (h11.trans h14.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · exact e61 (h19.trans h20.symm)
                              · exact e3 (h0.trans h36.symm)
                              · exact e40 (h11.trans h36.symm)
                          · exact e34 (h10.trans h26.symm)
                        · exact e33 (h10.trans h25.symm)
                    · exact e19 (h6.trans h9.symm)
                    · skip
                      rcases hfin (col 24) with h24 | h24 | h24
                      · exact e25 (h8.trans h24.symm)
                      · skip
                        rcases hfin (col 10) with h10 | h10 | h10
                        · skip
                          rcases hfin (col 27) with h27 | h27 | h27
                          · exact e35 (h10.trans h27.symm)
                          · skip
                            rcases hfin (col 29) with h29 | h29 | h29
                            · exact e11 (h2.trans h29.symm)
                            · exact e69 (h27.trans h29.symm)
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · exact e41 (h12.trans h19.symm)
                                · exact e42 (h12.trans h22.symm)
                                · skip
                                  rcases hfin (col 20) with h20 | h20 | h20
                                  · exact e61 (h19.trans h20.symm)
                                  · exact e63 (h20.trans h22.symm)
                                  · skip
                                    rcases hfin (col 35) with h35 | h35 | h35
                                    · skip
                                      rcases hfin (col 36) with h36 | h36 | h36
                                      · skip
                                        rcases hfin (col 11) with h11 | h11 | h11
                                        · exact e40 (h11.trans h36.symm)
                                        · skip
                                          rcases hfin (col 14) with h14 | h14 | h14
                                          · exact e48 (h14.trans h16.symm)
                                          · exact e38 (h11.trans h14.symm)
                                          · exact e49 (h14.trans h20.symm)
                                        · exact e29 (h9.trans h11.symm)
                                      · exact e3 (h0.trans h36.symm)
                                      · exact e64 (h20.trans h36.symm)
                                    · exact e2 (h0.trans h35.symm)
                                    · exact e71 (h29.trans h35.symm)
                              · exact e1 (h0.trans h19.symm)
                              · exact e62 (h19.trans h29.symm)
                          · exact e23 (h7.trans h27.symm)
                        · exact e36 (h10.trans h28.symm)
                        · skip
                          rcases hfin (col 25) with h25 | h25 | h25
                          · exact e26 (h8.trans h25.symm)
                          · skip
                            rcases hfin (col 26) with h26 | h26 | h26
                            · exact e55 (h16.trans h26.symm)
                            · skip
                              rcases hfin (col 11) with h11 | h11 | h11
                              · skip
                                rcases hfin (col 36) with h36 | h36 | h36
                                · exact e40 (h11.trans h36.symm)
                                · exact e3 (h0.trans h36.symm)
                                · skip
                                  rcases hfin (col 20) with h20 | h20 | h20
                                  · skip
                                    rcases hfin (col 19) with h19 | h19 | h19
                                    · exact e61 (h19.trans h20.symm)
                                    · exact e1 (h0.trans h19.symm)
                                    · skip
                                      rcases hfin (col 12) with h12 | h12 | h12
                                      · skip
                                        rcases hfin (col 27) with h27 | h27 | h27
                                        · exact e44 (h12.trans h27.symm)
                                        · skip
                                          rcases hfin (col 29) with h29 | h29 | h29
                                          · exact e11 (h2.trans h29.symm)
                                          · exact e69 (h27.trans h29.symm)
                                          · exact e62 (h19.trans h29.symm)
                                        · exact e23 (h7.trans h27.symm)
                                      · exact e42 (h12.trans h22.symm)
                                      · exact e41 (h12.trans h19.symm)
                                  · exact e63 (h20.trans h22.symm)
                                  · exact e64 (h20.trans h36.symm)
                              · skip
                                rcases hfin (col 14) with h14 | h14 | h14
                                · exact e48 (h14.trans h16.symm)
                                · exact e38 (h11.trans h14.symm)
                                · skip
                                  rcases hfin (col 20) with h20 | h20 | h20
                                  · skip
                                    rcases hfin (col 19) with h19 | h19 | h19
                                    · exact e61 (h19.trans h20.symm)
                                    · exact e1 (h0.trans h19.symm)
                                    · skip
                                      rcases hfin (col 12) with h12 | h12 | h12
                                      · skip
                                        rcases hfin (col 27) with h27 | h27 | h27
                                        · exact e44 (h12.trans h27.symm)
                                        · skip
                                          rcases hfin (col 29) with h29 | h29 | h29
                                          · exact e11 (h2.trans h29.symm)
                                          · exact e69 (h27.trans h29.symm)
                                          · exact e62 (h19.trans h29.symm)
                                        · exact e23 (h7.trans h27.symm)
                                      · exact e42 (h12.trans h22.symm)
                                      · exact e41 (h12.trans h19.symm)
                                  · exact e63 (h20.trans h22.symm)
                                  · exact e49 (h14.trans h20.symm)
                              · exact e29 (h9.trans h11.symm)
                            · exact e34 (h10.trans h26.symm)
                          · exact e33 (h10.trans h25.symm)
                      · exact e31 (h9.trans h24.symm)
                  · exact e24 (h7.trans h28.symm)
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · skip
                    rcases hfin (col 25) with h25 | h25 | h25
                    · exact e54 (h16.trans h25.symm)
                    · exact e26 (h8.trans h25.symm)
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · exact e36 (h10.trans h28.symm)
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · exact e44 (h12.trans h27.symm)
                          · exact e42 (h12.trans h22.symm)
                          · skip
                            rcases hfin (col 26) with h26 | h26 | h26
                            · exact e55 (h16.trans h26.symm)
                            · exact e34 (h10.trans h26.symm)
                            · exact e43 (h12.trans h26.symm)
                        · exact e35 (h10.trans h27.symm)
                        · exact e23 (h7.trans h27.symm)
                      · exact e33 (h10.trans h25.symm)
                  · exact e27 (h8.trans h28.symm)
                  · exact e24 (h7.trans h28.symm)
                · skip
                  rcases hfin (col 25) with h25 | h25 | h25
                  · exact e54 (h16.trans h25.symm)
                  · skip
                    rcases hfin (col 34) with h34 | h34 | h34
                    · exact e59 (h16.trans h34.symm)
                    · skip
                      rcases hfin (col 9) with h9 | h9 | h9
                      · skip
                        rcases hfin (col 24) with h24 | h24 | h24
                        · exact e31 (h9.trans h24.symm)
                        · skip
                          rcases hfin (col 10) with h10 | h10 | h10
                          · skip
                            rcases hfin (col 27) with h27 | h27 | h27
                            · exact e35 (h10.trans h27.symm)
                            · skip
                              rcases hfin (col 28) with h28 | h28 | h28
                              · exact e36 (h10.trans h28.symm)
                              · skip
                                rcases hfin (col 29) with h29 | h29 | h29
                                · exact e11 (h2.trans h29.symm)
                                · exact e69 (h27.trans h29.symm)
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · exact e41 (h12.trans h19.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · skip
                                      rcases hfin (col 20) with h20 | h20 | h20
                                      · exact e61 (h19.trans h20.symm)
                                      · exact e63 (h20.trans h22.symm)
                                      · skip
                                        rcases hfin (col 35) with h35 | h35 | h35
                                        · skip
                                          rcases hfin (col 36) with h36 | h36 | h36
                                          · skip
                                            rcases hfin (col 14) with h14 | h14 | h14
                                            · exact e48 (h14.trans h16.symm)
                                            · skip
                                              rcases hfin (col 11) with h11 | h11 | h11
                                              · exact e29 (h9.trans h11.symm)
                                              · exact e38 (h11.trans h14.symm)
                                              · skip
                                                rcases hfin (col 26) with h26 | h26 | h26
                                                · exact e34 (h10.trans h26.symm)
                                                · skip
                                                  rcases hfin (col 33) with h33 | h33 | h33
                                                  · exact e58 (h16.trans h33.symm)
                                                  · skip
                                                    rcases hfin (col 21) with h21 | h21 | h21
                                                    · exact e30 (h9.trans h21.symm)
                                                    · exact e65 (h21.trans h33.symm)
                                                    · skip
                                                      rcases hfin (col 37) with h37 | h37 | h37
                                                      · skip
                                                        rcases hfin (col 15) with h15 | h15 | h15
                                                        · exact e51 (h15.trans h37.symm)
                                                        · skip
                                                          rcases hfin (col 3) with h3 | h3 | h3
                                                          · exact e14 (h3.trans h16.symm)
                                                          · exact e13 (h3.trans h15.symm)
                                                          · exact e15 (h3.trans h21.symm)
                                                        · exact e22 (h7.trans h15.symm)
                                                      · exact e68 (h24.trans h37.symm)
                                                      · exact e66 (h21.trans h37.symm)
                                                  · exact e39 (h11.trans h33.symm)
                                                · exact e43 (h12.trans h26.symm)
                                            · exact e49 (h14.trans h20.symm)
                                          · exact e3 (h0.trans h36.symm)
                                          · exact e64 (h20.trans h36.symm)
                                        · exact e2 (h0.trans h35.symm)
                                        · exact e71 (h29.trans h35.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · exact e62 (h19.trans h29.symm)
                              · exact e24 (h7.trans h28.symm)
                            · exact e23 (h7.trans h27.symm)
                          · exact e33 (h10.trans h25.symm)
                          · skip
                            rcases hfin (col 26) with h26 | h26 | h26
                            · exact e55 (h16.trans h26.symm)
                            · skip
                              rcases hfin (col 11) with h11 | h11 | h11
                              · exact e29 (h9.trans h11.symm)
                              · skip
                                rcases hfin (col 14) with h14 | h14 | h14
                                · exact e48 (h14.trans h16.symm)
                                · exact e38 (h11.trans h14.symm)
                                · skip
                                  rcases hfin (col 20) with h20 | h20 | h20
                                  · skip
                                    rcases hfin (col 19) with h19 | h19 | h19
                                    · exact e61 (h19.trans h20.symm)
                                    · exact e1 (h0.trans h19.symm)
                                    · skip
                                      rcases hfin (col 12) with h12 | h12 | h12
                                      · skip
                                        rcases hfin (col 27) with h27 | h27 | h27
                                        · exact e44 (h12.trans h27.symm)
                                        · skip
                                          rcases hfin (col 29) with h29 | h29 | h29
                                          · exact e11 (h2.trans h29.symm)
                                          · exact e69 (h27.trans h29.symm)
                                          · exact e62 (h19.trans h29.symm)
                                        · exact e23 (h7.trans h27.symm)
                                      · exact e42 (h12.trans h22.symm)
                                      · exact e41 (h12.trans h19.symm)
                                  · exact e63 (h20.trans h22.symm)
                                  · exact e49 (h14.trans h20.symm)
                              · skip
                                rcases hfin (col 36) with h36 | h36 | h36
                                · skip
                                  rcases hfin (col 20) with h20 | h20 | h20
                                  · exact e64 (h20.trans h36.symm)
                                  · exact e63 (h20.trans h22.symm)
                                  · skip
                                    rcases hfin (col 19) with h19 | h19 | h19
                                    · skip
                                      rcases hfin (col 12) with h12 | h12 | h12
                                      · exact e41 (h12.trans h19.symm)
                                      · exact e42 (h12.trans h22.symm)
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · skip
                                          rcases hfin (col 33) with h33 | h33 | h33
                                          · exact e58 (h16.trans h33.symm)
                                          · skip
                                            rcases hfin (col 21) with h21 | h21 | h21
                                            · exact e30 (h9.trans h21.symm)
                                            · exact e65 (h21.trans h33.symm)
                                            · skip
                                              rcases hfin (col 37) with h37 | h37 | h37
                                              · skip
                                                rcases hfin (col 15) with h15 | h15 | h15
                                                · exact e51 (h15.trans h37.symm)
                                                · skip
                                                  rcases hfin (col 3) with h3 | h3 | h3
                                                  · exact e14 (h3.trans h16.symm)
                                                  · exact e13 (h3.trans h15.symm)
                                                  · exact e15 (h3.trans h21.symm)
                                                · exact e22 (h7.trans h15.symm)
                                              · exact e68 (h24.trans h37.symm)
                                              · exact e66 (h21.trans h37.symm)
                                          · exact e39 (h11.trans h33.symm)
                                        · exact e38 (h11.trans h14.symm)
                                    · exact e1 (h0.trans h19.symm)
                                    · exact e61 (h19.trans h20.symm)
                                · exact e3 (h0.trans h36.symm)
                                · exact e40 (h11.trans h36.symm)
                            · exact e34 (h10.trans h26.symm)
                        · exact e25 (h8.trans h24.symm)
                      · exact e19 (h6.trans h9.symm)
                      · skip
                        rcases hfin (col 10) with h10 | h10 | h10
                        · skip
                          rcases hfin (col 27) with h27 | h27 | h27
                          · exact e35 (h10.trans h27.symm)
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · exact e36 (h10.trans h28.symm)
                            · skip
                              rcases hfin (col 29) with h29 | h29 | h29
                              · exact e11 (h2.trans h29.symm)
                              · exact e69 (h27.trans h29.symm)
                              · skip
                                rcases hfin (col 19) with h19 | h19 | h19
                                · skip
                                  rcases hfin (col 12) with h12 | h12 | h12
                                  · exact e41 (h12.trans h19.symm)
                                  · exact e42 (h12.trans h22.symm)
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · exact e61 (h19.trans h20.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · skip
                                      rcases hfin (col 35) with h35 | h35 | h35
                                      · skip
                                        rcases hfin (col 36) with h36 | h36 | h36
                                        · skip
                                          rcases hfin (col 11) with h11 | h11 | h11
                                          · exact e40 (h11.trans h36.symm)
                                          · skip
                                            rcases hfin (col 14) with h14 | h14 | h14
                                            · exact e48 (h14.trans h16.symm)
                                            · exact e38 (h11.trans h14.symm)
                                            · exact e49 (h14.trans h20.symm)
                                          · exact e29 (h9.trans h11.symm)
                                        · exact e3 (h0.trans h36.symm)
                                        · exact e64 (h20.trans h36.symm)
                                      · exact e2 (h0.trans h35.symm)
                                      · exact e71 (h29.trans h35.symm)
                                · exact e1 (h0.trans h19.symm)
                                · exact e62 (h19.trans h29.symm)
                            · exact e24 (h7.trans h28.symm)
                          · exact e23 (h7.trans h27.symm)
                        · exact e33 (h10.trans h25.symm)
                        · skip
                          rcases hfin (col 26) with h26 | h26 | h26
                          · exact e55 (h16.trans h26.symm)
                          · skip
                            rcases hfin (col 11) with h11 | h11 | h11
                            · skip
                              rcases hfin (col 36) with h36 | h36 | h36
                              · exact e40 (h11.trans h36.symm)
                              · exact e3 (h0.trans h36.symm)
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · exact e61 (h19.trans h20.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · skip
                                      rcases hfin (col 27) with h27 | h27 | h27
                                      · exact e44 (h12.trans h27.symm)
                                      · skip
                                        rcases hfin (col 29) with h29 | h29 | h29
                                        · exact e11 (h2.trans h29.symm)
                                        · exact e69 (h27.trans h29.symm)
                                        · exact e62 (h19.trans h29.symm)
                                      · exact e23 (h7.trans h27.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · exact e41 (h12.trans h19.symm)
                                · exact e63 (h20.trans h22.symm)
                                · exact e64 (h20.trans h36.symm)
                            · skip
                              rcases hfin (col 14) with h14 | h14 | h14
                              · exact e48 (h14.trans h16.symm)
                              · exact e38 (h11.trans h14.symm)
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · exact e61 (h19.trans h20.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · skip
                                      rcases hfin (col 27) with h27 | h27 | h27
                                      · exact e44 (h12.trans h27.symm)
                                      · skip
                                        rcases hfin (col 29) with h29 | h29 | h29
                                        · exact e11 (h2.trans h29.symm)
                                        · exact e69 (h27.trans h29.symm)
                                        · exact e62 (h19.trans h29.symm)
                                      · exact e23 (h7.trans h27.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · exact e41 (h12.trans h19.symm)
                                · exact e63 (h20.trans h22.symm)
                                · exact e49 (h14.trans h20.symm)
                            · exact e29 (h9.trans h11.symm)
                          · exact e34 (h10.trans h26.symm)
                    · exact e28 (h8.trans h34.symm)
                  · exact e26 (h8.trans h25.symm)
            · exact e16 (h4.trans h6.symm)
          · exact e17 (h4.trans h30.symm)
        · exact e4 (h1.trans h4.symm)
    · skip
      rcases hfin (col 23) with h23 | h23 | h23
      · exact e53 (h16.trans h23.symm)
      · exact e10 (h2.trans h23.symm)
      · skip
        rcases hfin (col 35) with h35 | h35 | h35
        · skip
          rcases hfin (col 29) with h29 | h29 | h29
          · exact e71 (h29.trans h35.symm)
          · exact e11 (h2.trans h29.symm)
          · skip
            rcases hfin (col 19) with h19 | h19 | h19
            · skip
              rcases hfin (col 12) with h12 | h12 | h12
              · exact e41 (h12.trans h19.symm)
              · exact e42 (h12.trans h22.symm)
              · skip
                rcases hfin (col 20) with h20 | h20 | h20
                · exact e61 (h19.trans h20.symm)
                · exact e63 (h20.trans h22.symm)
                · skip
                  rcases hfin (col 36) with h36 | h36 | h36
                  · skip
                    rcases hfin (col 14) with h14 | h14 | h14
                    · exact e48 (h14.trans h16.symm)
                    · skip
                      rcases hfin (col 11) with h11 | h11 | h11
                      · exact e40 (h11.trans h36.symm)
                      · exact e38 (h11.trans h14.symm)
                      · skip
                        rcases hfin (col 26) with h26 | h26 | h26
                        · exact e55 (h16.trans h26.symm)
                        · skip
                          rcases hfin (col 31) with h31 | h31 | h31
                          · exact e57 (h16.trans h31.symm)
                          · exact e12 (h2.trans h31.symm)
                          · skip
                            rcases hfin (col 33) with h33 | h33 | h33
                            · exact e58 (h16.trans h33.symm)
                            · skip
                              rcases hfin (col 4) with h4 | h4 | h4
                              · skip
                                rcases hfin (col 6) with h6 | h6 | h6
                                · exact e16 (h4.trans h6.symm)
                                · skip
                                  rcases hfin (col 9) with h9 | h9 | h9
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · exact e30 (h9.trans h21.symm)
                                    · exact e65 (h21.trans h33.symm)
                                    · skip
                                      rcases hfin (col 3) with h3 | h3 | h3
                                      · exact e14 (h3.trans h16.symm)
                                      · skip
                                        rcases hfin (col 15) with h15 | h15 | h15
                                        · skip
                                          rcases hfin (col 7) with h7 | h7 | h7
                                          · exact e22 (h7.trans h15.symm)
                                          · exact e9 (h2.trans h7.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · exact e51 (h15.trans h37.symm)
                                            · skip
                                              rcases hfin (col 24) with h24 | h24 | h24
                                              · exact e31 (h9.trans h24.symm)
                                              · exact e68 (h24.trans h37.symm)
                                              · skip
                                                rcases hfin (col 13) with h13 | h13 | h13
                                                · skip
                                                  rcases hfin (col 28) with h28 | h28 | h28
                                                  · skip
                                                    rcases hfin (col 8) with h8 | h8 | h8
                                                    · exact e27 (h8.trans h28.symm)
                                                    · skip
                                                      rcases hfin (col 10) with h10 | h10 | h10
                                                      · exact e36 (h10.trans h28.symm)
                                                      · exact e34 (h10.trans h26.symm)
                                                      · skip
                                                        rcases hfin (col 25) with h25 | h25 | h25
                                                        · exact e54 (h16.trans h25.symm)
                                                        · exact e26 (h8.trans h25.symm)
                                                        · exact e33 (h10.trans h25.symm)
                                                    · exact e25 (h8.trans h24.symm)
                                                  · exact e70 (h28.trans h37.symm)
                                                  · exact e24 (h7.trans h28.symm)
                                                · exact e20 (h6.trans h13.symm)
                                                · exact e45 (h13.trans h24.symm)
                                            · exact e66 (h21.trans h37.symm)
                                        · exact e13 (h3.trans h15.symm)
                                        · exact e50 (h15.trans h31.symm)
                                      · exact e15 (h3.trans h21.symm)
                                  · exact e19 (h6.trans h9.symm)
                                  · exact e29 (h9.trans h11.symm)
                                · skip
                                  rcases hfin (col 7) with h7 | h7 | h7
                                  · skip
                                    rcases hfin (col 15) with h15 | h15 | h15
                                    · exact e22 (h7.trans h15.symm)
                                    · skip
                                      rcases hfin (col 27) with h27 | h27 | h27
                                      · exact e23 (h7.trans h27.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e13 (h3.trans h15.symm)
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · skip
                                            rcases hfin (col 9) with h9 | h9 | h9
                                            · exact e30 (h9.trans h21.symm)
                                            · skip
                                              rcases hfin (col 37) with h37 | h37 | h37
                                              · exact e66 (h21.trans h37.symm)
                                              · exact e51 (h15.trans h37.symm)
                                              · skip
                                                rcases hfin (col 24) with h24 | h24 | h24
                                                · skip
                                                  rcases hfin (col 13) with h13 | h13 | h13
                                                  · exact e45 (h13.trans h24.symm)
                                                  · skip
                                                    rcases hfin (col 28) with h28 | h28 | h28
                                                    · exact e24 (h7.trans h28.symm)
                                                    · skip
                                                      rcases hfin (col 8) with h8 | h8 | h8
                                                      · exact e25 (h8.trans h24.symm)
                                                      · exact e27 (h8.trans h28.symm)
                                                      · skip
                                                        rcases hfin (col 34) with h34 | h34 | h34
                                                        · exact e59 (h16.trans h34.symm)
                                                        · exact e47 (h13.trans h34.symm)
                                                        · exact e28 (h8.trans h34.symm)
                                                    · exact e70 (h28.trans h37.symm)
                                                  · exact e20 (h6.trans h13.symm)
                                                · exact e31 (h9.trans h24.symm)
                                                · exact e68 (h24.trans h37.symm)
                                            · exact e19 (h6.trans h9.symm)
                                          · exact e65 (h21.trans h33.symm)
                                          · exact e15 (h3.trans h21.symm)
                                      · exact e44 (h12.trans h27.symm)
                                    · exact e50 (h15.trans h31.symm)
                                  · exact e9 (h2.trans h7.symm)
                                  · skip
                                    rcases hfin (col 8) with h8 | h8 | h8
                                    · skip
                                      rcases hfin (col 28) with h28 | h28 | h28
                                      · exact e27 (h8.trans h28.symm)
                                      · skip
                                        rcases hfin (col 9) with h9 | h9 | h9
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e30 (h9.trans h21.symm)
                                          · exact e65 (h21.trans h33.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · skip
                                              rcases hfin (col 15) with h15 | h15 | h15
                                              · exact e51 (h15.trans h37.symm)
                                              · skip
                                                rcases hfin (col 3) with h3 | h3 | h3
                                                · exact e14 (h3.trans h16.symm)
                                                · exact e13 (h3.trans h15.symm)
                                                · exact e15 (h3.trans h21.symm)
                                              · exact e22 (h7.trans h15.symm)
                                            · exact e70 (h28.trans h37.symm)
                                            · exact e66 (h21.trans h37.symm)
                                        · skip
                                          rcases hfin (col 24) with h24 | h24 | h24
                                          · exact e25 (h8.trans h24.symm)
                                          · exact e31 (h9.trans h24.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · skip
                                              rcases hfin (col 15) with h15 | h15 | h15
                                              · exact e51 (h15.trans h37.symm)
                                              · skip
                                                rcases hfin (col 21) with h21 | h21 | h21
                                                · exact e66 (h21.trans h37.symm)
                                                · exact e30 (h9.trans h21.symm)
                                                · skip
                                                  rcases hfin (col 3) with h3 | h3 | h3
                                                  · exact e14 (h3.trans h16.symm)
                                                  · exact e13 (h3.trans h15.symm)
                                                  · exact e15 (h3.trans h21.symm)
                                              · exact e22 (h7.trans h15.symm)
                                            · exact e70 (h28.trans h37.symm)
                                            · exact e68 (h24.trans h37.symm)
                                        · exact e19 (h6.trans h9.symm)
                                      · exact e24 (h7.trans h28.symm)
                                    · skip
                                      rcases hfin (col 28) with h28 | h28 | h28
                                      · skip
                                        rcases hfin (col 10) with h10 | h10 | h10
                                        · exact e36 (h10.trans h28.symm)
                                        · exact e34 (h10.trans h26.symm)
                                        · skip
                                          rcases hfin (col 25) with h25 | h25 | h25
                                          · exact e54 (h16.trans h25.symm)
                                          · exact e26 (h8.trans h25.symm)
                                          · exact e33 (h10.trans h25.symm)
                                      · exact e27 (h8.trans h28.symm)
                                      · exact e24 (h7.trans h28.symm)
                                    · skip
                                      rcases hfin (col 25) with h25 | h25 | h25
                                      · exact e54 (h16.trans h25.symm)
                                      · skip
                                        rcases hfin (col 34) with h34 | h34 | h34
                                        · exact e59 (h16.trans h34.symm)
                                        · skip
                                          rcases hfin (col 13) with h13 | h13 | h13
                                          · skip
                                            rcases hfin (col 24) with h24 | h24 | h24
                                            · exact e45 (h13.trans h24.symm)
                                            · skip
                                              rcases hfin (col 9) with h9 | h9 | h9
                                              · skip
                                                rcases hfin (col 21) with h21 | h21 | h21
                                                · exact e30 (h9.trans h21.symm)
                                                · exact e65 (h21.trans h33.symm)
                                                · skip
                                                  rcases hfin (col 37) with h37 | h37 | h37
                                                  · skip
                                                    rcases hfin (col 15) with h15 | h15 | h15
                                                    · exact e51 (h15.trans h37.symm)
                                                    · skip
                                                      rcases hfin (col 3) with h3 | h3 | h3
                                                      · exact e14 (h3.trans h16.symm)
                                                      · exact e13 (h3.trans h15.symm)
                                                      · exact e15 (h3.trans h21.symm)
                                                    · exact e22 (h7.trans h15.symm)
                                                  · exact e68 (h24.trans h37.symm)
                                                  · exact e66 (h21.trans h37.symm)
                                              · exact e31 (h9.trans h24.symm)
                                              · exact e19 (h6.trans h9.symm)
                                            · exact e25 (h8.trans h24.symm)
                                          · exact e47 (h13.trans h34.symm)
                                          · exact e20 (h6.trans h13.symm)
                                        · exact e28 (h8.trans h34.symm)
                                      · exact e26 (h8.trans h25.symm)
                              · exact e0 (h0.trans h4.symm)
                              · skip
                                rcases hfin (col 6) with h6 | h6 | h6
                                · exact e21 (h6.trans h36.symm)
                                · skip
                                  rcases hfin (col 9) with h9 | h9 | h9
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · exact e30 (h9.trans h21.symm)
                                    · exact e65 (h21.trans h33.symm)
                                    · skip
                                      rcases hfin (col 1) with h1 | h1 | h1
                                      · exact e6 (h1.trans h16.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · skip
                                            rcases hfin (col 7) with h7 | h7 | h7
                                            · exact e22 (h7.trans h15.symm)
                                            · exact e9 (h2.trans h7.symm)
                                            · skip
                                              rcases hfin (col 37) with h37 | h37 | h37
                                              · exact e51 (h15.trans h37.symm)
                                              · skip
                                                rcases hfin (col 24) with h24 | h24 | h24
                                                · exact e31 (h9.trans h24.symm)
                                                · exact e68 (h24.trans h37.symm)
                                                · skip
                                                  rcases hfin (col 13) with h13 | h13 | h13
                                                  · skip
                                                    rcases hfin (col 28) with h28 | h28 | h28
                                                    · skip
                                                      rcases hfin (col 8) with h8 | h8 | h8
                                                      · exact e27 (h8.trans h28.symm)
                                                      · skip
                                                        rcases hfin (col 10) with h10 | h10 | h10
                                                        · exact e36 (h10.trans h28.symm)
                                                        · exact e34 (h10.trans h26.symm)
                                                        · skip
                                                          rcases hfin (col 25) with h25 | h25 | h25
                                                          · exact e54 (h16.trans h25.symm)
                                                          · exact e26 (h8.trans h25.symm)
                                                          · exact e33 (h10.trans h25.symm)
                                                      · exact e25 (h8.trans h24.symm)
                                                    · exact e70 (h28.trans h37.symm)
                                                    · exact e24 (h7.trans h28.symm)
                                                  · exact e20 (h6.trans h13.symm)
                                                  · exact e45 (h13.trans h24.symm)
                                              · exact e66 (h21.trans h37.symm)
                                          · exact e13 (h3.trans h15.symm)
                                          · exact e50 (h15.trans h31.symm)
                                        · exact e15 (h3.trans h21.symm)
                                      · exact e4 (h1.trans h4.symm)
                                  · exact e19 (h6.trans h9.symm)
                                  · exact e29 (h9.trans h11.symm)
                                · exact e16 (h4.trans h6.symm)
                            · exact e39 (h11.trans h33.symm)
                        · exact e43 (h12.trans h26.symm)
                    · exact e49 (h14.trans h20.symm)
                  · exact e3 (h0.trans h36.symm)
                  · exact e64 (h20.trans h36.symm)
            · exact e1 (h0.trans h19.symm)
            · exact e62 (h19.trans h29.symm)
        · exact e2 (h0.trans h35.symm)
        · exact e67 (h23.trans h35.symm)
    · skip
      rcases hfin (col 23) with h23 | h23 | h23
      · exact e53 (h16.trans h23.symm)
      · skip
        rcases hfin (col 31) with h31 | h31 | h31
        · exact e57 (h16.trans h31.symm)
        · skip
          rcases hfin (col 4) with h4 | h4 | h4
          · skip
            rcases hfin (col 6) with h6 | h6 | h6
            · exact e16 (h4.trans h6.symm)
            · skip
              rcases hfin (col 7) with h7 | h7 | h7
              · skip
                rcases hfin (col 15) with h15 | h15 | h15
                · exact e22 (h7.trans h15.symm)
                · exact e50 (h15.trans h31.symm)
                · skip
                  rcases hfin (col 3) with h3 | h3 | h3
                  · exact e14 (h3.trans h16.symm)
                  · skip
                    rcases hfin (col 8) with h8 | h8 | h8
                    · skip
                      rcases hfin (col 9) with h9 | h9 | h9
                      · skip
                        rcases hfin (col 21) with h21 | h21 | h21
                        · exact e30 (h9.trans h21.symm)
                        · exact e15 (h3.trans h21.symm)
                        · skip
                          rcases hfin (col 33) with h33 | h33 | h33
                          · exact e58 (h16.trans h33.symm)
                          · skip
                            rcases hfin (col 11) with h11 | h11 | h11
                            · exact e29 (h9.trans h11.symm)
                            · exact e39 (h11.trans h33.symm)
                            · skip
                              rcases hfin (col 36) with h36 | h36 | h36
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · exact e64 (h20.trans h36.symm)
                                · exact e63 (h20.trans h22.symm)
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · exact e41 (h12.trans h19.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · skip
                                      rcases hfin (col 27) with h27 | h27 | h27
                                      · exact e23 (h7.trans h27.symm)
                                      · skip
                                        rcases hfin (col 29) with h29 | h29 | h29
                                        · exact e62 (h19.trans h29.symm)
                                        · exact e69 (h27.trans h29.symm)
                                        · exact e11 (h2.trans h29.symm)
                                      · exact e44 (h12.trans h27.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · exact e61 (h19.trans h20.symm)
                              · exact e3 (h0.trans h36.symm)
                              · exact e40 (h11.trans h36.symm)
                          · exact e65 (h21.trans h33.symm)
                      · exact e19 (h6.trans h9.symm)
                      · skip
                        rcases hfin (col 21) with h21 | h21 | h21
                        · skip
                          rcases hfin (col 24) with h24 | h24 | h24
                          · exact e25 (h8.trans h24.symm)
                          · skip
                            rcases hfin (col 37) with h37 | h37 | h37
                            · exact e66 (h21.trans h37.symm)
                            · exact e68 (h24.trans h37.symm)
                            · exact e51 (h15.trans h37.symm)
                          · exact e31 (h9.trans h24.symm)
                        · exact e15 (h3.trans h21.symm)
                        · exact e30 (h9.trans h21.symm)
                    · skip
                      rcases hfin (col 28) with h28 | h28 | h28
                      · exact e24 (h7.trans h28.symm)
                      · exact e27 (h8.trans h28.symm)
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e54 (h16.trans h25.symm)
                        · exact e26 (h8.trans h25.symm)
                        · skip
                          rcases hfin (col 34) with h34 | h34 | h34
                          · exact e59 (h16.trans h34.symm)
                          · exact e28 (h8.trans h34.symm)
                          · skip
                            rcases hfin (col 13) with h13 | h13 | h13
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e45 (h13.trans h24.symm)
                              · exact e25 (h8.trans h24.symm)
                              · skip
                                rcases hfin (col 9) with h9 | h9 | h9
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · exact e30 (h9.trans h21.symm)
                                  · exact e15 (h3.trans h21.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e29 (h9.trans h11.symm)
                                      · exact e39 (h11.trans h33.symm)
                                      · skip
                                        rcases hfin (col 36) with h36 | h36 | h36
                                        · skip
                                          rcases hfin (col 20) with h20 | h20 | h20
                                          · exact e64 (h20.trans h36.symm)
                                          · exact e63 (h20.trans h22.symm)
                                          · skip
                                            rcases hfin (col 19) with h19 | h19 | h19
                                            · skip
                                              rcases hfin (col 12) with h12 | h12 | h12
                                              · exact e41 (h12.trans h19.symm)
                                              · exact e42 (h12.trans h22.symm)
                                              · skip
                                                rcases hfin (col 27) with h27 | h27 | h27
                                                · exact e23 (h7.trans h27.symm)
                                                · skip
                                                  rcases hfin (col 29) with h29 | h29 | h29
                                                  · exact e62 (h19.trans h29.symm)
                                                  · exact e69 (h27.trans h29.symm)
                                                  · exact e11 (h2.trans h29.symm)
                                                · exact e44 (h12.trans h27.symm)
                                            · exact e1 (h0.trans h19.symm)
                                            · exact e61 (h19.trans h20.symm)
                                        · exact e3 (h0.trans h36.symm)
                                        · exact e40 (h11.trans h36.symm)
                                    · exact e65 (h21.trans h33.symm)
                                · exact e19 (h6.trans h9.symm)
                                · exact e31 (h9.trans h24.symm)
                            · exact e20 (h6.trans h13.symm)
                            · exact e47 (h13.trans h34.symm)
                    · skip
                      rcases hfin (col 28) with h28 | h28 | h28
                      · exact e24 (h7.trans h28.symm)
                      · skip
                        rcases hfin (col 37) with h37 | h37 | h37
                        · skip
                          rcases hfin (col 21) with h21 | h21 | h21
                          · exact e66 (h21.trans h37.symm)
                          · exact e15 (h3.trans h21.symm)
                          · skip
                            rcases hfin (col 9) with h9 | h9 | h9
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e31 (h9.trans h24.symm)
                              · skip
                                rcases hfin (col 25) with h25 | h25 | h25
                                · exact e54 (h16.trans h25.symm)
                                · skip
                                  rcases hfin (col 33) with h33 | h33 | h33
                                  · exact e58 (h16.trans h33.symm)
                                  · skip
                                    rcases hfin (col 11) with h11 | h11 | h11
                                    · exact e29 (h9.trans h11.symm)
                                    · exact e39 (h11.trans h33.symm)
                                    · skip
                                      rcases hfin (col 36) with h36 | h36 | h36
                                      · skip
                                        rcases hfin (col 20) with h20 | h20 | h20
                                        · exact e64 (h20.trans h36.symm)
                                        · exact e63 (h20.trans h22.symm)
                                        · skip
                                          rcases hfin (col 19) with h19 | h19 | h19
                                          · skip
                                            rcases hfin (col 12) with h12 | h12 | h12
                                            · exact e41 (h12.trans h19.symm)
                                            · exact e42 (h12.trans h22.symm)
                                            · skip
                                              rcases hfin (col 27) with h27 | h27 | h27
                                              · exact e23 (h7.trans h27.symm)
                                              · skip
                                                rcases hfin (col 29) with h29 | h29 | h29
                                                · exact e62 (h19.trans h29.symm)
                                                · exact e69 (h27.trans h29.symm)
                                                · exact e11 (h2.trans h29.symm)
                                              · exact e44 (h12.trans h27.symm)
                                          · exact e1 (h0.trans h19.symm)
                                          · exact e61 (h19.trans h20.symm)
                                      · exact e3 (h0.trans h36.symm)
                                      · exact e40 (h11.trans h36.symm)
                                  · exact e65 (h21.trans h33.symm)
                                · exact e26 (h8.trans h25.symm)
                              · exact e25 (h8.trans h24.symm)
                            · exact e19 (h6.trans h9.symm)
                            · exact e30 (h9.trans h21.symm)
                        · exact e70 (h28.trans h37.symm)
                        · exact e51 (h15.trans h37.symm)
                      · exact e27 (h8.trans h28.symm)
                  · exact e13 (h3.trans h15.symm)
              · skip
                rcases hfin (col 8) with h8 | h8 | h8
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · exact e27 (h8.trans h28.symm)
                  · exact e24 (h7.trans h28.symm)
                  · skip
                    rcases hfin (col 9) with h9 | h9 | h9
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · exact e35 (h10.trans h27.symm)
                        · exact e23 (h7.trans h27.symm)
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · skip
                            rcases hfin (col 19) with h19 | h19 | h19
                            · exact e41 (h12.trans h19.symm)
                            · exact e1 (h0.trans h19.symm)
                            · skip
                              rcases hfin (col 20) with h20 | h20 | h20
                              · skip
                                rcases hfin (col 36) with h36 | h36 | h36
                                · exact e64 (h20.trans h36.symm)
                                · exact e3 (h0.trans h36.symm)
                                · skip
                                  rcases hfin (col 11) with h11 | h11 | h11
                                  · exact e29 (h9.trans h11.symm)
                                  · skip
                                    rcases hfin (col 14) with h14 | h14 | h14
                                    · exact e48 (h14.trans h16.symm)
                                    · exact e38 (h11.trans h14.symm)
                                    · skip
                                      rcases hfin (col 33) with h33 | h33 | h33
                                      · exact e58 (h16.trans h33.symm)
                                      · exact e39 (h11.trans h33.symm)
                                      · skip
                                        rcases hfin (col 21) with h21 | h21 | h21
                                        · exact e30 (h9.trans h21.symm)
                                        · skip
                                          rcases hfin (col 37) with h37 | h37 | h37
                                          · skip
                                            rcases hfin (col 15) with h15 | h15 | h15
                                            · exact e51 (h15.trans h37.symm)
                                            · exact e22 (h7.trans h15.symm)
                                            · skip
                                              rcases hfin (col 3) with h3 | h3 | h3
                                              · exact e14 (h3.trans h16.symm)
                                              · exact e15 (h3.trans h21.symm)
                                              · exact e13 (h3.trans h15.symm)
                                          · exact e66 (h21.trans h37.symm)
                                          · exact e70 (h28.trans h37.symm)
                                        · exact e65 (h21.trans h33.symm)
                                  · exact e40 (h11.trans h36.symm)
                              · exact e63 (h20.trans h22.symm)
                              · exact e61 (h19.trans h20.symm)
                          · exact e42 (h12.trans h22.symm)
                          · exact e44 (h12.trans h27.symm)
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e26 (h8.trans h25.symm)
                        · exact e33 (h10.trans h25.symm)
                        · skip
                          rcases hfin (col 26) with h26 | h26 | h26
                          · exact e55 (h16.trans h26.symm)
                          · exact e34 (h10.trans h26.symm)
                          · skip
                            rcases hfin (col 12) with h12 | h12 | h12
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e41 (h12.trans h19.symm)
                              · exact e1 (h0.trans h19.symm)
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e44 (h12.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                  · skip
                                    rcases hfin (col 36) with h36 | h36 | h36
                                    · exact e64 (h20.trans h36.symm)
                                    · exact e3 (h0.trans h36.symm)
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e29 (h9.trans h11.symm)
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · exact e38 (h11.trans h14.symm)
                                        · skip
                                          rcases hfin (col 33) with h33 | h33 | h33
                                          · exact e58 (h16.trans h33.symm)
                                          · exact e39 (h11.trans h33.symm)
                                          · skip
                                            rcases hfin (col 21) with h21 | h21 | h21
                                            · exact e30 (h9.trans h21.symm)
                                            · skip
                                              rcases hfin (col 37) with h37 | h37 | h37
                                              · skip
                                                rcases hfin (col 15) with h15 | h15 | h15
                                                · exact e51 (h15.trans h37.symm)
                                                · exact e22 (h7.trans h15.symm)
                                                · skip
                                                  rcases hfin (col 3) with h3 | h3 | h3
                                                  · exact e14 (h3.trans h16.symm)
                                                  · exact e15 (h3.trans h21.symm)
                                                  · exact e13 (h3.trans h15.symm)
                                              · exact e66 (h21.trans h37.symm)
                                              · exact e70 (h28.trans h37.symm)
                                            · exact e65 (h21.trans h33.symm)
                                      · exact e40 (h11.trans h36.symm)
                                · exact e63 (h20.trans h22.symm)
                                · exact e61 (h19.trans h20.symm)
                            · exact e42 (h12.trans h22.symm)
                            · exact e43 (h12.trans h26.symm)
                      · exact e36 (h10.trans h28.symm)
                    · exact e19 (h6.trans h9.symm)
                    · skip
                      rcases hfin (col 24) with h24 | h24 | h24
                      · exact e25 (h8.trans h24.symm)
                      · skip
                        rcases hfin (col 37) with h37 | h37 | h37
                        · skip
                          rcases hfin (col 15) with h15 | h15 | h15
                          · exact e51 (h15.trans h37.symm)
                          · exact e22 (h7.trans h15.symm)
                          · skip
                            rcases hfin (col 21) with h21 | h21 | h21
                            · exact e66 (h21.trans h37.symm)
                            · skip
                              rcases hfin (col 3) with h3 | h3 | h3
                              · exact e14 (h3.trans h16.symm)
                              · exact e15 (h3.trans h21.symm)
                              · exact e13 (h3.trans h15.symm)
                            · exact e30 (h9.trans h21.symm)
                        · exact e68 (h24.trans h37.symm)
                        · exact e70 (h28.trans h37.symm)
                      · exact e31 (h9.trans h24.symm)
                · skip
                  rcases hfin (col 25) with h25 | h25 | h25
                  · exact e54 (h16.trans h25.symm)
                  · exact e26 (h8.trans h25.symm)
                  · skip
                    rcases hfin (col 34) with h34 | h34 | h34
                    · exact e59 (h16.trans h34.symm)
                    · exact e28 (h8.trans h34.symm)
                    · skip
                      rcases hfin (col 13) with h13 | h13 | h13
                      · skip
                        rcases hfin (col 24) with h24 | h24 | h24
                        · exact e45 (h13.trans h24.symm)
                        · exact e25 (h8.trans h24.symm)
                        · skip
                          rcases hfin (col 9) with h9 | h9 | h9
                          · skip
                            rcases hfin (col 10) with h10 | h10 | h10
                            · skip
                              rcases hfin (col 27) with h27 | h27 | h27
                              · exact e35 (h10.trans h27.symm)
                              · exact e23 (h7.trans h27.symm)
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · exact e41 (h12.trans h19.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · skip
                                      rcases hfin (col 28) with h28 | h28 | h28
                                      · exact e36 (h10.trans h28.symm)
                                      · exact e24 (h7.trans h28.symm)
                                      · skip
                                        rcases hfin (col 36) with h36 | h36 | h36
                                        · exact e64 (h20.trans h36.symm)
                                        · exact e3 (h0.trans h36.symm)
                                        · skip
                                          rcases hfin (col 11) with h11 | h11 | h11
                                          · exact e29 (h9.trans h11.symm)
                                          · skip
                                            rcases hfin (col 14) with h14 | h14 | h14
                                            · exact e48 (h14.trans h16.symm)
                                            · exact e38 (h11.trans h14.symm)
                                            · skip
                                              rcases hfin (col 33) with h33 | h33 | h33
                                              · exact e58 (h16.trans h33.symm)
                                              · exact e39 (h11.trans h33.symm)
                                              · skip
                                                rcases hfin (col 21) with h21 | h21 | h21
                                                · exact e30 (h9.trans h21.symm)
                                                · skip
                                                  rcases hfin (col 37) with h37 | h37 | h37
                                                  · skip
                                                    rcases hfin (col 15) with h15 | h15 | h15
                                                    · exact e51 (h15.trans h37.symm)
                                                    · exact e22 (h7.trans h15.symm)
                                                    · skip
                                                      rcases hfin (col 3) with h3 | h3 | h3
                                                      · exact e14 (h3.trans h16.symm)
                                                      · exact e15 (h3.trans h21.symm)
                                                      · exact e13 (h3.trans h15.symm)
                                                  · exact e66 (h21.trans h37.symm)
                                                  · exact e68 (h24.trans h37.symm)
                                                · exact e65 (h21.trans h33.symm)
                                          · exact e40 (h11.trans h36.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · exact e61 (h19.trans h20.symm)
                                · exact e42 (h12.trans h22.symm)
                                · exact e44 (h12.trans h27.symm)
                            · skip
                              rcases hfin (col 26) with h26 | h26 | h26
                              · exact e55 (h16.trans h26.symm)
                              · exact e34 (h10.trans h26.symm)
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · exact e41 (h12.trans h19.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · skip
                                      rcases hfin (col 27) with h27 | h27 | h27
                                      · exact e44 (h12.trans h27.symm)
                                      · exact e23 (h7.trans h27.symm)
                                      · skip
                                        rcases hfin (col 36) with h36 | h36 | h36
                                        · exact e64 (h20.trans h36.symm)
                                        · exact e3 (h0.trans h36.symm)
                                        · skip
                                          rcases hfin (col 11) with h11 | h11 | h11
                                          · exact e29 (h9.trans h11.symm)
                                          · skip
                                            rcases hfin (col 14) with h14 | h14 | h14
                                            · exact e48 (h14.trans h16.symm)
                                            · exact e38 (h11.trans h14.symm)
                                            · skip
                                              rcases hfin (col 33) with h33 | h33 | h33
                                              · exact e58 (h16.trans h33.symm)
                                              · exact e39 (h11.trans h33.symm)
                                              · skip
                                                rcases hfin (col 21) with h21 | h21 | h21
                                                · exact e30 (h9.trans h21.symm)
                                                · skip
                                                  rcases hfin (col 37) with h37 | h37 | h37
                                                  · skip
                                                    rcases hfin (col 15) with h15 | h15 | h15
                                                    · exact e51 (h15.trans h37.symm)
                                                    · exact e22 (h7.trans h15.symm)
                                                    · skip
                                                      rcases hfin (col 3) with h3 | h3 | h3
                                                      · exact e14 (h3.trans h16.symm)
                                                      · exact e15 (h3.trans h21.symm)
                                                      · exact e13 (h3.trans h15.symm)
                                                  · exact e66 (h21.trans h37.symm)
                                                  · exact e68 (h24.trans h37.symm)
                                                · exact e65 (h21.trans h33.symm)
                                          · exact e40 (h11.trans h36.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · exact e61 (h19.trans h20.symm)
                                · exact e42 (h12.trans h22.symm)
                                · exact e43 (h12.trans h26.symm)
                            · exact e33 (h10.trans h25.symm)
                          · exact e19 (h6.trans h9.symm)
                          · exact e31 (h9.trans h24.symm)
                      · exact e20 (h6.trans h13.symm)
                      · exact e47 (h13.trans h34.symm)
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · skip
                    rcases hfin (col 25) with h25 | h25 | h25
                    · exact e54 (h16.trans h25.symm)
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · exact e36 (h10.trans h28.symm)
                      · exact e33 (h10.trans h25.symm)
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · exact e44 (h12.trans h27.symm)
                          · exact e42 (h12.trans h22.symm)
                          · skip
                            rcases hfin (col 19) with h19 | h19 | h19
                            · skip
                              rcases hfin (col 20) with h20 | h20 | h20
                              · exact e61 (h19.trans h20.symm)
                              · exact e63 (h20.trans h22.symm)
                              · skip
                                rcases hfin (col 29) with h29 | h29 | h29
                                · exact e62 (h19.trans h29.symm)
                                · skip
                                  rcases hfin (col 36) with h36 | h36 | h36
                                  · skip
                                    rcases hfin (col 14) with h14 | h14 | h14
                                    · exact e48 (h14.trans h16.symm)
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e40 (h11.trans h36.symm)
                                      · exact e38 (h11.trans h14.symm)
                                      · skip
                                        rcases hfin (col 9) with h9 | h9 | h9
                                        · skip
                                          rcases hfin (col 24) with h24 | h24 | h24
                                          · exact e31 (h9.trans h24.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · exact e70 (h28.trans h37.symm)
                                            · exact e68 (h24.trans h37.symm)
                                            · skip
                                              rcases hfin (col 15) with h15 | h15 | h15
                                              · skip
                                                rcases hfin (col 21) with h21 | h21 | h21
                                                · exact e30 (h9.trans h21.symm)
                                                · skip
                                                  rcases hfin (col 33) with h33 | h33 | h33
                                                  · exact e58 (h16.trans h33.symm)
                                                  · exact e65 (h21.trans h33.symm)
                                                  · exact e39 (h11.trans h33.symm)
                                                · exact e66 (h21.trans h37.symm)
                                              · exact e22 (h7.trans h15.symm)
                                              · exact e51 (h15.trans h37.symm)
                                          · exact e25 (h8.trans h24.symm)
                                        · exact e19 (h6.trans h9.symm)
                                        · exact e29 (h9.trans h11.symm)
                                    · exact e49 (h14.trans h20.symm)
                                  · exact e3 (h0.trans h36.symm)
                                  · exact e64 (h20.trans h36.symm)
                                · exact e11 (h2.trans h29.symm)
                            · exact e1 (h0.trans h19.symm)
                            · exact e41 (h12.trans h19.symm)
                        · exact e23 (h7.trans h27.symm)
                        · exact e35 (h10.trans h27.symm)
                    · exact e26 (h8.trans h25.symm)
                  · exact e24 (h7.trans h28.symm)
                  · exact e27 (h8.trans h28.symm)
              · exact e9 (h2.trans h7.symm)
            · skip
              rcases hfin (col 36) with h36 | h36 | h36
              · skip
                rcases hfin (col 20) with h20 | h20 | h20
                · exact e64 (h20.trans h36.symm)
                · exact e63 (h20.trans h22.symm)
                · skip
                  rcases hfin (col 19) with h19 | h19 | h19
                  · skip
                    rcases hfin (col 12) with h12 | h12 | h12
                    · exact e41 (h12.trans h19.symm)
                    · exact e42 (h12.trans h22.symm)
                    · skip
                      rcases hfin (col 29) with h29 | h29 | h29
                      · exact e62 (h19.trans h29.symm)
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · skip
                          rcases hfin (col 7) with h7 | h7 | h7
                          · exact e23 (h7.trans h27.symm)
                          · skip
                            rcases hfin (col 14) with h14 | h14 | h14
                            · exact e48 (h14.trans h16.symm)
                            · skip
                              rcases hfin (col 11) with h11 | h11 | h11
                              · exact e40 (h11.trans h36.symm)
                              · exact e38 (h11.trans h14.symm)
                              · skip
                                rcases hfin (col 26) with h26 | h26 | h26
                                · exact e55 (h16.trans h26.symm)
                                · skip
                                  rcases hfin (col 10) with h10 | h10 | h10
                                  · exact e35 (h10.trans h27.symm)
                                  · exact e34 (h10.trans h26.symm)
                                  · skip
                                    rcases hfin (col 28) with h28 | h28 | h28
                                    · skip
                                      rcases hfin (col 25) with h25 | h25 | h25
                                      · exact e54 (h16.trans h25.symm)
                                      · skip
                                        rcases hfin (col 8) with h8 | h8 | h8
                                        · exact e27 (h8.trans h28.symm)
                                        · exact e26 (h8.trans h25.symm)
                                        · skip
                                          rcases hfin (col 33) with h33 | h33 | h33
                                          · exact e58 (h16.trans h33.symm)
                                          · skip
                                            rcases hfin (col 34) with h34 | h34 | h34
                                            · exact e59 (h16.trans h34.symm)
                                            · skip
                                              rcases hfin (col 13) with h13 | h13 | h13
                                              · skip
                                                rcases hfin (col 24) with h24 | h24 | h24
                                                · exact e45 (h13.trans h24.symm)
                                                · skip
                                                  rcases hfin (col 9) with h9 | h9 | h9
                                                  · skip
                                                    rcases hfin (col 21) with h21 | h21 | h21
                                                    · exact e30 (h9.trans h21.symm)
                                                    · exact e65 (h21.trans h33.symm)
                                                    · skip
                                                      rcases hfin (col 37) with h37 | h37 | h37
                                                      · exact e70 (h28.trans h37.symm)
                                                      · exact e68 (h24.trans h37.symm)
                                                      · exact e66 (h21.trans h37.symm)
                                                  · exact e31 (h9.trans h24.symm)
                                                  · exact e19 (h6.trans h9.symm)
                                                · exact e25 (h8.trans h24.symm)
                                              · exact e47 (h13.trans h34.symm)
                                              · exact e20 (h6.trans h13.symm)
                                            · exact e28 (h8.trans h34.symm)
                                          · exact e39 (h11.trans h33.symm)
                                      · exact e33 (h10.trans h25.symm)
                                    · exact e24 (h7.trans h28.symm)
                                    · exact e36 (h10.trans h28.symm)
                                · exact e43 (h12.trans h26.symm)
                            · exact e49 (h14.trans h20.symm)
                          · exact e9 (h2.trans h7.symm)
                        · exact e69 (h27.trans h29.symm)
                        · exact e44 (h12.trans h27.symm)
                      · exact e11 (h2.trans h29.symm)
                  · exact e1 (h0.trans h19.symm)
                  · exact e61 (h19.trans h20.symm)
              · exact e3 (h0.trans h36.symm)
              · exact e21 (h6.trans h36.symm)
          · exact e0 (h0.trans h4.symm)
          · skip
            rcases hfin (col 1) with h1 | h1 | h1
            · exact e6 (h1.trans h16.symm)
            · skip
              rcases hfin (col 30) with h30 | h30 | h30
              · exact e56 (h16.trans h30.symm)
              · skip
                rcases hfin (col 6) with h6 | h6 | h6
                · skip
                  rcases hfin (col 13) with h13 | h13 | h13
                  · exact e20 (h6.trans h13.symm)
                  · exact e46 (h13.trans h30.symm)
                  · skip
                    rcases hfin (col 36) with h36 | h36 | h36
                    · exact e21 (h6.trans h36.symm)
                    · exact e3 (h0.trans h36.symm)
                    · skip
                      rcases hfin (col 20) with h20 | h20 | h20
                      · skip
                        rcases hfin (col 19) with h19 | h19 | h19
                        · exact e61 (h19.trans h20.symm)
                        · exact e1 (h0.trans h19.symm)
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · skip
                            rcases hfin (col 34) with h34 | h34 | h34
                            · exact e59 (h16.trans h34.symm)
                            · skip
                              rcases hfin (col 7) with h7 | h7 | h7
                              · skip
                                rcases hfin (col 15) with h15 | h15 | h15
                                · exact e22 (h7.trans h15.symm)
                                · exact e50 (h15.trans h31.symm)
                                · skip
                                  rcases hfin (col 3) with h3 | h3 | h3
                                  · exact e14 (h3.trans h16.symm)
                                  · skip
                                    rcases hfin (col 8) with h8 | h8 | h8
                                    · skip
                                      rcases hfin (col 24) with h24 | h24 | h24
                                      · exact e25 (h8.trans h24.symm)
                                      · skip
                                        rcases hfin (col 9) with h9 | h9 | h9
                                        · exact e19 (h6.trans h9.symm)
                                        · exact e31 (h9.trans h24.symm)
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · exact e66 (h21.trans h37.symm)
                                            · exact e68 (h24.trans h37.symm)
                                            · exact e51 (h15.trans h37.symm)
                                          · exact e15 (h3.trans h21.symm)
                                          · exact e30 (h9.trans h21.symm)
                                      · exact e45 (h13.trans h24.symm)
                                    · exact e28 (h8.trans h34.symm)
                                    · skip
                                      rcases hfin (col 28) with h28 | h28 | h28
                                      · exact e24 (h7.trans h28.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e66 (h21.trans h37.symm)
                                          · exact e15 (h3.trans h21.symm)
                                          · skip
                                            rcases hfin (col 9) with h9 | h9 | h9
                                            · exact e19 (h6.trans h9.symm)
                                            · skip
                                              rcases hfin (col 24) with h24 | h24 | h24
                                              · exact e68 (h24.trans h37.symm)
                                              · exact e31 (h9.trans h24.symm)
                                              · exact e25 (h8.trans h24.symm)
                                            · exact e30 (h9.trans h21.symm)
                                        · exact e70 (h28.trans h37.symm)
                                        · exact e51 (h15.trans h37.symm)
                                      · exact e27 (h8.trans h28.symm)
                                  · exact e13 (h3.trans h15.symm)
                              · skip
                                rcases hfin (col 27) with h27 | h27 | h27
                                · exact e44 (h12.trans h27.symm)
                                · exact e23 (h7.trans h27.symm)
                                · skip
                                  rcases hfin (col 8) with h8 | h8 | h8
                                  · skip
                                    rcases hfin (col 24) with h24 | h24 | h24
                                    · exact e25 (h8.trans h24.symm)
                                    · skip
                                      rcases hfin (col 9) with h9 | h9 | h9
                                      · exact e19 (h6.trans h9.symm)
                                      · exact e31 (h9.trans h24.symm)
                                      · skip
                                        rcases hfin (col 28) with h28 | h28 | h28
                                        · exact e27 (h8.trans h28.symm)
                                        · exact e24 (h7.trans h28.symm)
                                        · skip
                                          rcases hfin (col 37) with h37 | h37 | h37
                                          · skip
                                            rcases hfin (col 15) with h15 | h15 | h15
                                            · exact e51 (h15.trans h37.symm)
                                            · exact e22 (h7.trans h15.symm)
                                            · skip
                                              rcases hfin (col 21) with h21 | h21 | h21
                                              · exact e66 (h21.trans h37.symm)
                                              · skip
                                                rcases hfin (col 3) with h3 | h3 | h3
                                                · exact e14 (h3.trans h16.symm)
                                                · exact e15 (h3.trans h21.symm)
                                                · exact e13 (h3.trans h15.symm)
                                              · exact e30 (h9.trans h21.symm)
                                          · exact e68 (h24.trans h37.symm)
                                          · exact e70 (h28.trans h37.symm)
                                    · exact e45 (h13.trans h24.symm)
                                  · exact e28 (h8.trans h34.symm)
                                  · skip
                                    rcases hfin (col 28) with h28 | h28 | h28
                                    · skip
                                      rcases hfin (col 10) with h10 | h10 | h10
                                      · exact e36 (h10.trans h28.symm)
                                      · skip
                                        rcases hfin (col 25) with h25 | h25 | h25
                                        · exact e54 (h16.trans h25.symm)
                                        · exact e33 (h10.trans h25.symm)
                                        · exact e26 (h8.trans h25.symm)
                                      · exact e35 (h10.trans h27.symm)
                                    · exact e24 (h7.trans h28.symm)
                                    · exact e27 (h8.trans h28.symm)
                              · exact e9 (h2.trans h7.symm)
                            · exact e47 (h13.trans h34.symm)
                          · exact e42 (h12.trans h22.symm)
                          · exact e41 (h12.trans h19.symm)
                      · exact e63 (h20.trans h22.symm)
                      · exact e64 (h20.trans h36.symm)
                · skip
                  rcases hfin (col 7) with h7 | h7 | h7
                  · skip
                    rcases hfin (col 15) with h15 | h15 | h15
                    · exact e22 (h7.trans h15.symm)
                    · exact e50 (h15.trans h31.symm)
                    · skip
                      rcases hfin (col 3) with h3 | h3 | h3
                      · exact e14 (h3.trans h16.symm)
                      · skip
                        rcases hfin (col 8) with h8 | h8 | h8
                        · skip
                          rcases hfin (col 9) with h9 | h9 | h9
                          · skip
                            rcases hfin (col 21) with h21 | h21 | h21
                            · exact e30 (h9.trans h21.symm)
                            · exact e15 (h3.trans h21.symm)
                            · skip
                              rcases hfin (col 33) with h33 | h33 | h33
                              · exact e58 (h16.trans h33.symm)
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e29 (h9.trans h11.symm)
                                · exact e39 (h11.trans h33.symm)
                                · skip
                                  rcases hfin (col 36) with h36 | h36 | h36
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · exact e64 (h20.trans h36.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · skip
                                      rcases hfin (col 19) with h19 | h19 | h19
                                      · skip
                                        rcases hfin (col 12) with h12 | h12 | h12
                                        · exact e41 (h12.trans h19.symm)
                                        · exact e42 (h12.trans h22.symm)
                                        · skip
                                          rcases hfin (col 27) with h27 | h27 | h27
                                          · exact e23 (h7.trans h27.symm)
                                          · skip
                                            rcases hfin (col 29) with h29 | h29 | h29
                                            · exact e62 (h19.trans h29.symm)
                                            · exact e69 (h27.trans h29.symm)
                                            · exact e11 (h2.trans h29.symm)
                                          · exact e44 (h12.trans h27.symm)
                                      · exact e1 (h0.trans h19.symm)
                                      · exact e61 (h19.trans h20.symm)
                                  · exact e3 (h0.trans h36.symm)
                                  · exact e40 (h11.trans h36.symm)
                              · exact e65 (h21.trans h33.symm)
                          · exact e19 (h6.trans h9.symm)
                          · skip
                            rcases hfin (col 21) with h21 | h21 | h21
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e25 (h8.trans h24.symm)
                              · skip
                                rcases hfin (col 37) with h37 | h37 | h37
                                · exact e66 (h21.trans h37.symm)
                                · exact e68 (h24.trans h37.symm)
                                · exact e51 (h15.trans h37.symm)
                              · exact e31 (h9.trans h24.symm)
                            · exact e15 (h3.trans h21.symm)
                            · exact e30 (h9.trans h21.symm)
                        · skip
                          rcases hfin (col 28) with h28 | h28 | h28
                          · exact e24 (h7.trans h28.symm)
                          · exact e27 (h8.trans h28.symm)
                          · skip
                            rcases hfin (col 25) with h25 | h25 | h25
                            · exact e54 (h16.trans h25.symm)
                            · exact e26 (h8.trans h25.symm)
                            · skip
                              rcases hfin (col 34) with h34 | h34 | h34
                              · exact e59 (h16.trans h34.symm)
                              · exact e28 (h8.trans h34.symm)
                              · skip
                                rcases hfin (col 13) with h13 | h13 | h13
                                · skip
                                  rcases hfin (col 24) with h24 | h24 | h24
                                  · exact e45 (h13.trans h24.symm)
                                  · exact e25 (h8.trans h24.symm)
                                  · skip
                                    rcases hfin (col 9) with h9 | h9 | h9
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · exact e15 (h3.trans h21.symm)
                                      · skip
                                        rcases hfin (col 33) with h33 | h33 | h33
                                        · exact e58 (h16.trans h33.symm)
                                        · skip
                                          rcases hfin (col 11) with h11 | h11 | h11
                                          · exact e29 (h9.trans h11.symm)
                                          · exact e39 (h11.trans h33.symm)
                                          · skip
                                            rcases hfin (col 36) with h36 | h36 | h36
                                            · skip
                                              rcases hfin (col 20) with h20 | h20 | h20
                                              · exact e64 (h20.trans h36.symm)
                                              · exact e63 (h20.trans h22.symm)
                                              · skip
                                                rcases hfin (col 19) with h19 | h19 | h19
                                                · skip
                                                  rcases hfin (col 12) with h12 | h12 | h12
                                                  · exact e41 (h12.trans h19.symm)
                                                  · exact e42 (h12.trans h22.symm)
                                                  · skip
                                                    rcases hfin (col 27) with h27 | h27 | h27
                                                    · exact e23 (h7.trans h27.symm)
                                                    · skip
                                                      rcases hfin (col 29) with h29 | h29 | h29
                                                      · exact e62 (h19.trans h29.symm)
                                                      · exact e69 (h27.trans h29.symm)
                                                      · exact e11 (h2.trans h29.symm)
                                                    · exact e44 (h12.trans h27.symm)
                                                · exact e1 (h0.trans h19.symm)
                                                · exact e61 (h19.trans h20.symm)
                                            · exact e3 (h0.trans h36.symm)
                                            · exact e40 (h11.trans h36.symm)
                                        · exact e65 (h21.trans h33.symm)
                                    · exact e19 (h6.trans h9.symm)
                                    · exact e31 (h9.trans h24.symm)
                                · exact e20 (h6.trans h13.symm)
                                · exact e47 (h13.trans h34.symm)
                        · skip
                          rcases hfin (col 28) with h28 | h28 | h28
                          · exact e24 (h7.trans h28.symm)
                          · skip
                            rcases hfin (col 37) with h37 | h37 | h37
                            · skip
                              rcases hfin (col 21) with h21 | h21 | h21
                              · exact e66 (h21.trans h37.symm)
                              · exact e15 (h3.trans h21.symm)
                              · skip
                                rcases hfin (col 9) with h9 | h9 | h9
                                · skip
                                  rcases hfin (col 24) with h24 | h24 | h24
                                  · exact e31 (h9.trans h24.symm)
                                  · skip
                                    rcases hfin (col 25) with h25 | h25 | h25
                                    · exact e54 (h16.trans h25.symm)
                                    · skip
                                      rcases hfin (col 33) with h33 | h33 | h33
                                      · exact e58 (h16.trans h33.symm)
                                      · skip
                                        rcases hfin (col 11) with h11 | h11 | h11
                                        · exact e29 (h9.trans h11.symm)
                                        · exact e39 (h11.trans h33.symm)
                                        · skip
                                          rcases hfin (col 36) with h36 | h36 | h36
                                          · skip
                                            rcases hfin (col 20) with h20 | h20 | h20
                                            · exact e64 (h20.trans h36.symm)
                                            · exact e63 (h20.trans h22.symm)
                                            · skip
                                              rcases hfin (col 19) with h19 | h19 | h19
                                              · skip
                                                rcases hfin (col 12) with h12 | h12 | h12
                                                · exact e41 (h12.trans h19.symm)
                                                · exact e42 (h12.trans h22.symm)
                                                · skip
                                                  rcases hfin (col 27) with h27 | h27 | h27
                                                  · exact e23 (h7.trans h27.symm)
                                                  · skip
                                                    rcases hfin (col 29) with h29 | h29 | h29
                                                    · exact e62 (h19.trans h29.symm)
                                                    · exact e69 (h27.trans h29.symm)
                                                    · exact e11 (h2.trans h29.symm)
                                                  · exact e44 (h12.trans h27.symm)
                                              · exact e1 (h0.trans h19.symm)
                                              · exact e61 (h19.trans h20.symm)
                                          · exact e3 (h0.trans h36.symm)
                                          · exact e40 (h11.trans h36.symm)
                                      · exact e65 (h21.trans h33.symm)
                                    · exact e26 (h8.trans h25.symm)
                                  · exact e25 (h8.trans h24.symm)
                                · exact e19 (h6.trans h9.symm)
                                · exact e30 (h9.trans h21.symm)
                            · exact e70 (h28.trans h37.symm)
                            · exact e51 (h15.trans h37.symm)
                          · exact e27 (h8.trans h28.symm)
                      · exact e13 (h3.trans h15.symm)
                  · skip
                    rcases hfin (col 8) with h8 | h8 | h8
                    · skip
                      rcases hfin (col 28) with h28 | h28 | h28
                      · exact e27 (h8.trans h28.symm)
                      · exact e24 (h7.trans h28.symm)
                      · skip
                        rcases hfin (col 9) with h9 | h9 | h9
                        · skip
                          rcases hfin (col 10) with h10 | h10 | h10
                          · skip
                            rcases hfin (col 27) with h27 | h27 | h27
                            · exact e35 (h10.trans h27.symm)
                            · exact e23 (h7.trans h27.symm)
                            · skip
                              rcases hfin (col 12) with h12 | h12 | h12
                              · skip
                                rcases hfin (col 19) with h19 | h19 | h19
                                · exact e41 (h12.trans h19.symm)
                                · exact e1 (h0.trans h19.symm)
                                · skip
                                  rcases hfin (col 20) with h20 | h20 | h20
                                  · skip
                                    rcases hfin (col 36) with h36 | h36 | h36
                                    · exact e64 (h20.trans h36.symm)
                                    · exact e3 (h0.trans h36.symm)
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e29 (h9.trans h11.symm)
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · exact e38 (h11.trans h14.symm)
                                        · skip
                                          rcases hfin (col 33) with h33 | h33 | h33
                                          · exact e58 (h16.trans h33.symm)
                                          · exact e39 (h11.trans h33.symm)
                                          · skip
                                            rcases hfin (col 21) with h21 | h21 | h21
                                            · exact e30 (h9.trans h21.symm)
                                            · skip
                                              rcases hfin (col 37) with h37 | h37 | h37
                                              · skip
                                                rcases hfin (col 15) with h15 | h15 | h15
                                                · exact e51 (h15.trans h37.symm)
                                                · exact e22 (h7.trans h15.symm)
                                                · skip
                                                  rcases hfin (col 3) with h3 | h3 | h3
                                                  · exact e14 (h3.trans h16.symm)
                                                  · exact e15 (h3.trans h21.symm)
                                                  · exact e13 (h3.trans h15.symm)
                                              · exact e66 (h21.trans h37.symm)
                                              · exact e70 (h28.trans h37.symm)
                                            · exact e65 (h21.trans h33.symm)
                                      · exact e40 (h11.trans h36.symm)
                                  · exact e63 (h20.trans h22.symm)
                                  · exact e61 (h19.trans h20.symm)
                              · exact e42 (h12.trans h22.symm)
                              · exact e44 (h12.trans h27.symm)
                          · skip
                            rcases hfin (col 25) with h25 | h25 | h25
                            · exact e26 (h8.trans h25.symm)
                            · exact e33 (h10.trans h25.symm)
                            · skip
                              rcases hfin (col 26) with h26 | h26 | h26
                              · exact e55 (h16.trans h26.symm)
                              · exact e34 (h10.trans h26.symm)
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · exact e41 (h12.trans h19.symm)
                                  · exact e1 (h0.trans h19.symm)
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · skip
                                      rcases hfin (col 27) with h27 | h27 | h27
                                      · exact e44 (h12.trans h27.symm)
                                      · exact e23 (h7.trans h27.symm)
                                      · skip
                                        rcases hfin (col 36) with h36 | h36 | h36
                                        · exact e64 (h20.trans h36.symm)
                                        · exact e3 (h0.trans h36.symm)
                                        · skip
                                          rcases hfin (col 11) with h11 | h11 | h11
                                          · exact e29 (h9.trans h11.symm)
                                          · skip
                                            rcases hfin (col 14) with h14 | h14 | h14
                                            · exact e48 (h14.trans h16.symm)
                                            · exact e38 (h11.trans h14.symm)
                                            · skip
                                              rcases hfin (col 33) with h33 | h33 | h33
                                              · exact e58 (h16.trans h33.symm)
                                              · exact e39 (h11.trans h33.symm)
                                              · skip
                                                rcases hfin (col 21) with h21 | h21 | h21
                                                · exact e30 (h9.trans h21.symm)
                                                · skip
                                                  rcases hfin (col 37) with h37 | h37 | h37
                                                  · skip
                                                    rcases hfin (col 15) with h15 | h15 | h15
                                                    · exact e51 (h15.trans h37.symm)
                                                    · exact e22 (h7.trans h15.symm)
                                                    · skip
                                                      rcases hfin (col 3) with h3 | h3 | h3
                                                      · exact e14 (h3.trans h16.symm)
                                                      · exact e15 (h3.trans h21.symm)
                                                      · exact e13 (h3.trans h15.symm)
                                                  · exact e66 (h21.trans h37.symm)
                                                  · exact e70 (h28.trans h37.symm)
                                                · exact e65 (h21.trans h33.symm)
                                          · exact e40 (h11.trans h36.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · exact e61 (h19.trans h20.symm)
                                · exact e42 (h12.trans h22.symm)
                                · exact e43 (h12.trans h26.symm)
                          · exact e36 (h10.trans h28.symm)
                        · exact e19 (h6.trans h9.symm)
                        · skip
                          rcases hfin (col 24) with h24 | h24 | h24
                          · exact e25 (h8.trans h24.symm)
                          · skip
                            rcases hfin (col 37) with h37 | h37 | h37
                            · skip
                              rcases hfin (col 15) with h15 | h15 | h15
                              · exact e51 (h15.trans h37.symm)
                              · exact e22 (h7.trans h15.symm)
                              · skip
                                rcases hfin (col 21) with h21 | h21 | h21
                                · exact e66 (h21.trans h37.symm)
                                · skip
                                  rcases hfin (col 3) with h3 | h3 | h3
                                  · exact e14 (h3.trans h16.symm)
                                  · exact e15 (h3.trans h21.symm)
                                  · exact e13 (h3.trans h15.symm)
                                · exact e30 (h9.trans h21.symm)
                            · exact e68 (h24.trans h37.symm)
                            · exact e70 (h28.trans h37.symm)
                          · exact e31 (h9.trans h24.symm)
                    · skip
                      rcases hfin (col 25) with h25 | h25 | h25
                      · exact e54 (h16.trans h25.symm)
                      · exact e26 (h8.trans h25.symm)
                      · skip
                        rcases hfin (col 34) with h34 | h34 | h34
                        · exact e59 (h16.trans h34.symm)
                        · exact e28 (h8.trans h34.symm)
                        · skip
                          rcases hfin (col 13) with h13 | h13 | h13
                          · skip
                            rcases hfin (col 24) with h24 | h24 | h24
                            · exact e45 (h13.trans h24.symm)
                            · exact e25 (h8.trans h24.symm)
                            · skip
                              rcases hfin (col 9) with h9 | h9 | h9
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e35 (h10.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · skip
                                      rcases hfin (col 19) with h19 | h19 | h19
                                      · exact e41 (h12.trans h19.symm)
                                      · exact e1 (h0.trans h19.symm)
                                      · skip
                                        rcases hfin (col 20) with h20 | h20 | h20
                                        · skip
                                          rcases hfin (col 28) with h28 | h28 | h28
                                          · exact e36 (h10.trans h28.symm)
                                          · exact e24 (h7.trans h28.symm)
                                          · skip
                                            rcases hfin (col 36) with h36 | h36 | h36
                                            · exact e64 (h20.trans h36.symm)
                                            · exact e3 (h0.trans h36.symm)
                                            · skip
                                              rcases hfin (col 11) with h11 | h11 | h11
                                              · exact e29 (h9.trans h11.symm)
                                              · skip
                                                rcases hfin (col 14) with h14 | h14 | h14
                                                · exact e48 (h14.trans h16.symm)
                                                · exact e38 (h11.trans h14.symm)
                                                · skip
                                                  rcases hfin (col 33) with h33 | h33 | h33
                                                  · exact e58 (h16.trans h33.symm)
                                                  · exact e39 (h11.trans h33.symm)
                                                  · skip
                                                    rcases hfin (col 21) with h21 | h21 | h21
                                                    · exact e30 (h9.trans h21.symm)
                                                    · skip
                                                      rcases hfin (col 37) with h37 | h37 | h37
                                                      · skip
                                                        rcases hfin (col 15) with h15 | h15 | h15
                                                        · exact e51 (h15.trans h37.symm)
                                                        · exact e22 (h7.trans h15.symm)
                                                        · skip
                                                          rcases hfin (col 3) with h3 | h3 | h3
                                                          · exact e14 (h3.trans h16.symm)
                                                          · exact e15 (h3.trans h21.symm)
                                                          · exact e13 (h3.trans h15.symm)
                                                      · exact e66 (h21.trans h37.symm)
                                                      · exact e68 (h24.trans h37.symm)
                                                    · exact e65 (h21.trans h33.symm)
                                              · exact e40 (h11.trans h36.symm)
                                        · exact e63 (h20.trans h22.symm)
                                        · exact e61 (h19.trans h20.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · exact e44 (h12.trans h27.symm)
                                · skip
                                  rcases hfin (col 26) with h26 | h26 | h26
                                  · exact e55 (h16.trans h26.symm)
                                  · exact e34 (h10.trans h26.symm)
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · skip
                                      rcases hfin (col 19) with h19 | h19 | h19
                                      · exact e41 (h12.trans h19.symm)
                                      · exact e1 (h0.trans h19.symm)
                                      · skip
                                        rcases hfin (col 20) with h20 | h20 | h20
                                        · skip
                                          rcases hfin (col 27) with h27 | h27 | h27
                                          · exact e44 (h12.trans h27.symm)
                                          · exact e23 (h7.trans h27.symm)
                                          · skip
                                            rcases hfin (col 36) with h36 | h36 | h36
                                            · exact e64 (h20.trans h36.symm)
                                            · exact e3 (h0.trans h36.symm)
                                            · skip
                                              rcases hfin (col 11) with h11 | h11 | h11
                                              · exact e29 (h9.trans h11.symm)
                                              · skip
                                                rcases hfin (col 14) with h14 | h14 | h14
                                                · exact e48 (h14.trans h16.symm)
                                                · exact e38 (h11.trans h14.symm)
                                                · skip
                                                  rcases hfin (col 33) with h33 | h33 | h33
                                                  · exact e58 (h16.trans h33.symm)
                                                  · exact e39 (h11.trans h33.symm)
                                                  · skip
                                                    rcases hfin (col 21) with h21 | h21 | h21
                                                    · exact e30 (h9.trans h21.symm)
                                                    · skip
                                                      rcases hfin (col 37) with h37 | h37 | h37
                                                      · skip
                                                        rcases hfin (col 15) with h15 | h15 | h15
                                                        · exact e51 (h15.trans h37.symm)
                                                        · exact e22 (h7.trans h15.symm)
                                                        · skip
                                                          rcases hfin (col 3) with h3 | h3 | h3
                                                          · exact e14 (h3.trans h16.symm)
                                                          · exact e15 (h3.trans h21.symm)
                                                          · exact e13 (h3.trans h15.symm)
                                                      · exact e66 (h21.trans h37.symm)
                                                      · exact e68 (h24.trans h37.symm)
                                                    · exact e65 (h21.trans h33.symm)
                                              · exact e40 (h11.trans h36.symm)
                                        · exact e63 (h20.trans h22.symm)
                                        · exact e61 (h19.trans h20.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · exact e43 (h12.trans h26.symm)
                                · exact e33 (h10.trans h25.symm)
                              · exact e19 (h6.trans h9.symm)
                              · exact e31 (h9.trans h24.symm)
                          · exact e20 (h6.trans h13.symm)
                          · exact e47 (h13.trans h34.symm)
                    · skip
                      rcases hfin (col 28) with h28 | h28 | h28
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e54 (h16.trans h25.symm)
                        · skip
                          rcases hfin (col 10) with h10 | h10 | h10
                          · exact e36 (h10.trans h28.symm)
                          · exact e33 (h10.trans h25.symm)
                          · skip
                            rcases hfin (col 27) with h27 | h27 | h27
                            · skip
                              rcases hfin (col 12) with h12 | h12 | h12
                              · exact e44 (h12.trans h27.symm)
                              · exact e42 (h12.trans h22.symm)
                              · skip
                                rcases hfin (col 19) with h19 | h19 | h19
                                · skip
                                  rcases hfin (col 20) with h20 | h20 | h20
                                  · exact e61 (h19.trans h20.symm)
                                  · exact e63 (h20.trans h22.symm)
                                  · skip
                                    rcases hfin (col 29) with h29 | h29 | h29
                                    · exact e62 (h19.trans h29.symm)
                                    · skip
                                      rcases hfin (col 36) with h36 | h36 | h36
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · skip
                                          rcases hfin (col 11) with h11 | h11 | h11
                                          · exact e40 (h11.trans h36.symm)
                                          · exact e38 (h11.trans h14.symm)
                                          · skip
                                            rcases hfin (col 9) with h9 | h9 | h9
                                            · skip
                                              rcases hfin (col 24) with h24 | h24 | h24
                                              · exact e31 (h9.trans h24.symm)
                                              · skip
                                                rcases hfin (col 37) with h37 | h37 | h37
                                                · exact e70 (h28.trans h37.symm)
                                                · exact e68 (h24.trans h37.symm)
                                                · skip
                                                  rcases hfin (col 15) with h15 | h15 | h15
                                                  · skip
                                                    rcases hfin (col 21) with h21 | h21 | h21
                                                    · exact e30 (h9.trans h21.symm)
                                                    · skip
                                                      rcases hfin (col 33) with h33 | h33 | h33
                                                      · exact e58 (h16.trans h33.symm)
                                                      · exact e65 (h21.trans h33.symm)
                                                      · exact e39 (h11.trans h33.symm)
                                                    · exact e66 (h21.trans h37.symm)
                                                  · exact e22 (h7.trans h15.symm)
                                                  · exact e51 (h15.trans h37.symm)
                                              · exact e25 (h8.trans h24.symm)
                                            · exact e19 (h6.trans h9.symm)
                                            · exact e29 (h9.trans h11.symm)
                                        · exact e49 (h14.trans h20.symm)
                                      · exact e3 (h0.trans h36.symm)
                                      · exact e64 (h20.trans h36.symm)
                                    · exact e11 (h2.trans h29.symm)
                                · exact e1 (h0.trans h19.symm)
                                · exact e41 (h12.trans h19.symm)
                            · exact e23 (h7.trans h27.symm)
                            · exact e35 (h10.trans h27.symm)
                        · exact e26 (h8.trans h25.symm)
                      · exact e24 (h7.trans h28.symm)
                      · exact e27 (h8.trans h28.symm)
                  · exact e9 (h2.trans h7.symm)
                · exact e16 (h4.trans h6.symm)
              · exact e17 (h4.trans h30.symm)
            · exact e4 (h1.trans h4.symm)
        · exact e12 (h2.trans h31.symm)
      · exact e10 (h2.trans h23.symm)
  · skip
    rcases hfin (col 2) with h2 | h2 | h2
    · skip
      rcases hfin (col 4) with h4 | h4 | h4
      · skip
        rcases hfin (col 6) with h6 | h6 | h6
        · exact e16 (h4.trans h6.symm)
        · skip
          rcases hfin (col 36) with h36 | h36 | h36
          · skip
            rcases hfin (col 20) with h20 | h20 | h20
            · exact e64 (h20.trans h36.symm)
            · exact e63 (h20.trans h22.symm)
            · skip
              rcases hfin (col 14) with h14 | h14 | h14
              · exact e48 (h14.trans h16.symm)
              · skip
                rcases hfin (col 11) with h11 | h11 | h11
                · exact e40 (h11.trans h36.symm)
                · exact e38 (h11.trans h14.symm)
                · skip
                  rcases hfin (col 9) with h9 | h9 | h9
                  · skip
                    rcases hfin (col 33) with h33 | h33 | h33
                    · exact e58 (h16.trans h33.symm)
                    · skip
                      rcases hfin (col 21) with h21 | h21 | h21
                      · exact e30 (h9.trans h21.symm)
                      · exact e65 (h21.trans h33.symm)
                      · skip
                        rcases hfin (col 3) with h3 | h3 | h3
                        · exact e14 (h3.trans h16.symm)
                        · skip
                          rcases hfin (col 7) with h7 | h7 | h7
                          · exact e9 (h2.trans h7.symm)
                          · skip
                            rcases hfin (col 8) with h8 | h8 | h8
                            · skip
                              rcases hfin (col 28) with h28 | h28 | h28
                              · exact e27 (h8.trans h28.symm)
                              · exact e24 (h7.trans h28.symm)
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e35 (h10.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · skip
                                      rcases hfin (col 19) with h19 | h19 | h19
                                      · exact e41 (h12.trans h19.symm)
                                      · skip
                                        rcases hfin (col 29) with h29 | h29 | h29
                                        · exact e11 (h2.trans h29.symm)
                                        · exact e62 (h19.trans h29.symm)
                                        · exact e69 (h27.trans h29.symm)
                                      · exact e1 (h0.trans h19.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · exact e44 (h12.trans h27.symm)
                                · skip
                                  rcases hfin (col 25) with h25 | h25 | h25
                                  · exact e26 (h8.trans h25.symm)
                                  · exact e33 (h10.trans h25.symm)
                                  · skip
                                    rcases hfin (col 26) with h26 | h26 | h26
                                    · exact e55 (h16.trans h26.symm)
                                    · exact e34 (h10.trans h26.symm)
                                    · skip
                                      rcases hfin (col 12) with h12 | h12 | h12
                                      · skip
                                        rcases hfin (col 19) with h19 | h19 | h19
                                        · exact e41 (h12.trans h19.symm)
                                        · skip
                                          rcases hfin (col 27) with h27 | h27 | h27
                                          · exact e44 (h12.trans h27.symm)
                                          · exact e23 (h7.trans h27.symm)
                                          · skip
                                            rcases hfin (col 29) with h29 | h29 | h29
                                            · exact e11 (h2.trans h29.symm)
                                            · exact e62 (h19.trans h29.symm)
                                            · exact e69 (h27.trans h29.symm)
                                        · exact e1 (h0.trans h19.symm)
                                      · exact e42 (h12.trans h22.symm)
                                      · exact e43 (h12.trans h26.symm)
                                · exact e36 (h10.trans h28.symm)
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e31 (h9.trans h24.symm)
                              · exact e25 (h8.trans h24.symm)
                              · skip
                                rcases hfin (col 13) with h13 | h13 | h13
                                · skip
                                  rcases hfin (col 25) with h25 | h25 | h25
                                  · exact e54 (h16.trans h25.symm)
                                  · exact e26 (h8.trans h25.symm)
                                  · skip
                                    rcases hfin (col 34) with h34 | h34 | h34
                                    · exact e47 (h13.trans h34.symm)
                                    · exact e28 (h8.trans h34.symm)
                                    · skip
                                      rcases hfin (col 10) with h10 | h10 | h10
                                      · skip
                                        rcases hfin (col 27) with h27 | h27 | h27
                                        · exact e35 (h10.trans h27.symm)
                                        · exact e23 (h7.trans h27.symm)
                                        · skip
                                          rcases hfin (col 12) with h12 | h12 | h12
                                          · skip
                                            rcases hfin (col 19) with h19 | h19 | h19
                                            · exact e41 (h12.trans h19.symm)
                                            · skip
                                              rcases hfin (col 29) with h29 | h29 | h29
                                              · exact e11 (h2.trans h29.symm)
                                              · exact e62 (h19.trans h29.symm)
                                              · exact e69 (h27.trans h29.symm)
                                            · exact e1 (h0.trans h19.symm)
                                          · exact e42 (h12.trans h22.symm)
                                          · exact e44 (h12.trans h27.symm)
                                      · skip
                                        rcases hfin (col 26) with h26 | h26 | h26
                                        · exact e55 (h16.trans h26.symm)
                                        · exact e34 (h10.trans h26.symm)
                                        · skip
                                          rcases hfin (col 12) with h12 | h12 | h12
                                          · skip
                                            rcases hfin (col 19) with h19 | h19 | h19
                                            · exact e41 (h12.trans h19.symm)
                                            · skip
                                              rcases hfin (col 27) with h27 | h27 | h27
                                              · exact e44 (h12.trans h27.symm)
                                              · exact e23 (h7.trans h27.symm)
                                              · skip
                                                rcases hfin (col 29) with h29 | h29 | h29
                                                · exact e11 (h2.trans h29.symm)
                                                · exact e62 (h19.trans h29.symm)
                                                · exact e69 (h27.trans h29.symm)
                                            · exact e1 (h0.trans h19.symm)
                                          · exact e42 (h12.trans h22.symm)
                                          · exact e43 (h12.trans h26.symm)
                                      · exact e33 (h10.trans h25.symm)
                                · exact e20 (h6.trans h13.symm)
                                · exact e45 (h13.trans h24.symm)
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e31 (h9.trans h24.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · exact e70 (h28.trans h37.symm)
                                  · exact e68 (h24.trans h37.symm)
                                  · exact e66 (h21.trans h37.symm)
                                · exact e24 (h7.trans h28.symm)
                                · exact e27 (h8.trans h28.symm)
                              · exact e25 (h8.trans h24.symm)
                          · skip
                            rcases hfin (col 15) with h15 | h15 | h15
                            · skip
                              rcases hfin (col 37) with h37 | h37 | h37
                              · exact e51 (h15.trans h37.symm)
                              · skip
                                rcases hfin (col 24) with h24 | h24 | h24
                                · exact e31 (h9.trans h24.symm)
                                · exact e68 (h24.trans h37.symm)
                                · skip
                                  rcases hfin (col 13) with h13 | h13 | h13
                                  · skip
                                    rcases hfin (col 28) with h28 | h28 | h28
                                    · skip
                                      rcases hfin (col 8) with h8 | h8 | h8
                                      · exact e27 (h8.trans h28.symm)
                                      · skip
                                        rcases hfin (col 25) with h25 | h25 | h25
                                        · exact e54 (h16.trans h25.symm)
                                        · exact e26 (h8.trans h25.symm)
                                        · skip
                                          rcases hfin (col 10) with h10 | h10 | h10
                                          · exact e36 (h10.trans h28.symm)
                                          · skip
                                            rcases hfin (col 27) with h27 | h27 | h27
                                            · skip
                                              rcases hfin (col 12) with h12 | h12 | h12
                                              · exact e44 (h12.trans h27.symm)
                                              · exact e42 (h12.trans h22.symm)
                                              · skip
                                                rcases hfin (col 26) with h26 | h26 | h26
                                                · exact e55 (h16.trans h26.symm)
                                                · exact e34 (h10.trans h26.symm)
                                                · exact e43 (h12.trans h26.symm)
                                            · exact e35 (h10.trans h27.symm)
                                            · exact e23 (h7.trans h27.symm)
                                          · exact e33 (h10.trans h25.symm)
                                      · exact e25 (h8.trans h24.symm)
                                    · exact e70 (h28.trans h37.symm)
                                    · exact e24 (h7.trans h28.symm)
                                  · exact e20 (h6.trans h13.symm)
                                  · exact e45 (h13.trans h24.symm)
                              · exact e66 (h21.trans h37.symm)
                            · exact e13 (h3.trans h15.symm)
                            · exact e22 (h7.trans h15.symm)
                        · exact e15 (h3.trans h21.symm)
                    · exact e39 (h11.trans h33.symm)
                  · exact e19 (h6.trans h9.symm)
                  · exact e29 (h9.trans h11.symm)
              · exact e49 (h14.trans h20.symm)
          · exact e21 (h6.trans h36.symm)
          · exact e3 (h0.trans h36.symm)
        · skip
          rcases hfin (col 7) with h7 | h7 | h7
          · exact e9 (h2.trans h7.symm)
          · skip
            rcases hfin (col 8) with h8 | h8 | h8
            · skip
              rcases hfin (col 28) with h28 | h28 | h28
              · exact e27 (h8.trans h28.symm)
              · exact e24 (h7.trans h28.symm)
              · skip
                rcases hfin (col 9) with h9 | h9 | h9
                · skip
                  rcases hfin (col 10) with h10 | h10 | h10
                  · skip
                    rcases hfin (col 27) with h27 | h27 | h27
                    · exact e35 (h10.trans h27.symm)
                    · exact e23 (h7.trans h27.symm)
                    · skip
                      rcases hfin (col 12) with h12 | h12 | h12
                      · skip
                        rcases hfin (col 19) with h19 | h19 | h19
                        · exact e41 (h12.trans h19.symm)
                        · skip
                          rcases hfin (col 29) with h29 | h29 | h29
                          · exact e11 (h2.trans h29.symm)
                          · exact e62 (h19.trans h29.symm)
                          · exact e69 (h27.trans h29.symm)
                        · exact e1 (h0.trans h19.symm)
                      · exact e42 (h12.trans h22.symm)
                      · exact e44 (h12.trans h27.symm)
                  · skip
                    rcases hfin (col 25) with h25 | h25 | h25
                    · exact e26 (h8.trans h25.symm)
                    · exact e33 (h10.trans h25.symm)
                    · skip
                      rcases hfin (col 26) with h26 | h26 | h26
                      · exact e55 (h16.trans h26.symm)
                      · exact e34 (h10.trans h26.symm)
                      · skip
                        rcases hfin (col 12) with h12 | h12 | h12
                        · skip
                          rcases hfin (col 19) with h19 | h19 | h19
                          · exact e41 (h12.trans h19.symm)
                          · skip
                            rcases hfin (col 27) with h27 | h27 | h27
                            · exact e44 (h12.trans h27.symm)
                            · exact e23 (h7.trans h27.symm)
                            · skip
                              rcases hfin (col 29) with h29 | h29 | h29
                              · exact e11 (h2.trans h29.symm)
                              · exact e62 (h19.trans h29.symm)
                              · exact e69 (h27.trans h29.symm)
                          · exact e1 (h0.trans h19.symm)
                        · exact e42 (h12.trans h22.symm)
                        · exact e43 (h12.trans h26.symm)
                  · exact e36 (h10.trans h28.symm)
                · skip
                  rcases hfin (col 24) with h24 | h24 | h24
                  · exact e25 (h8.trans h24.symm)
                  · exact e31 (h9.trans h24.symm)
                  · skip
                    rcases hfin (col 10) with h10 | h10 | h10
                    · skip
                      rcases hfin (col 27) with h27 | h27 | h27
                      · exact e35 (h10.trans h27.symm)
                      · exact e23 (h7.trans h27.symm)
                      · skip
                        rcases hfin (col 12) with h12 | h12 | h12
                        · skip
                          rcases hfin (col 19) with h19 | h19 | h19
                          · exact e41 (h12.trans h19.symm)
                          · skip
                            rcases hfin (col 29) with h29 | h29 | h29
                            · exact e11 (h2.trans h29.symm)
                            · exact e62 (h19.trans h29.symm)
                            · exact e69 (h27.trans h29.symm)
                          · exact e1 (h0.trans h19.symm)
                        · exact e42 (h12.trans h22.symm)
                        · exact e44 (h12.trans h27.symm)
                    · skip
                      rcases hfin (col 25) with h25 | h25 | h25
                      · exact e26 (h8.trans h25.symm)
                      · exact e33 (h10.trans h25.symm)
                      · skip
                        rcases hfin (col 26) with h26 | h26 | h26
                        · exact e55 (h16.trans h26.symm)
                        · exact e34 (h10.trans h26.symm)
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · skip
                            rcases hfin (col 19) with h19 | h19 | h19
                            · exact e41 (h12.trans h19.symm)
                            · skip
                              rcases hfin (col 27) with h27 | h27 | h27
                              · exact e44 (h12.trans h27.symm)
                              · exact e23 (h7.trans h27.symm)
                              · skip
                                rcases hfin (col 29) with h29 | h29 | h29
                                · exact e11 (h2.trans h29.symm)
                                · exact e62 (h19.trans h29.symm)
                                · exact e69 (h27.trans h29.symm)
                            · exact e1 (h0.trans h19.symm)
                          · exact e42 (h12.trans h22.symm)
                          · exact e43 (h12.trans h26.symm)
                    · exact e36 (h10.trans h28.symm)
                · exact e19 (h6.trans h9.symm)
            · skip
              rcases hfin (col 25) with h25 | h25 | h25
              · exact e54 (h16.trans h25.symm)
              · exact e26 (h8.trans h25.symm)
              · skip
                rcases hfin (col 34) with h34 | h34 | h34
                · exact e59 (h16.trans h34.symm)
                · exact e28 (h8.trans h34.symm)
                · skip
                  rcases hfin (col 9) with h9 | h9 | h9
                  · skip
                    rcases hfin (col 24) with h24 | h24 | h24
                    · exact e31 (h9.trans h24.symm)
                    · exact e25 (h8.trans h24.symm)
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · exact e35 (h10.trans h27.symm)
                        · exact e23 (h7.trans h27.symm)
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · skip
                            rcases hfin (col 19) with h19 | h19 | h19
                            · exact e41 (h12.trans h19.symm)
                            · skip
                              rcases hfin (col 29) with h29 | h29 | h29
                              · exact e11 (h2.trans h29.symm)
                              · exact e62 (h19.trans h29.symm)
                              · exact e69 (h27.trans h29.symm)
                            · exact e1 (h0.trans h19.symm)
                          · exact e42 (h12.trans h22.symm)
                          · exact e44 (h12.trans h27.symm)
                      · skip
                        rcases hfin (col 26) with h26 | h26 | h26
                        · exact e55 (h16.trans h26.symm)
                        · exact e34 (h10.trans h26.symm)
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · skip
                            rcases hfin (col 19) with h19 | h19 | h19
                            · exact e41 (h12.trans h19.symm)
                            · skip
                              rcases hfin (col 27) with h27 | h27 | h27
                              · exact e44 (h12.trans h27.symm)
                              · exact e23 (h7.trans h27.symm)
                              · skip
                                rcases hfin (col 29) with h29 | h29 | h29
                                · exact e11 (h2.trans h29.symm)
                                · exact e62 (h19.trans h29.symm)
                                · exact e69 (h27.trans h29.symm)
                            · exact e1 (h0.trans h19.symm)
                          · exact e42 (h12.trans h22.symm)
                          · exact e43 (h12.trans h26.symm)
                      · exact e33 (h10.trans h25.symm)
                  · skip
                    rcases hfin (col 10) with h10 | h10 | h10
                    · skip
                      rcases hfin (col 27) with h27 | h27 | h27
                      · exact e35 (h10.trans h27.symm)
                      · exact e23 (h7.trans h27.symm)
                      · skip
                        rcases hfin (col 12) with h12 | h12 | h12
                        · skip
                          rcases hfin (col 19) with h19 | h19 | h19
                          · exact e41 (h12.trans h19.symm)
                          · skip
                            rcases hfin (col 29) with h29 | h29 | h29
                            · exact e11 (h2.trans h29.symm)
                            · exact e62 (h19.trans h29.symm)
                            · exact e69 (h27.trans h29.symm)
                          · exact e1 (h0.trans h19.symm)
                        · exact e42 (h12.trans h22.symm)
                        · exact e44 (h12.trans h27.symm)
                    · skip
                      rcases hfin (col 26) with h26 | h26 | h26
                      · exact e55 (h16.trans h26.symm)
                      · exact e34 (h10.trans h26.symm)
                      · skip
                        rcases hfin (col 12) with h12 | h12 | h12
                        · skip
                          rcases hfin (col 19) with h19 | h19 | h19
                          · exact e41 (h12.trans h19.symm)
                          · skip
                            rcases hfin (col 27) with h27 | h27 | h27
                            · exact e44 (h12.trans h27.symm)
                            · exact e23 (h7.trans h27.symm)
                            · skip
                              rcases hfin (col 29) with h29 | h29 | h29
                              · exact e11 (h2.trans h29.symm)
                              · exact e62 (h19.trans h29.symm)
                              · exact e69 (h27.trans h29.symm)
                          · exact e1 (h0.trans h19.symm)
                        · exact e42 (h12.trans h22.symm)
                        · exact e43 (h12.trans h26.symm)
                    · exact e33 (h10.trans h25.symm)
                  · exact e19 (h6.trans h9.symm)
            · skip
              rcases hfin (col 28) with h28 | h28 | h28
              · skip
                rcases hfin (col 25) with h25 | h25 | h25
                · exact e54 (h16.trans h25.symm)
                · skip
                  rcases hfin (col 10) with h10 | h10 | h10
                  · exact e36 (h10.trans h28.symm)
                  · exact e33 (h10.trans h25.symm)
                  · skip
                    rcases hfin (col 27) with h27 | h27 | h27
                    · skip
                      rcases hfin (col 12) with h12 | h12 | h12
                      · exact e44 (h12.trans h27.symm)
                      · exact e42 (h12.trans h22.symm)
                      · skip
                        rcases hfin (col 26) with h26 | h26 | h26
                        · exact e55 (h16.trans h26.symm)
                        · skip
                          rcases hfin (col 34) with h34 | h34 | h34
                          · exact e59 (h16.trans h34.symm)
                          · skip
                            rcases hfin (col 13) with h13 | h13 | h13
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e45 (h13.trans h24.symm)
                              · skip
                                rcases hfin (col 9) with h9 | h9 | h9
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · exact e70 (h28.trans h37.symm)
                                  · exact e68 (h24.trans h37.symm)
                                  · skip
                                    rcases hfin (col 15) with h15 | h15 | h15
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e13 (h3.trans h15.symm)
                                        · exact e15 (h3.trans h21.symm)
                                        · skip
                                          rcases hfin (col 33) with h33 | h33 | h33
                                          · exact e58 (h16.trans h33.symm)
                                          · exact e65 (h21.trans h33.symm)
                                          · skip
                                            rcases hfin (col 11) with h11 | h11 | h11
                                            · exact e29 (h9.trans h11.symm)
                                            · skip
                                              rcases hfin (col 36) with h36 | h36 | h36
                                              · skip
                                                rcases hfin (col 20) with h20 | h20 | h20
                                                · exact e64 (h20.trans h36.symm)
                                                · exact e63 (h20.trans h22.symm)
                                                · skip
                                                  rcases hfin (col 14) with h14 | h14 | h14
                                                  · exact e48 (h14.trans h16.symm)
                                                  · exact e38 (h11.trans h14.symm)
                                                  · exact e49 (h14.trans h20.symm)
                                              · exact e40 (h11.trans h36.symm)
                                              · exact e3 (h0.trans h36.symm)
                                            · exact e39 (h11.trans h33.symm)
                                      · exact e66 (h21.trans h37.symm)
                                    · exact e22 (h7.trans h15.symm)
                                    · exact e51 (h15.trans h37.symm)
                                · exact e31 (h9.trans h24.symm)
                                · exact e19 (h6.trans h9.symm)
                              · exact e25 (h8.trans h24.symm)
                            · exact e47 (h13.trans h34.symm)
                            · exact e20 (h6.trans h13.symm)
                          · exact e28 (h8.trans h34.symm)
                        · exact e34 (h10.trans h26.symm)
                    · exact e23 (h7.trans h27.symm)
                    · exact e35 (h10.trans h27.symm)
                · exact e26 (h8.trans h25.symm)
              · exact e24 (h7.trans h28.symm)
              · exact e27 (h8.trans h28.symm)
          · skip
            rcases hfin (col 8) with h8 | h8 | h8
            · skip
              rcases hfin (col 28) with h28 | h28 | h28
              · exact e27 (h8.trans h28.symm)
              · skip
                rcases hfin (col 9) with h9 | h9 | h9
                · skip
                  rcases hfin (col 10) with h10 | h10 | h10
                  · skip
                    rcases hfin (col 27) with h27 | h27 | h27
                    · exact e35 (h10.trans h27.symm)
                    · skip
                      rcases hfin (col 29) with h29 | h29 | h29
                      · exact e11 (h2.trans h29.symm)
                      · exact e69 (h27.trans h29.symm)
                      · skip
                        rcases hfin (col 11) with h11 | h11 | h11
                        · exact e29 (h9.trans h11.symm)
                        · skip
                          rcases hfin (col 36) with h36 | h36 | h36
                          · skip
                            rcases hfin (col 20) with h20 | h20 | h20
                            · exact e64 (h20.trans h36.symm)
                            · exact e63 (h20.trans h22.symm)
                            · skip
                              rcases hfin (col 14) with h14 | h14 | h14
                              · exact e48 (h14.trans h16.symm)
                              · exact e38 (h11.trans h14.symm)
                              · exact e49 (h14.trans h20.symm)
                          · exact e40 (h11.trans h36.symm)
                          · exact e3 (h0.trans h36.symm)
                        · skip
                          rcases hfin (col 14) with h14 | h14 | h14
                          · exact e48 (h14.trans h16.symm)
                          · skip
                            rcases hfin (col 33) with h33 | h33 | h33
                            · exact e58 (h16.trans h33.symm)
                            · skip
                              rcases hfin (col 21) with h21 | h21 | h21
                              · exact e30 (h9.trans h21.symm)
                              · exact e65 (h21.trans h33.symm)
                              · skip
                                rcases hfin (col 37) with h37 | h37 | h37
                                · skip
                                  rcases hfin (col 15) with h15 | h15 | h15
                                  · exact e51 (h15.trans h37.symm)
                                  · skip
                                    rcases hfin (col 3) with h3 | h3 | h3
                                    · exact e14 (h3.trans h16.symm)
                                    · exact e13 (h3.trans h15.symm)
                                    · exact e15 (h3.trans h21.symm)
                                  · exact e22 (h7.trans h15.symm)
                                · exact e70 (h28.trans h37.symm)
                                · exact e66 (h21.trans h37.symm)
                            · exact e39 (h11.trans h33.symm)
                          · exact e38 (h11.trans h14.symm)
                    · exact e23 (h7.trans h27.symm)
                  · exact e36 (h10.trans h28.symm)
                  · skip
                    rcases hfin (col 25) with h25 | h25 | h25
                    · exact e26 (h8.trans h25.symm)
                    · skip
                      rcases hfin (col 26) with h26 | h26 | h26
                      · exact e55 (h16.trans h26.symm)
                      · skip
                        rcases hfin (col 11) with h11 | h11 | h11
                        · exact e29 (h9.trans h11.symm)
                        · skip
                          rcases hfin (col 36) with h36 | h36 | h36
                          · skip
                            rcases hfin (col 20) with h20 | h20 | h20
                            · exact e64 (h20.trans h36.symm)
                            · exact e63 (h20.trans h22.symm)
                            · skip
                              rcases hfin (col 14) with h14 | h14 | h14
                              · exact e48 (h14.trans h16.symm)
                              · exact e38 (h11.trans h14.symm)
                              · exact e49 (h14.trans h20.symm)
                          · exact e40 (h11.trans h36.symm)
                          · exact e3 (h0.trans h36.symm)
                        · skip
                          rcases hfin (col 14) with h14 | h14 | h14
                          · exact e48 (h14.trans h16.symm)
                          · skip
                            rcases hfin (col 33) with h33 | h33 | h33
                            · exact e58 (h16.trans h33.symm)
                            · skip
                              rcases hfin (col 21) with h21 | h21 | h21
                              · exact e30 (h9.trans h21.symm)
                              · exact e65 (h21.trans h33.symm)
                              · skip
                                rcases hfin (col 37) with h37 | h37 | h37
                                · skip
                                  rcases hfin (col 15) with h15 | h15 | h15
                                  · exact e51 (h15.trans h37.symm)
                                  · skip
                                    rcases hfin (col 3) with h3 | h3 | h3
                                    · exact e14 (h3.trans h16.symm)
                                    · exact e13 (h3.trans h15.symm)
                                    · exact e15 (h3.trans h21.symm)
                                  · exact e22 (h7.trans h15.symm)
                                · exact e70 (h28.trans h37.symm)
                                · exact e66 (h21.trans h37.symm)
                            · exact e39 (h11.trans h33.symm)
                          · exact e38 (h11.trans h14.symm)
                      · exact e34 (h10.trans h26.symm)
                    · exact e33 (h10.trans h25.symm)
                · skip
                  rcases hfin (col 24) with h24 | h24 | h24
                  · exact e25 (h8.trans h24.symm)
                  · exact e31 (h9.trans h24.symm)
                  · skip
                    rcases hfin (col 37) with h37 | h37 | h37
                    · skip
                      rcases hfin (col 15) with h15 | h15 | h15
                      · exact e51 (h15.trans h37.symm)
                      · skip
                        rcases hfin (col 21) with h21 | h21 | h21
                        · exact e66 (h21.trans h37.symm)
                        · exact e30 (h9.trans h21.symm)
                        · skip
                          rcases hfin (col 3) with h3 | h3 | h3
                          · exact e14 (h3.trans h16.symm)
                          · exact e13 (h3.trans h15.symm)
                          · exact e15 (h3.trans h21.symm)
                      · exact e22 (h7.trans h15.symm)
                    · exact e70 (h28.trans h37.symm)
                    · exact e68 (h24.trans h37.symm)
                · exact e19 (h6.trans h9.symm)
              · exact e24 (h7.trans h28.symm)
            · skip
              rcases hfin (col 28) with h28 | h28 | h28
              · skip
                rcases hfin (col 25) with h25 | h25 | h25
                · exact e54 (h16.trans h25.symm)
                · exact e26 (h8.trans h25.symm)
                · skip
                  rcases hfin (col 10) with h10 | h10 | h10
                  · exact e36 (h10.trans h28.symm)
                  · skip
                    rcases hfin (col 27) with h27 | h27 | h27
                    · skip
                      rcases hfin (col 12) with h12 | h12 | h12
                      · exact e44 (h12.trans h27.symm)
                      · exact e42 (h12.trans h22.symm)
                      · skip
                        rcases hfin (col 26) with h26 | h26 | h26
                        · exact e55 (h16.trans h26.symm)
                        · exact e34 (h10.trans h26.symm)
                        · exact e43 (h12.trans h26.symm)
                    · exact e35 (h10.trans h27.symm)
                    · exact e23 (h7.trans h27.symm)
                  · exact e33 (h10.trans h25.symm)
              · exact e27 (h8.trans h28.symm)
              · exact e24 (h7.trans h28.symm)
            · skip
              rcases hfin (col 25) with h25 | h25 | h25
              · exact e54 (h16.trans h25.symm)
              · skip
                rcases hfin (col 34) with h34 | h34 | h34
                · exact e59 (h16.trans h34.symm)
                · skip
                  rcases hfin (col 13) with h13 | h13 | h13
                  · skip
                    rcases hfin (col 24) with h24 | h24 | h24
                    · exact e45 (h13.trans h24.symm)
                    · skip
                      rcases hfin (col 9) with h9 | h9 | h9
                      · skip
                        rcases hfin (col 10) with h10 | h10 | h10
                        · skip
                          rcases hfin (col 27) with h27 | h27 | h27
                          · exact e35 (h10.trans h27.symm)
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · exact e36 (h10.trans h28.symm)
                            · skip
                              rcases hfin (col 29) with h29 | h29 | h29
                              · exact e11 (h2.trans h29.symm)
                              · exact e69 (h27.trans h29.symm)
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e29 (h9.trans h11.symm)
                                · skip
                                  rcases hfin (col 36) with h36 | h36 | h36
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · exact e64 (h20.trans h36.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · exact e38 (h11.trans h14.symm)
                                      · exact e49 (h14.trans h20.symm)
                                  · exact e40 (h11.trans h36.symm)
                                  · exact e3 (h0.trans h36.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · exact e65 (h21.trans h33.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · exact e51 (h15.trans h37.symm)
                                          · skip
                                            rcases hfin (col 3) with h3 | h3 | h3
                                            · exact e14 (h3.trans h16.symm)
                                            · exact e13 (h3.trans h15.symm)
                                            · exact e15 (h3.trans h21.symm)
                                          · exact e22 (h7.trans h15.symm)
                                        · exact e68 (h24.trans h37.symm)
                                        · exact e66 (h21.trans h37.symm)
                                    · exact e39 (h11.trans h33.symm)
                                  · exact e38 (h11.trans h14.symm)
                            · exact e24 (h7.trans h28.symm)
                          · exact e23 (h7.trans h27.symm)
                        · exact e33 (h10.trans h25.symm)
                        · skip
                          rcases hfin (col 26) with h26 | h26 | h26
                          · exact e55 (h16.trans h26.symm)
                          · skip
                            rcases hfin (col 11) with h11 | h11 | h11
                            · exact e29 (h9.trans h11.symm)
                            · skip
                              rcases hfin (col 36) with h36 | h36 | h36
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · exact e64 (h20.trans h36.symm)
                                · exact e63 (h20.trans h22.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · exact e38 (h11.trans h14.symm)
                                  · exact e49 (h14.trans h20.symm)
                              · exact e40 (h11.trans h36.symm)
                              · exact e3 (h0.trans h36.symm)
                            · skip
                              rcases hfin (col 14) with h14 | h14 | h14
                              · exact e48 (h14.trans h16.symm)
                              · skip
                                rcases hfin (col 33) with h33 | h33 | h33
                                · exact e58 (h16.trans h33.symm)
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · exact e30 (h9.trans h21.symm)
                                  · exact e65 (h21.trans h33.symm)
                                  · skip
                                    rcases hfin (col 37) with h37 | h37 | h37
                                    · skip
                                      rcases hfin (col 15) with h15 | h15 | h15
                                      · exact e51 (h15.trans h37.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e13 (h3.trans h15.symm)
                                        · exact e15 (h3.trans h21.symm)
                                      · exact e22 (h7.trans h15.symm)
                                    · exact e68 (h24.trans h37.symm)
                                    · exact e66 (h21.trans h37.symm)
                                · exact e39 (h11.trans h33.symm)
                              · exact e38 (h11.trans h14.symm)
                          · exact e34 (h10.trans h26.symm)
                      · exact e31 (h9.trans h24.symm)
                      · exact e19 (h6.trans h9.symm)
                    · exact e25 (h8.trans h24.symm)
                  · exact e47 (h13.trans h34.symm)
                  · exact e20 (h6.trans h13.symm)
                · exact e28 (h8.trans h34.symm)
              · exact e26 (h8.trans h25.symm)
      · skip
        rcases hfin (col 1) with h1 | h1 | h1
        · exact e6 (h1.trans h16.symm)
        · exact e4 (h1.trans h4.symm)
        · skip
          rcases hfin (col 30) with h30 | h30 | h30
          · exact e56 (h16.trans h30.symm)
          · exact e17 (h4.trans h30.symm)
          · skip
            rcases hfin (col 6) with h6 | h6 | h6
            · skip
              rcases hfin (col 13) with h13 | h13 | h13
              · exact e20 (h6.trans h13.symm)
              · skip
                rcases hfin (col 36) with h36 | h36 | h36
                · exact e21 (h6.trans h36.symm)
                · skip
                  rcases hfin (col 34) with h34 | h34 | h34
                  · exact e59 (h16.trans h34.symm)
                  · exact e47 (h13.trans h34.symm)
                  · skip
                    rcases hfin (col 7) with h7 | h7 | h7
                    · exact e9 (h2.trans h7.symm)
                    · skip
                      rcases hfin (col 8) with h8 | h8 | h8
                      · skip
                        rcases hfin (col 24) with h24 | h24 | h24
                        · exact e25 (h8.trans h24.symm)
                        · exact e45 (h13.trans h24.symm)
                        · skip
                          rcases hfin (col 9) with h9 | h9 | h9
                          · exact e19 (h6.trans h9.symm)
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · exact e27 (h8.trans h28.symm)
                            · exact e24 (h7.trans h28.symm)
                            · skip
                              rcases hfin (col 10) with h10 | h10 | h10
                              · skip
                                rcases hfin (col 27) with h27 | h27 | h27
                                · exact e35 (h10.trans h27.symm)
                                · exact e23 (h7.trans h27.symm)
                                · skip
                                  rcases hfin (col 12) with h12 | h12 | h12
                                  · skip
                                    rcases hfin (col 19) with h19 | h19 | h19
                                    · exact e41 (h12.trans h19.symm)
                                    · skip
                                      rcases hfin (col 29) with h29 | h29 | h29
                                      · exact e11 (h2.trans h29.symm)
                                      · exact e62 (h19.trans h29.symm)
                                      · exact e69 (h27.trans h29.symm)
                                    · exact e1 (h0.trans h19.symm)
                                  · exact e42 (h12.trans h22.symm)
                                  · exact e44 (h12.trans h27.symm)
                              · skip
                                rcases hfin (col 25) with h25 | h25 | h25
                                · exact e26 (h8.trans h25.symm)
                                · exact e33 (h10.trans h25.symm)
                                · skip
                                  rcases hfin (col 26) with h26 | h26 | h26
                                  · exact e55 (h16.trans h26.symm)
                                  · exact e34 (h10.trans h26.symm)
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · skip
                                      rcases hfin (col 19) with h19 | h19 | h19
                                      · exact e41 (h12.trans h19.symm)
                                      · skip
                                        rcases hfin (col 27) with h27 | h27 | h27
                                        · exact e44 (h12.trans h27.symm)
                                        · exact e23 (h7.trans h27.symm)
                                        · skip
                                          rcases hfin (col 29) with h29 | h29 | h29
                                          · exact e11 (h2.trans h29.symm)
                                          · exact e62 (h19.trans h29.symm)
                                          · exact e69 (h27.trans h29.symm)
                                      · exact e1 (h0.trans h19.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · exact e43 (h12.trans h26.symm)
                              · exact e36 (h10.trans h28.symm)
                          · exact e31 (h9.trans h24.symm)
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e54 (h16.trans h25.symm)
                        · exact e26 (h8.trans h25.symm)
                        · skip
                          rcases hfin (col 9) with h9 | h9 | h9
                          · exact e19 (h6.trans h9.symm)
                          · skip
                            rcases hfin (col 10) with h10 | h10 | h10
                            · skip
                              rcases hfin (col 27) with h27 | h27 | h27
                              · exact e35 (h10.trans h27.symm)
                              · exact e23 (h7.trans h27.symm)
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · exact e41 (h12.trans h19.symm)
                                  · skip
                                    rcases hfin (col 29) with h29 | h29 | h29
                                    · exact e11 (h2.trans h29.symm)
                                    · exact e62 (h19.trans h29.symm)
                                    · exact e69 (h27.trans h29.symm)
                                  · exact e1 (h0.trans h19.symm)
                                · exact e42 (h12.trans h22.symm)
                                · exact e44 (h12.trans h27.symm)
                            · skip
                              rcases hfin (col 26) with h26 | h26 | h26
                              · exact e55 (h16.trans h26.symm)
                              · exact e34 (h10.trans h26.symm)
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · skip
                                  rcases hfin (col 19) with h19 | h19 | h19
                                  · exact e41 (h12.trans h19.symm)
                                  · skip
                                    rcases hfin (col 27) with h27 | h27 | h27
                                    · exact e44 (h12.trans h27.symm)
                                    · exact e23 (h7.trans h27.symm)
                                    · skip
                                      rcases hfin (col 29) with h29 | h29 | h29
                                      · exact e11 (h2.trans h29.symm)
                                      · exact e62 (h19.trans h29.symm)
                                      · exact e69 (h27.trans h29.symm)
                                  · exact e1 (h0.trans h19.symm)
                                · exact e42 (h12.trans h22.symm)
                                · exact e43 (h12.trans h26.symm)
                            · exact e33 (h10.trans h25.symm)
                          · skip
                            rcases hfin (col 11) with h11 | h11 | h11
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e35 (h10.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · skip
                                      rcases hfin (col 19) with h19 | h19 | h19
                                      · exact e41 (h12.trans h19.symm)
                                      · skip
                                        rcases hfin (col 29) with h29 | h29 | h29
                                        · exact e11 (h2.trans h29.symm)
                                        · exact e62 (h19.trans h29.symm)
                                        · exact e69 (h27.trans h29.symm)
                                      · exact e1 (h0.trans h19.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · exact e44 (h12.trans h27.symm)
                                · skip
                                  rcases hfin (col 26) with h26 | h26 | h26
                                  · exact e55 (h16.trans h26.symm)
                                  · exact e34 (h10.trans h26.symm)
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · skip
                                      rcases hfin (col 19) with h19 | h19 | h19
                                      · exact e41 (h12.trans h19.symm)
                                      · skip
                                        rcases hfin (col 27) with h27 | h27 | h27
                                        · exact e44 (h12.trans h27.symm)
                                        · exact e23 (h7.trans h27.symm)
                                        · skip
                                          rcases hfin (col 29) with h29 | h29 | h29
                                          · exact e11 (h2.trans h29.symm)
                                          · exact e62 (h19.trans h29.symm)
                                          · exact e69 (h27.trans h29.symm)
                                      · exact e1 (h0.trans h19.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · exact e43 (h12.trans h26.symm)
                                · exact e33 (h10.trans h25.symm)
                              · exact e25 (h8.trans h24.symm)
                              · exact e31 (h9.trans h24.symm)
                            · exact e40 (h11.trans h36.symm)
                            · exact e29 (h9.trans h11.symm)
                      · exact e28 (h8.trans h34.symm)
                    · skip
                      rcases hfin (col 8) with h8 | h8 | h8
                      · skip
                        rcases hfin (col 24) with h24 | h24 | h24
                        · exact e25 (h8.trans h24.symm)
                        · exact e45 (h13.trans h24.symm)
                        · skip
                          rcases hfin (col 9) with h9 | h9 | h9
                          · exact e19 (h6.trans h9.symm)
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · exact e27 (h8.trans h28.symm)
                            · skip
                              rcases hfin (col 37) with h37 | h37 | h37
                              · skip
                                rcases hfin (col 15) with h15 | h15 | h15
                                · exact e51 (h15.trans h37.symm)
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · exact e66 (h21.trans h37.symm)
                                  · exact e30 (h9.trans h21.symm)
                                  · skip
                                    rcases hfin (col 3) with h3 | h3 | h3
                                    · exact e14 (h3.trans h16.symm)
                                    · exact e13 (h3.trans h15.symm)
                                    · exact e15 (h3.trans h21.symm)
                                · exact e22 (h7.trans h15.symm)
                              · exact e70 (h28.trans h37.symm)
                              · exact e68 (h24.trans h37.symm)
                            · exact e24 (h7.trans h28.symm)
                          · exact e31 (h9.trans h24.symm)
                      · skip
                        rcases hfin (col 28) with h28 | h28 | h28
                        · skip
                          rcases hfin (col 25) with h25 | h25 | h25
                          · exact e54 (h16.trans h25.symm)
                          · exact e26 (h8.trans h25.symm)
                          · skip
                            rcases hfin (col 10) with h10 | h10 | h10
                            · exact e36 (h10.trans h28.symm)
                            · skip
                              rcases hfin (col 27) with h27 | h27 | h27
                              · skip
                                rcases hfin (col 12) with h12 | h12 | h12
                                · exact e44 (h12.trans h27.symm)
                                · exact e42 (h12.trans h22.symm)
                                · skip
                                  rcases hfin (col 26) with h26 | h26 | h26
                                  · exact e55 (h16.trans h26.symm)
                                  · exact e34 (h10.trans h26.symm)
                                  · exact e43 (h12.trans h26.symm)
                              · exact e35 (h10.trans h27.symm)
                              · exact e23 (h7.trans h27.symm)
                            · exact e33 (h10.trans h25.symm)
                        · exact e27 (h8.trans h28.symm)
                        · exact e24 (h7.trans h28.symm)
                      · exact e28 (h8.trans h34.symm)
                · exact e3 (h0.trans h36.symm)
              · exact e46 (h13.trans h30.symm)
            · exact e16 (h4.trans h6.symm)
            · skip
              rcases hfin (col 7) with h7 | h7 | h7
              · exact e9 (h2.trans h7.symm)
              · skip
                rcases hfin (col 8) with h8 | h8 | h8
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · exact e27 (h8.trans h28.symm)
                  · exact e24 (h7.trans h28.symm)
                  · skip
                    rcases hfin (col 9) with h9 | h9 | h9
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · exact e35 (h10.trans h27.symm)
                        · exact e23 (h7.trans h27.symm)
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · skip
                            rcases hfin (col 19) with h19 | h19 | h19
                            · exact e41 (h12.trans h19.symm)
                            · skip
                              rcases hfin (col 29) with h29 | h29 | h29
                              · exact e11 (h2.trans h29.symm)
                              · exact e62 (h19.trans h29.symm)
                              · exact e69 (h27.trans h29.symm)
                            · exact e1 (h0.trans h19.symm)
                          · exact e42 (h12.trans h22.symm)
                          · exact e44 (h12.trans h27.symm)
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e26 (h8.trans h25.symm)
                        · exact e33 (h10.trans h25.symm)
                        · skip
                          rcases hfin (col 26) with h26 | h26 | h26
                          · exact e55 (h16.trans h26.symm)
                          · exact e34 (h10.trans h26.symm)
                          · skip
                            rcases hfin (col 12) with h12 | h12 | h12
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e41 (h12.trans h19.symm)
                              · skip
                                rcases hfin (col 27) with h27 | h27 | h27
                                · exact e44 (h12.trans h27.symm)
                                · exact e23 (h7.trans h27.symm)
                                · skip
                                  rcases hfin (col 29) with h29 | h29 | h29
                                  · exact e11 (h2.trans h29.symm)
                                  · exact e62 (h19.trans h29.symm)
                                  · exact e69 (h27.trans h29.symm)
                              · exact e1 (h0.trans h19.symm)
                            · exact e42 (h12.trans h22.symm)
                            · exact e43 (h12.trans h26.symm)
                      · exact e36 (h10.trans h28.symm)
                    · skip
                      rcases hfin (col 24) with h24 | h24 | h24
                      · exact e25 (h8.trans h24.symm)
                      · exact e31 (h9.trans h24.symm)
                      · skip
                        rcases hfin (col 10) with h10 | h10 | h10
                        · skip
                          rcases hfin (col 27) with h27 | h27 | h27
                          · exact e35 (h10.trans h27.symm)
                          · exact e23 (h7.trans h27.symm)
                          · skip
                            rcases hfin (col 12) with h12 | h12 | h12
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e41 (h12.trans h19.symm)
                              · skip
                                rcases hfin (col 29) with h29 | h29 | h29
                                · exact e11 (h2.trans h29.symm)
                                · exact e62 (h19.trans h29.symm)
                                · exact e69 (h27.trans h29.symm)
                              · exact e1 (h0.trans h19.symm)
                            · exact e42 (h12.trans h22.symm)
                            · exact e44 (h12.trans h27.symm)
                        · skip
                          rcases hfin (col 25) with h25 | h25 | h25
                          · exact e26 (h8.trans h25.symm)
                          · exact e33 (h10.trans h25.symm)
                          · skip
                            rcases hfin (col 26) with h26 | h26 | h26
                            · exact e55 (h16.trans h26.symm)
                            · exact e34 (h10.trans h26.symm)
                            · skip
                              rcases hfin (col 12) with h12 | h12 | h12
                              · skip
                                rcases hfin (col 19) with h19 | h19 | h19
                                · exact e41 (h12.trans h19.symm)
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e44 (h12.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                  · skip
                                    rcases hfin (col 29) with h29 | h29 | h29
                                    · exact e11 (h2.trans h29.symm)
                                    · exact e62 (h19.trans h29.symm)
                                    · exact e69 (h27.trans h29.symm)
                                · exact e1 (h0.trans h19.symm)
                              · exact e42 (h12.trans h22.symm)
                              · exact e43 (h12.trans h26.symm)
                        · exact e36 (h10.trans h28.symm)
                    · exact e19 (h6.trans h9.symm)
                · skip
                  rcases hfin (col 25) with h25 | h25 | h25
                  · exact e54 (h16.trans h25.symm)
                  · exact e26 (h8.trans h25.symm)
                  · skip
                    rcases hfin (col 34) with h34 | h34 | h34
                    · exact e59 (h16.trans h34.symm)
                    · exact e28 (h8.trans h34.symm)
                    · skip
                      rcases hfin (col 9) with h9 | h9 | h9
                      · skip
                        rcases hfin (col 24) with h24 | h24 | h24
                        · exact e31 (h9.trans h24.symm)
                        · exact e25 (h8.trans h24.symm)
                        · skip
                          rcases hfin (col 10) with h10 | h10 | h10
                          · skip
                            rcases hfin (col 27) with h27 | h27 | h27
                            · exact e35 (h10.trans h27.symm)
                            · exact e23 (h7.trans h27.symm)
                            · skip
                              rcases hfin (col 12) with h12 | h12 | h12
                              · skip
                                rcases hfin (col 19) with h19 | h19 | h19
                                · exact e41 (h12.trans h19.symm)
                                · skip
                                  rcases hfin (col 29) with h29 | h29 | h29
                                  · exact e11 (h2.trans h29.symm)
                                  · exact e62 (h19.trans h29.symm)
                                  · exact e69 (h27.trans h29.symm)
                                · exact e1 (h0.trans h19.symm)
                              · exact e42 (h12.trans h22.symm)
                              · exact e44 (h12.trans h27.symm)
                          · skip
                            rcases hfin (col 26) with h26 | h26 | h26
                            · exact e55 (h16.trans h26.symm)
                            · exact e34 (h10.trans h26.symm)
                            · skip
                              rcases hfin (col 12) with h12 | h12 | h12
                              · skip
                                rcases hfin (col 19) with h19 | h19 | h19
                                · exact e41 (h12.trans h19.symm)
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e44 (h12.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                  · skip
                                    rcases hfin (col 29) with h29 | h29 | h29
                                    · exact e11 (h2.trans h29.symm)
                                    · exact e62 (h19.trans h29.symm)
                                    · exact e69 (h27.trans h29.symm)
                                · exact e1 (h0.trans h19.symm)
                              · exact e42 (h12.trans h22.symm)
                              · exact e43 (h12.trans h26.symm)
                          · exact e33 (h10.trans h25.symm)
                      · skip
                        rcases hfin (col 10) with h10 | h10 | h10
                        · skip
                          rcases hfin (col 27) with h27 | h27 | h27
                          · exact e35 (h10.trans h27.symm)
                          · exact e23 (h7.trans h27.symm)
                          · skip
                            rcases hfin (col 12) with h12 | h12 | h12
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e41 (h12.trans h19.symm)
                              · skip
                                rcases hfin (col 29) with h29 | h29 | h29
                                · exact e11 (h2.trans h29.symm)
                                · exact e62 (h19.trans h29.symm)
                                · exact e69 (h27.trans h29.symm)
                              · exact e1 (h0.trans h19.symm)
                            · exact e42 (h12.trans h22.symm)
                            · exact e44 (h12.trans h27.symm)
                        · skip
                          rcases hfin (col 26) with h26 | h26 | h26
                          · exact e55 (h16.trans h26.symm)
                          · exact e34 (h10.trans h26.symm)
                          · skip
                            rcases hfin (col 12) with h12 | h12 | h12
                            · skip
                              rcases hfin (col 19) with h19 | h19 | h19
                              · exact e41 (h12.trans h19.symm)
                              · skip
                                rcases hfin (col 27) with h27 | h27 | h27
                                · exact e44 (h12.trans h27.symm)
                                · exact e23 (h7.trans h27.symm)
                                · skip
                                  rcases hfin (col 29) with h29 | h29 | h29
                                  · exact e11 (h2.trans h29.symm)
                                  · exact e62 (h19.trans h29.symm)
                                  · exact e69 (h27.trans h29.symm)
                              · exact e1 (h0.trans h19.symm)
                            · exact e42 (h12.trans h22.symm)
                            · exact e43 (h12.trans h26.symm)
                        · exact e33 (h10.trans h25.symm)
                      · exact e19 (h6.trans h9.symm)
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · skip
                    rcases hfin (col 25) with h25 | h25 | h25
                    · exact e54 (h16.trans h25.symm)
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · exact e36 (h10.trans h28.symm)
                      · exact e33 (h10.trans h25.symm)
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · exact e44 (h12.trans h27.symm)
                          · exact e42 (h12.trans h22.symm)
                          · skip
                            rcases hfin (col 26) with h26 | h26 | h26
                            · exact e55 (h16.trans h26.symm)
                            · skip
                              rcases hfin (col 34) with h34 | h34 | h34
                              · exact e59 (h16.trans h34.symm)
                              · skip
                                rcases hfin (col 13) with h13 | h13 | h13
                                · skip
                                  rcases hfin (col 24) with h24 | h24 | h24
                                  · exact e45 (h13.trans h24.symm)
                                  · skip
                                    rcases hfin (col 9) with h9 | h9 | h9
                                    · skip
                                      rcases hfin (col 37) with h37 | h37 | h37
                                      · exact e70 (h28.trans h37.symm)
                                      · exact e68 (h24.trans h37.symm)
                                      · skip
                                        rcases hfin (col 15) with h15 | h15 | h15
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e30 (h9.trans h21.symm)
                                          · skip
                                            rcases hfin (col 3) with h3 | h3 | h3
                                            · exact e13 (h3.trans h15.symm)
                                            · exact e15 (h3.trans h21.symm)
                                            · skip
                                              rcases hfin (col 33) with h33 | h33 | h33
                                              · exact e58 (h16.trans h33.symm)
                                              · exact e65 (h21.trans h33.symm)
                                              · skip
                                                rcases hfin (col 11) with h11 | h11 | h11
                                                · exact e29 (h9.trans h11.symm)
                                                · skip
                                                  rcases hfin (col 36) with h36 | h36 | h36
                                                  · skip
                                                    rcases hfin (col 20) with h20 | h20 | h20
                                                    · exact e64 (h20.trans h36.symm)
                                                    · exact e63 (h20.trans h22.symm)
                                                    · skip
                                                      rcases hfin (col 14) with h14 | h14 | h14
                                                      · exact e48 (h14.trans h16.symm)
                                                      · exact e38 (h11.trans h14.symm)
                                                      · exact e49 (h14.trans h20.symm)
                                                  · exact e40 (h11.trans h36.symm)
                                                  · exact e3 (h0.trans h36.symm)
                                                · exact e39 (h11.trans h33.symm)
                                          · exact e66 (h21.trans h37.symm)
                                        · exact e22 (h7.trans h15.symm)
                                        · exact e51 (h15.trans h37.symm)
                                    · exact e31 (h9.trans h24.symm)
                                    · exact e19 (h6.trans h9.symm)
                                  · exact e25 (h8.trans h24.symm)
                                · exact e47 (h13.trans h34.symm)
                                · exact e20 (h6.trans h13.symm)
                              · exact e28 (h8.trans h34.symm)
                            · exact e34 (h10.trans h26.symm)
                        · exact e23 (h7.trans h27.symm)
                        · exact e35 (h10.trans h27.symm)
                    · exact e26 (h8.trans h25.symm)
                  · exact e24 (h7.trans h28.symm)
                  · exact e27 (h8.trans h28.symm)
              · skip
                rcases hfin (col 8) with h8 | h8 | h8
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · exact e27 (h8.trans h28.symm)
                  · skip
                    rcases hfin (col 9) with h9 | h9 | h9
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · exact e35 (h10.trans h27.symm)
                        · skip
                          rcases hfin (col 29) with h29 | h29 | h29
                          · exact e11 (h2.trans h29.symm)
                          · exact e69 (h27.trans h29.symm)
                          · skip
                            rcases hfin (col 11) with h11 | h11 | h11
                            · exact e29 (h9.trans h11.symm)
                            · skip
                              rcases hfin (col 36) with h36 | h36 | h36
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · exact e64 (h20.trans h36.symm)
                                · exact e63 (h20.trans h22.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · exact e38 (h11.trans h14.symm)
                                  · exact e49 (h14.trans h20.symm)
                              · exact e40 (h11.trans h36.symm)
                              · exact e3 (h0.trans h36.symm)
                            · skip
                              rcases hfin (col 14) with h14 | h14 | h14
                              · exact e48 (h14.trans h16.symm)
                              · skip
                                rcases hfin (col 33) with h33 | h33 | h33
                                · exact e58 (h16.trans h33.symm)
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · exact e30 (h9.trans h21.symm)
                                  · exact e65 (h21.trans h33.symm)
                                  · skip
                                    rcases hfin (col 37) with h37 | h37 | h37
                                    · skip
                                      rcases hfin (col 15) with h15 | h15 | h15
                                      · exact e51 (h15.trans h37.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e13 (h3.trans h15.symm)
                                        · exact e15 (h3.trans h21.symm)
                                      · exact e22 (h7.trans h15.symm)
                                    · exact e70 (h28.trans h37.symm)
                                    · exact e66 (h21.trans h37.symm)
                                · exact e39 (h11.trans h33.symm)
                              · exact e38 (h11.trans h14.symm)
                        · exact e23 (h7.trans h27.symm)
                      · exact e36 (h10.trans h28.symm)
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e26 (h8.trans h25.symm)
                        · skip
                          rcases hfin (col 26) with h26 | h26 | h26
                          · exact e55 (h16.trans h26.symm)
                          · skip
                            rcases hfin (col 11) with h11 | h11 | h11
                            · exact e29 (h9.trans h11.symm)
                            · skip
                              rcases hfin (col 36) with h36 | h36 | h36
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · exact e64 (h20.trans h36.symm)
                                · exact e63 (h20.trans h22.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · exact e38 (h11.trans h14.symm)
                                  · exact e49 (h14.trans h20.symm)
                              · exact e40 (h11.trans h36.symm)
                              · exact e3 (h0.trans h36.symm)
                            · skip
                              rcases hfin (col 14) with h14 | h14 | h14
                              · exact e48 (h14.trans h16.symm)
                              · skip
                                rcases hfin (col 33) with h33 | h33 | h33
                                · exact e58 (h16.trans h33.symm)
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · exact e30 (h9.trans h21.symm)
                                  · exact e65 (h21.trans h33.symm)
                                  · skip
                                    rcases hfin (col 37) with h37 | h37 | h37
                                    · skip
                                      rcases hfin (col 15) with h15 | h15 | h15
                                      · exact e51 (h15.trans h37.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e13 (h3.trans h15.symm)
                                        · exact e15 (h3.trans h21.symm)
                                      · exact e22 (h7.trans h15.symm)
                                    · exact e70 (h28.trans h37.symm)
                                    · exact e66 (h21.trans h37.symm)
                                · exact e39 (h11.trans h33.symm)
                              · exact e38 (h11.trans h14.symm)
                          · exact e34 (h10.trans h26.symm)
                        · exact e33 (h10.trans h25.symm)
                    · skip
                      rcases hfin (col 24) with h24 | h24 | h24
                      · exact e25 (h8.trans h24.symm)
                      · exact e31 (h9.trans h24.symm)
                      · skip
                        rcases hfin (col 37) with h37 | h37 | h37
                        · skip
                          rcases hfin (col 15) with h15 | h15 | h15
                          · exact e51 (h15.trans h37.symm)
                          · skip
                            rcases hfin (col 21) with h21 | h21 | h21
                            · exact e66 (h21.trans h37.symm)
                            · exact e30 (h9.trans h21.symm)
                            · skip
                              rcases hfin (col 3) with h3 | h3 | h3
                              · exact e14 (h3.trans h16.symm)
                              · exact e13 (h3.trans h15.symm)
                              · exact e15 (h3.trans h21.symm)
                          · exact e22 (h7.trans h15.symm)
                        · exact e70 (h28.trans h37.symm)
                        · exact e68 (h24.trans h37.symm)
                    · exact e19 (h6.trans h9.symm)
                  · exact e24 (h7.trans h28.symm)
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · skip
                    rcases hfin (col 25) with h25 | h25 | h25
                    · exact e54 (h16.trans h25.symm)
                    · exact e26 (h8.trans h25.symm)
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · exact e36 (h10.trans h28.symm)
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · exact e44 (h12.trans h27.symm)
                          · exact e42 (h12.trans h22.symm)
                          · skip
                            rcases hfin (col 26) with h26 | h26 | h26
                            · exact e55 (h16.trans h26.symm)
                            · exact e34 (h10.trans h26.symm)
                            · exact e43 (h12.trans h26.symm)
                        · exact e35 (h10.trans h27.symm)
                        · exact e23 (h7.trans h27.symm)
                      · exact e33 (h10.trans h25.symm)
                  · exact e27 (h8.trans h28.symm)
                  · exact e24 (h7.trans h28.symm)
                · skip
                  rcases hfin (col 25) with h25 | h25 | h25
                  · exact e54 (h16.trans h25.symm)
                  · skip
                    rcases hfin (col 34) with h34 | h34 | h34
                    · exact e59 (h16.trans h34.symm)
                    · skip
                      rcases hfin (col 13) with h13 | h13 | h13
                      · skip
                        rcases hfin (col 24) with h24 | h24 | h24
                        · exact e45 (h13.trans h24.symm)
                        · skip
                          rcases hfin (col 9) with h9 | h9 | h9
                          · skip
                            rcases hfin (col 10) with h10 | h10 | h10
                            · skip
                              rcases hfin (col 27) with h27 | h27 | h27
                              · exact e35 (h10.trans h27.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · exact e36 (h10.trans h28.symm)
                                · skip
                                  rcases hfin (col 29) with h29 | h29 | h29
                                  · exact e11 (h2.trans h29.symm)
                                  · exact e69 (h27.trans h29.symm)
                                  · skip
                                    rcases hfin (col 11) with h11 | h11 | h11
                                    · exact e29 (h9.trans h11.symm)
                                    · skip
                                      rcases hfin (col 36) with h36 | h36 | h36
                                      · skip
                                        rcases hfin (col 20) with h20 | h20 | h20
                                        · exact e64 (h20.trans h36.symm)
                                        · exact e63 (h20.trans h22.symm)
                                        · skip
                                          rcases hfin (col 14) with h14 | h14 | h14
                                          · exact e48 (h14.trans h16.symm)
                                          · exact e38 (h11.trans h14.symm)
                                          · exact e49 (h14.trans h20.symm)
                                      · exact e40 (h11.trans h36.symm)
                                      · exact e3 (h0.trans h36.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · skip
                                        rcases hfin (col 33) with h33 | h33 | h33
                                        · exact e58 (h16.trans h33.symm)
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e30 (h9.trans h21.symm)
                                          · exact e65 (h21.trans h33.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · skip
                                              rcases hfin (col 15) with h15 | h15 | h15
                                              · exact e51 (h15.trans h37.symm)
                                              · skip
                                                rcases hfin (col 3) with h3 | h3 | h3
                                                · exact e14 (h3.trans h16.symm)
                                                · exact e13 (h3.trans h15.symm)
                                                · exact e15 (h3.trans h21.symm)
                                              · exact e22 (h7.trans h15.symm)
                                            · exact e68 (h24.trans h37.symm)
                                            · exact e66 (h21.trans h37.symm)
                                        · exact e39 (h11.trans h33.symm)
                                      · exact e38 (h11.trans h14.symm)
                                · exact e24 (h7.trans h28.symm)
                              · exact e23 (h7.trans h27.symm)
                            · exact e33 (h10.trans h25.symm)
                            · skip
                              rcases hfin (col 26) with h26 | h26 | h26
                              · exact e55 (h16.trans h26.symm)
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e29 (h9.trans h11.symm)
                                · skip
                                  rcases hfin (col 36) with h36 | h36 | h36
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · exact e64 (h20.trans h36.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · exact e38 (h11.trans h14.symm)
                                      · exact e49 (h14.trans h20.symm)
                                  · exact e40 (h11.trans h36.symm)
                                  · exact e3 (h0.trans h36.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · exact e65 (h21.trans h33.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · exact e51 (h15.trans h37.symm)
                                          · skip
                                            rcases hfin (col 3) with h3 | h3 | h3
                                            · exact e14 (h3.trans h16.symm)
                                            · exact e13 (h3.trans h15.symm)
                                            · exact e15 (h3.trans h21.symm)
                                          · exact e22 (h7.trans h15.symm)
                                        · exact e68 (h24.trans h37.symm)
                                        · exact e66 (h21.trans h37.symm)
                                    · exact e39 (h11.trans h33.symm)
                                  · exact e38 (h11.trans h14.symm)
                              · exact e34 (h10.trans h26.symm)
                          · exact e31 (h9.trans h24.symm)
                          · exact e19 (h6.trans h9.symm)
                        · exact e25 (h8.trans h24.symm)
                      · exact e47 (h13.trans h34.symm)
                      · exact e20 (h6.trans h13.symm)
                    · exact e28 (h8.trans h34.symm)
                  · exact e26 (h8.trans h25.symm)
      · exact e0 (h0.trans h4.symm)
    · skip
      rcases hfin (col 23) with h23 | h23 | h23
      · exact e53 (h16.trans h23.symm)
      · exact e10 (h2.trans h23.symm)
      · skip
        rcases hfin (col 31) with h31 | h31 | h31
        · exact e57 (h16.trans h31.symm)
        · exact e12 (h2.trans h31.symm)
        · skip
          rcases hfin (col 4) with h4 | h4 | h4
          · skip
            rcases hfin (col 6) with h6 | h6 | h6
            · exact e16 (h4.trans h6.symm)
            · skip
              rcases hfin (col 36) with h36 | h36 | h36
              · skip
                rcases hfin (col 20) with h20 | h20 | h20
                · exact e64 (h20.trans h36.symm)
                · exact e63 (h20.trans h22.symm)
                · skip
                  rcases hfin (col 14) with h14 | h14 | h14
                  · exact e48 (h14.trans h16.symm)
                  · skip
                    rcases hfin (col 11) with h11 | h11 | h11
                    · exact e40 (h11.trans h36.symm)
                    · exact e38 (h11.trans h14.symm)
                    · skip
                      rcases hfin (col 9) with h9 | h9 | h9
                      · skip
                        rcases hfin (col 33) with h33 | h33 | h33
                        · exact e58 (h16.trans h33.symm)
                        · skip
                          rcases hfin (col 21) with h21 | h21 | h21
                          · exact e30 (h9.trans h21.symm)
                          · exact e65 (h21.trans h33.symm)
                          · skip
                            rcases hfin (col 3) with h3 | h3 | h3
                            · exact e14 (h3.trans h16.symm)
                            · skip
                              rcases hfin (col 15) with h15 | h15 | h15
                              · skip
                                rcases hfin (col 7) with h7 | h7 | h7
                                · exact e22 (h7.trans h15.symm)
                                · exact e9 (h2.trans h7.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · exact e51 (h15.trans h37.symm)
                                  · skip
                                    rcases hfin (col 24) with h24 | h24 | h24
                                    · exact e31 (h9.trans h24.symm)
                                    · exact e68 (h24.trans h37.symm)
                                    · skip
                                      rcases hfin (col 13) with h13 | h13 | h13
                                      · skip
                                        rcases hfin (col 28) with h28 | h28 | h28
                                        · skip
                                          rcases hfin (col 8) with h8 | h8 | h8
                                          · exact e27 (h8.trans h28.symm)
                                          · skip
                                            rcases hfin (col 25) with h25 | h25 | h25
                                            · exact e54 (h16.trans h25.symm)
                                            · exact e26 (h8.trans h25.symm)
                                            · skip
                                              rcases hfin (col 10) with h10 | h10 | h10
                                              · exact e36 (h10.trans h28.symm)
                                              · skip
                                                rcases hfin (col 27) with h27 | h27 | h27
                                                · skip
                                                  rcases hfin (col 12) with h12 | h12 | h12
                                                  · exact e44 (h12.trans h27.symm)
                                                  · exact e42 (h12.trans h22.symm)
                                                  · skip
                                                    rcases hfin (col 26) with h26 | h26 | h26
                                                    · exact e55 (h16.trans h26.symm)
                                                    · exact e34 (h10.trans h26.symm)
                                                    · exact e43 (h12.trans h26.symm)
                                                · exact e35 (h10.trans h27.symm)
                                                · exact e23 (h7.trans h27.symm)
                                              · exact e33 (h10.trans h25.symm)
                                          · exact e25 (h8.trans h24.symm)
                                        · exact e70 (h28.trans h37.symm)
                                        · exact e24 (h7.trans h28.symm)
                                      · exact e20 (h6.trans h13.symm)
                                      · exact e45 (h13.trans h24.symm)
                                  · exact e66 (h21.trans h37.symm)
                              · exact e13 (h3.trans h15.symm)
                              · exact e50 (h15.trans h31.symm)
                            · exact e15 (h3.trans h21.symm)
                        · exact e39 (h11.trans h33.symm)
                      · exact e19 (h6.trans h9.symm)
                      · exact e29 (h9.trans h11.symm)
                  · exact e49 (h14.trans h20.symm)
              · exact e21 (h6.trans h36.symm)
              · exact e3 (h0.trans h36.symm)
            · skip
              rcases hfin (col 7) with h7 | h7 | h7
              · skip
                rcases hfin (col 15) with h15 | h15 | h15
                · exact e22 (h7.trans h15.symm)
                · skip
                  rcases hfin (col 3) with h3 | h3 | h3
                  · exact e14 (h3.trans h16.symm)
                  · exact e13 (h3.trans h15.symm)
                  · skip
                    rcases hfin (col 8) with h8 | h8 | h8
                    · skip
                      rcases hfin (col 9) with h9 | h9 | h9
                      · skip
                        rcases hfin (col 21) with h21 | h21 | h21
                        · exact e30 (h9.trans h21.symm)
                        · skip
                          rcases hfin (col 33) with h33 | h33 | h33
                          · exact e58 (h16.trans h33.symm)
                          · exact e65 (h21.trans h33.symm)
                          · skip
                            rcases hfin (col 11) with h11 | h11 | h11
                            · exact e29 (h9.trans h11.symm)
                            · skip
                              rcases hfin (col 36) with h36 | h36 | h36
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · exact e64 (h20.trans h36.symm)
                                · exact e63 (h20.trans h22.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · exact e38 (h11.trans h14.symm)
                                  · exact e49 (h14.trans h20.symm)
                              · exact e40 (h11.trans h36.symm)
                              · exact e3 (h0.trans h36.symm)
                            · exact e39 (h11.trans h33.symm)
                        · exact e15 (h3.trans h21.symm)
                      · skip
                        rcases hfin (col 21) with h21 | h21 | h21
                        · skip
                          rcases hfin (col 24) with h24 | h24 | h24
                          · exact e25 (h8.trans h24.symm)
                          · exact e31 (h9.trans h24.symm)
                          · skip
                            rcases hfin (col 37) with h37 | h37 | h37
                            · exact e66 (h21.trans h37.symm)
                            · exact e51 (h15.trans h37.symm)
                            · exact e68 (h24.trans h37.symm)
                        · exact e30 (h9.trans h21.symm)
                        · exact e15 (h3.trans h21.symm)
                      · exact e19 (h6.trans h9.symm)
                    · skip
                      rcases hfin (col 28) with h28 | h28 | h28
                      · exact e24 (h7.trans h28.symm)
                      · exact e27 (h8.trans h28.symm)
                      · skip
                        rcases hfin (col 37) with h37 | h37 | h37
                        · skip
                          rcases hfin (col 21) with h21 | h21 | h21
                          · exact e66 (h21.trans h37.symm)
                          · skip
                            rcases hfin (col 9) with h9 | h9 | h9
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e31 (h9.trans h24.symm)
                              · exact e25 (h8.trans h24.symm)
                              · skip
                                rcases hfin (col 25) with h25 | h25 | h25
                                · exact e54 (h16.trans h25.symm)
                                · exact e26 (h8.trans h25.symm)
                                · skip
                                  rcases hfin (col 33) with h33 | h33 | h33
                                  · exact e58 (h16.trans h33.symm)
                                  · exact e65 (h21.trans h33.symm)
                                  · skip
                                    rcases hfin (col 11) with h11 | h11 | h11
                                    · exact e29 (h9.trans h11.symm)
                                    · skip
                                      rcases hfin (col 36) with h36 | h36 | h36
                                      · skip
                                        rcases hfin (col 20) with h20 | h20 | h20
                                        · exact e64 (h20.trans h36.symm)
                                        · exact e63 (h20.trans h22.symm)
                                        · skip
                                          rcases hfin (col 14) with h14 | h14 | h14
                                          · exact e48 (h14.trans h16.symm)
                                          · exact e38 (h11.trans h14.symm)
                                          · exact e49 (h14.trans h20.symm)
                                      · exact e40 (h11.trans h36.symm)
                                      · exact e3 (h0.trans h36.symm)
                                    · exact e39 (h11.trans h33.symm)
                            · exact e30 (h9.trans h21.symm)
                            · exact e19 (h6.trans h9.symm)
                          · exact e15 (h3.trans h21.symm)
                        · exact e51 (h15.trans h37.symm)
                        · exact e70 (h28.trans h37.symm)
                    · skip
                      rcases hfin (col 28) with h28 | h28 | h28
                      · exact e24 (h7.trans h28.symm)
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e54 (h16.trans h25.symm)
                        · skip
                          rcases hfin (col 34) with h34 | h34 | h34
                          · exact e59 (h16.trans h34.symm)
                          · skip
                            rcases hfin (col 13) with h13 | h13 | h13
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e45 (h13.trans h24.symm)
                              · skip
                                rcases hfin (col 9) with h9 | h9 | h9
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · exact e30 (h9.trans h21.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · exact e65 (h21.trans h33.symm)
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e29 (h9.trans h11.symm)
                                      · skip
                                        rcases hfin (col 36) with h36 | h36 | h36
                                        · skip
                                          rcases hfin (col 20) with h20 | h20 | h20
                                          · exact e64 (h20.trans h36.symm)
                                          · exact e63 (h20.trans h22.symm)
                                          · skip
                                            rcases hfin (col 14) with h14 | h14 | h14
                                            · exact e48 (h14.trans h16.symm)
                                            · exact e38 (h11.trans h14.symm)
                                            · exact e49 (h14.trans h20.symm)
                                        · exact e40 (h11.trans h36.symm)
                                        · exact e3 (h0.trans h36.symm)
                                      · exact e39 (h11.trans h33.symm)
                                  · exact e15 (h3.trans h21.symm)
                                · exact e31 (h9.trans h24.symm)
                                · exact e19 (h6.trans h9.symm)
                              · exact e25 (h8.trans h24.symm)
                            · exact e47 (h13.trans h34.symm)
                            · exact e20 (h6.trans h13.symm)
                          · exact e28 (h8.trans h34.symm)
                        · exact e26 (h8.trans h25.symm)
                      · exact e27 (h8.trans h28.symm)
                · exact e50 (h15.trans h31.symm)
              · exact e9 (h2.trans h7.symm)
              · skip
                rcases hfin (col 8) with h8 | h8 | h8
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · exact e27 (h8.trans h28.symm)
                  · skip
                    rcases hfin (col 9) with h9 | h9 | h9
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · exact e35 (h10.trans h27.symm)
                        · skip
                          rcases hfin (col 11) with h11 | h11 | h11
                          · exact e29 (h9.trans h11.symm)
                          · skip
                            rcases hfin (col 36) with h36 | h36 | h36
                            · skip
                              rcases hfin (col 20) with h20 | h20 | h20
                              · exact e64 (h20.trans h36.symm)
                              · exact e63 (h20.trans h22.symm)
                              · skip
                                rcases hfin (col 14) with h14 | h14 | h14
                                · exact e48 (h14.trans h16.symm)
                                · exact e38 (h11.trans h14.symm)
                                · exact e49 (h14.trans h20.symm)
                            · exact e40 (h11.trans h36.symm)
                            · exact e3 (h0.trans h36.symm)
                          · skip
                            rcases hfin (col 14) with h14 | h14 | h14
                            · exact e48 (h14.trans h16.symm)
                            · skip
                              rcases hfin (col 33) with h33 | h33 | h33
                              · exact e58 (h16.trans h33.symm)
                              · skip
                                rcases hfin (col 21) with h21 | h21 | h21
                                · exact e30 (h9.trans h21.symm)
                                · exact e65 (h21.trans h33.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · skip
                                    rcases hfin (col 15) with h15 | h15 | h15
                                    · exact e51 (h15.trans h37.symm)
                                    · skip
                                      rcases hfin (col 3) with h3 | h3 | h3
                                      · exact e14 (h3.trans h16.symm)
                                      · exact e13 (h3.trans h15.symm)
                                      · exact e15 (h3.trans h21.symm)
                                    · exact e22 (h7.trans h15.symm)
                                  · exact e70 (h28.trans h37.symm)
                                  · exact e66 (h21.trans h37.symm)
                              · exact e39 (h11.trans h33.symm)
                            · exact e38 (h11.trans h14.symm)
                        · exact e23 (h7.trans h27.symm)
                      · exact e36 (h10.trans h28.symm)
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e26 (h8.trans h25.symm)
                        · skip
                          rcases hfin (col 26) with h26 | h26 | h26
                          · exact e55 (h16.trans h26.symm)
                          · skip
                            rcases hfin (col 11) with h11 | h11 | h11
                            · exact e29 (h9.trans h11.symm)
                            · skip
                              rcases hfin (col 36) with h36 | h36 | h36
                              · skip
                                rcases hfin (col 20) with h20 | h20 | h20
                                · exact e64 (h20.trans h36.symm)
                                · exact e63 (h20.trans h22.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · exact e38 (h11.trans h14.symm)
                                  · exact e49 (h14.trans h20.symm)
                              · exact e40 (h11.trans h36.symm)
                              · exact e3 (h0.trans h36.symm)
                            · skip
                              rcases hfin (col 14) with h14 | h14 | h14
                              · exact e48 (h14.trans h16.symm)
                              · skip
                                rcases hfin (col 33) with h33 | h33 | h33
                                · exact e58 (h16.trans h33.symm)
                                · skip
                                  rcases hfin (col 21) with h21 | h21 | h21
                                  · exact e30 (h9.trans h21.symm)
                                  · exact e65 (h21.trans h33.symm)
                                  · skip
                                    rcases hfin (col 37) with h37 | h37 | h37
                                    · skip
                                      rcases hfin (col 15) with h15 | h15 | h15
                                      · exact e51 (h15.trans h37.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e13 (h3.trans h15.symm)
                                        · exact e15 (h3.trans h21.symm)
                                      · exact e22 (h7.trans h15.symm)
                                    · exact e70 (h28.trans h37.symm)
                                    · exact e66 (h21.trans h37.symm)
                                · exact e39 (h11.trans h33.symm)
                              · exact e38 (h11.trans h14.symm)
                          · exact e34 (h10.trans h26.symm)
                        · exact e33 (h10.trans h25.symm)
                    · skip
                      rcases hfin (col 24) with h24 | h24 | h24
                      · exact e25 (h8.trans h24.symm)
                      · exact e31 (h9.trans h24.symm)
                      · skip
                        rcases hfin (col 37) with h37 | h37 | h37
                        · skip
                          rcases hfin (col 15) with h15 | h15 | h15
                          · exact e51 (h15.trans h37.symm)
                          · skip
                            rcases hfin (col 21) with h21 | h21 | h21
                            · exact e66 (h21.trans h37.symm)
                            · exact e30 (h9.trans h21.symm)
                            · skip
                              rcases hfin (col 3) with h3 | h3 | h3
                              · exact e14 (h3.trans h16.symm)
                              · exact e13 (h3.trans h15.symm)
                              · exact e15 (h3.trans h21.symm)
                          · exact e22 (h7.trans h15.symm)
                        · exact e70 (h28.trans h37.symm)
                        · exact e68 (h24.trans h37.symm)
                    · exact e19 (h6.trans h9.symm)
                  · exact e24 (h7.trans h28.symm)
                · skip
                  rcases hfin (col 28) with h28 | h28 | h28
                  · skip
                    rcases hfin (col 25) with h25 | h25 | h25
                    · exact e54 (h16.trans h25.symm)
                    · exact e26 (h8.trans h25.symm)
                    · skip
                      rcases hfin (col 10) with h10 | h10 | h10
                      · exact e36 (h10.trans h28.symm)
                      · skip
                        rcases hfin (col 27) with h27 | h27 | h27
                        · skip
                          rcases hfin (col 12) with h12 | h12 | h12
                          · exact e44 (h12.trans h27.symm)
                          · exact e42 (h12.trans h22.symm)
                          · skip
                            rcases hfin (col 26) with h26 | h26 | h26
                            · exact e55 (h16.trans h26.symm)
                            · exact e34 (h10.trans h26.symm)
                            · exact e43 (h12.trans h26.symm)
                        · exact e35 (h10.trans h27.symm)
                        · exact e23 (h7.trans h27.symm)
                      · exact e33 (h10.trans h25.symm)
                  · exact e27 (h8.trans h28.symm)
                  · exact e24 (h7.trans h28.symm)
                · skip
                  rcases hfin (col 25) with h25 | h25 | h25
                  · exact e54 (h16.trans h25.symm)
                  · skip
                    rcases hfin (col 34) with h34 | h34 | h34
                    · exact e59 (h16.trans h34.symm)
                    · skip
                      rcases hfin (col 13) with h13 | h13 | h13
                      · skip
                        rcases hfin (col 24) with h24 | h24 | h24
                        · exact e45 (h13.trans h24.symm)
                        · skip
                          rcases hfin (col 9) with h9 | h9 | h9
                          · skip
                            rcases hfin (col 10) with h10 | h10 | h10
                            · skip
                              rcases hfin (col 27) with h27 | h27 | h27
                              · exact e35 (h10.trans h27.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · exact e36 (h10.trans h28.symm)
                                · skip
                                  rcases hfin (col 11) with h11 | h11 | h11
                                  · exact e29 (h9.trans h11.symm)
                                  · skip
                                    rcases hfin (col 36) with h36 | h36 | h36
                                    · skip
                                      rcases hfin (col 20) with h20 | h20 | h20
                                      · exact e64 (h20.trans h36.symm)
                                      · exact e63 (h20.trans h22.symm)
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · exact e38 (h11.trans h14.symm)
                                        · exact e49 (h14.trans h20.symm)
                                    · exact e40 (h11.trans h36.symm)
                                    · exact e3 (h0.trans h36.symm)
                                  · skip
                                    rcases hfin (col 14) with h14 | h14 | h14
                                    · exact e48 (h14.trans h16.symm)
                                    · skip
                                      rcases hfin (col 33) with h33 | h33 | h33
                                      · exact e58 (h16.trans h33.symm)
                                      · skip
                                        rcases hfin (col 21) with h21 | h21 | h21
                                        · exact e30 (h9.trans h21.symm)
                                        · exact e65 (h21.trans h33.symm)
                                        · skip
                                          rcases hfin (col 37) with h37 | h37 | h37
                                          · skip
                                            rcases hfin (col 15) with h15 | h15 | h15
                                            · exact e51 (h15.trans h37.symm)
                                            · skip
                                              rcases hfin (col 3) with h3 | h3 | h3
                                              · exact e14 (h3.trans h16.symm)
                                              · exact e13 (h3.trans h15.symm)
                                              · exact e15 (h3.trans h21.symm)
                                            · exact e22 (h7.trans h15.symm)
                                          · exact e68 (h24.trans h37.symm)
                                          · exact e66 (h21.trans h37.symm)
                                      · exact e39 (h11.trans h33.symm)
                                    · exact e38 (h11.trans h14.symm)
                                · exact e24 (h7.trans h28.symm)
                              · exact e23 (h7.trans h27.symm)
                            · exact e33 (h10.trans h25.symm)
                            · skip
                              rcases hfin (col 26) with h26 | h26 | h26
                              · exact e55 (h16.trans h26.symm)
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e29 (h9.trans h11.symm)
                                · skip
                                  rcases hfin (col 36) with h36 | h36 | h36
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · exact e64 (h20.trans h36.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · exact e38 (h11.trans h14.symm)
                                      · exact e49 (h14.trans h20.symm)
                                  · exact e40 (h11.trans h36.symm)
                                  · exact e3 (h0.trans h36.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · exact e65 (h21.trans h33.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · exact e51 (h15.trans h37.symm)
                                          · skip
                                            rcases hfin (col 3) with h3 | h3 | h3
                                            · exact e14 (h3.trans h16.symm)
                                            · exact e13 (h3.trans h15.symm)
                                            · exact e15 (h3.trans h21.symm)
                                          · exact e22 (h7.trans h15.symm)
                                        · exact e68 (h24.trans h37.symm)
                                        · exact e66 (h21.trans h37.symm)
                                    · exact e39 (h11.trans h33.symm)
                                  · exact e38 (h11.trans h14.symm)
                              · exact e34 (h10.trans h26.symm)
                          · exact e31 (h9.trans h24.symm)
                          · exact e19 (h6.trans h9.symm)
                        · exact e25 (h8.trans h24.symm)
                      · exact e47 (h13.trans h34.symm)
                      · exact e20 (h6.trans h13.symm)
                    · exact e28 (h8.trans h34.symm)
                  · exact e26 (h8.trans h25.symm)
          · skip
            rcases hfin (col 1) with h1 | h1 | h1
            · exact e6 (h1.trans h16.symm)
            · exact e4 (h1.trans h4.symm)
            · skip
              rcases hfin (col 30) with h30 | h30 | h30
              · exact e56 (h16.trans h30.symm)
              · exact e17 (h4.trans h30.symm)
              · skip
                rcases hfin (col 6) with h6 | h6 | h6
                · skip
                  rcases hfin (col 13) with h13 | h13 | h13
                  · exact e20 (h6.trans h13.symm)
                  · skip
                    rcases hfin (col 36) with h36 | h36 | h36
                    · exact e21 (h6.trans h36.symm)
                    · skip
                      rcases hfin (col 34) with h34 | h34 | h34
                      · exact e59 (h16.trans h34.symm)
                      · exact e47 (h13.trans h34.symm)
                      · skip
                        rcases hfin (col 7) with h7 | h7 | h7
                        · skip
                          rcases hfin (col 15) with h15 | h15 | h15
                          · exact e22 (h7.trans h15.symm)
                          · skip
                            rcases hfin (col 3) with h3 | h3 | h3
                            · exact e14 (h3.trans h16.symm)
                            · exact e13 (h3.trans h15.symm)
                            · skip
                              rcases hfin (col 8) with h8 | h8 | h8
                              · skip
                                rcases hfin (col 24) with h24 | h24 | h24
                                · exact e25 (h8.trans h24.symm)
                                · exact e45 (h13.trans h24.symm)
                                · skip
                                  rcases hfin (col 9) with h9 | h9 | h9
                                  · exact e19 (h6.trans h9.symm)
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · skip
                                      rcases hfin (col 37) with h37 | h37 | h37
                                      · exact e66 (h21.trans h37.symm)
                                      · exact e51 (h15.trans h37.symm)
                                      · exact e68 (h24.trans h37.symm)
                                    · exact e30 (h9.trans h21.symm)
                                    · exact e15 (h3.trans h21.symm)
                                  · exact e31 (h9.trans h24.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · exact e24 (h7.trans h28.symm)
                                · exact e27 (h8.trans h28.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · exact e66 (h21.trans h37.symm)
                                    · skip
                                      rcases hfin (col 9) with h9 | h9 | h9
                                      · exact e19 (h6.trans h9.symm)
                                      · exact e30 (h9.trans h21.symm)
                                      · skip
                                        rcases hfin (col 24) with h24 | h24 | h24
                                        · exact e68 (h24.trans h37.symm)
                                        · exact e25 (h8.trans h24.symm)
                                        · exact e31 (h9.trans h24.symm)
                                    · exact e15 (h3.trans h21.symm)
                                  · exact e51 (h15.trans h37.symm)
                                  · exact e70 (h28.trans h37.symm)
                              · exact e28 (h8.trans h34.symm)
                          · exact e50 (h15.trans h31.symm)
                        · exact e9 (h2.trans h7.symm)
                        · skip
                          rcases hfin (col 8) with h8 | h8 | h8
                          · skip
                            rcases hfin (col 24) with h24 | h24 | h24
                            · exact e25 (h8.trans h24.symm)
                            · exact e45 (h13.trans h24.symm)
                            · skip
                              rcases hfin (col 9) with h9 | h9 | h9
                              · exact e19 (h6.trans h9.symm)
                              · skip
                                rcases hfin (col 28) with h28 | h28 | h28
                                · exact e27 (h8.trans h28.symm)
                                · skip
                                  rcases hfin (col 37) with h37 | h37 | h37
                                  · skip
                                    rcases hfin (col 15) with h15 | h15 | h15
                                    · exact e51 (h15.trans h37.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e66 (h21.trans h37.symm)
                                      · exact e30 (h9.trans h21.symm)
                                      · skip
                                        rcases hfin (col 3) with h3 | h3 | h3
                                        · exact e14 (h3.trans h16.symm)
                                        · exact e13 (h3.trans h15.symm)
                                        · exact e15 (h3.trans h21.symm)
                                    · exact e22 (h7.trans h15.symm)
                                  · exact e70 (h28.trans h37.symm)
                                  · exact e68 (h24.trans h37.symm)
                                · exact e24 (h7.trans h28.symm)
                              · exact e31 (h9.trans h24.symm)
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · skip
                              rcases hfin (col 25) with h25 | h25 | h25
                              · exact e54 (h16.trans h25.symm)
                              · exact e26 (h8.trans h25.symm)
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · exact e36 (h10.trans h28.symm)
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · skip
                                    rcases hfin (col 12) with h12 | h12 | h12
                                    · exact e44 (h12.trans h27.symm)
                                    · exact e42 (h12.trans h22.symm)
                                    · skip
                                      rcases hfin (col 26) with h26 | h26 | h26
                                      · exact e55 (h16.trans h26.symm)
                                      · exact e34 (h10.trans h26.symm)
                                      · exact e43 (h12.trans h26.symm)
                                  · exact e35 (h10.trans h27.symm)
                                  · exact e23 (h7.trans h27.symm)
                                · exact e33 (h10.trans h25.symm)
                            · exact e27 (h8.trans h28.symm)
                            · exact e24 (h7.trans h28.symm)
                          · exact e28 (h8.trans h34.symm)
                    · exact e3 (h0.trans h36.symm)
                  · exact e46 (h13.trans h30.symm)
                · exact e16 (h4.trans h6.symm)
                · skip
                  rcases hfin (col 7) with h7 | h7 | h7
                  · skip
                    rcases hfin (col 15) with h15 | h15 | h15
                    · exact e22 (h7.trans h15.symm)
                    · skip
                      rcases hfin (col 3) with h3 | h3 | h3
                      · exact e14 (h3.trans h16.symm)
                      · exact e13 (h3.trans h15.symm)
                      · skip
                        rcases hfin (col 8) with h8 | h8 | h8
                        · skip
                          rcases hfin (col 9) with h9 | h9 | h9
                          · skip
                            rcases hfin (col 21) with h21 | h21 | h21
                            · exact e30 (h9.trans h21.symm)
                            · skip
                              rcases hfin (col 33) with h33 | h33 | h33
                              · exact e58 (h16.trans h33.symm)
                              · exact e65 (h21.trans h33.symm)
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e29 (h9.trans h11.symm)
                                · skip
                                  rcases hfin (col 36) with h36 | h36 | h36
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · exact e64 (h20.trans h36.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · exact e38 (h11.trans h14.symm)
                                      · exact e49 (h14.trans h20.symm)
                                  · exact e40 (h11.trans h36.symm)
                                  · exact e3 (h0.trans h36.symm)
                                · exact e39 (h11.trans h33.symm)
                            · exact e15 (h3.trans h21.symm)
                          · skip
                            rcases hfin (col 21) with h21 | h21 | h21
                            · skip
                              rcases hfin (col 24) with h24 | h24 | h24
                              · exact e25 (h8.trans h24.symm)
                              · exact e31 (h9.trans h24.symm)
                              · skip
                                rcases hfin (col 37) with h37 | h37 | h37
                                · exact e66 (h21.trans h37.symm)
                                · exact e51 (h15.trans h37.symm)
                                · exact e68 (h24.trans h37.symm)
                            · exact e30 (h9.trans h21.symm)
                            · exact e15 (h3.trans h21.symm)
                          · exact e19 (h6.trans h9.symm)
                        · skip
                          rcases hfin (col 28) with h28 | h28 | h28
                          · exact e24 (h7.trans h28.symm)
                          · exact e27 (h8.trans h28.symm)
                          · skip
                            rcases hfin (col 37) with h37 | h37 | h37
                            · skip
                              rcases hfin (col 21) with h21 | h21 | h21
                              · exact e66 (h21.trans h37.symm)
                              · skip
                                rcases hfin (col 9) with h9 | h9 | h9
                                · skip
                                  rcases hfin (col 24) with h24 | h24 | h24
                                  · exact e31 (h9.trans h24.symm)
                                  · exact e25 (h8.trans h24.symm)
                                  · skip
                                    rcases hfin (col 25) with h25 | h25 | h25
                                    · exact e54 (h16.trans h25.symm)
                                    · exact e26 (h8.trans h25.symm)
                                    · skip
                                      rcases hfin (col 33) with h33 | h33 | h33
                                      · exact e58 (h16.trans h33.symm)
                                      · exact e65 (h21.trans h33.symm)
                                      · skip
                                        rcases hfin (col 11) with h11 | h11 | h11
                                        · exact e29 (h9.trans h11.symm)
                                        · skip
                                          rcases hfin (col 36) with h36 | h36 | h36
                                          · skip
                                            rcases hfin (col 20) with h20 | h20 | h20
                                            · exact e64 (h20.trans h36.symm)
                                            · exact e63 (h20.trans h22.symm)
                                            · skip
                                              rcases hfin (col 14) with h14 | h14 | h14
                                              · exact e48 (h14.trans h16.symm)
                                              · exact e38 (h11.trans h14.symm)
                                              · exact e49 (h14.trans h20.symm)
                                          · exact e40 (h11.trans h36.symm)
                                          · exact e3 (h0.trans h36.symm)
                                        · exact e39 (h11.trans h33.symm)
                                · exact e30 (h9.trans h21.symm)
                                · exact e19 (h6.trans h9.symm)
                              · exact e15 (h3.trans h21.symm)
                            · exact e51 (h15.trans h37.symm)
                            · exact e70 (h28.trans h37.symm)
                        · skip
                          rcases hfin (col 28) with h28 | h28 | h28
                          · exact e24 (h7.trans h28.symm)
                          · skip
                            rcases hfin (col 25) with h25 | h25 | h25
                            · exact e54 (h16.trans h25.symm)
                            · skip
                              rcases hfin (col 34) with h34 | h34 | h34
                              · exact e59 (h16.trans h34.symm)
                              · skip
                                rcases hfin (col 13) with h13 | h13 | h13
                                · skip
                                  rcases hfin (col 24) with h24 | h24 | h24
                                  · exact e45 (h13.trans h24.symm)
                                  · skip
                                    rcases hfin (col 9) with h9 | h9 | h9
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · skip
                                        rcases hfin (col 33) with h33 | h33 | h33
                                        · exact e58 (h16.trans h33.symm)
                                        · exact e65 (h21.trans h33.symm)
                                        · skip
                                          rcases hfin (col 11) with h11 | h11 | h11
                                          · exact e29 (h9.trans h11.symm)
                                          · skip
                                            rcases hfin (col 36) with h36 | h36 | h36
                                            · skip
                                              rcases hfin (col 20) with h20 | h20 | h20
                                              · exact e64 (h20.trans h36.symm)
                                              · exact e63 (h20.trans h22.symm)
                                              · skip
                                                rcases hfin (col 14) with h14 | h14 | h14
                                                · exact e48 (h14.trans h16.symm)
                                                · exact e38 (h11.trans h14.symm)
                                                · exact e49 (h14.trans h20.symm)
                                            · exact e40 (h11.trans h36.symm)
                                            · exact e3 (h0.trans h36.symm)
                                          · exact e39 (h11.trans h33.symm)
                                      · exact e15 (h3.trans h21.symm)
                                    · exact e31 (h9.trans h24.symm)
                                    · exact e19 (h6.trans h9.symm)
                                  · exact e25 (h8.trans h24.symm)
                                · exact e47 (h13.trans h34.symm)
                                · exact e20 (h6.trans h13.symm)
                              · exact e28 (h8.trans h34.symm)
                            · exact e26 (h8.trans h25.symm)
                          · exact e27 (h8.trans h28.symm)
                    · exact e50 (h15.trans h31.symm)
                  · exact e9 (h2.trans h7.symm)
                  · skip
                    rcases hfin (col 8) with h8 | h8 | h8
                    · skip
                      rcases hfin (col 28) with h28 | h28 | h28
                      · exact e27 (h8.trans h28.symm)
                      · skip
                        rcases hfin (col 9) with h9 | h9 | h9
                        · skip
                          rcases hfin (col 10) with h10 | h10 | h10
                          · skip
                            rcases hfin (col 27) with h27 | h27 | h27
                            · exact e35 (h10.trans h27.symm)
                            · skip
                              rcases hfin (col 11) with h11 | h11 | h11
                              · exact e29 (h9.trans h11.symm)
                              · skip
                                rcases hfin (col 36) with h36 | h36 | h36
                                · skip
                                  rcases hfin (col 20) with h20 | h20 | h20
                                  · exact e64 (h20.trans h36.symm)
                                  · exact e63 (h20.trans h22.symm)
                                  · skip
                                    rcases hfin (col 14) with h14 | h14 | h14
                                    · exact e48 (h14.trans h16.symm)
                                    · exact e38 (h11.trans h14.symm)
                                    · exact e49 (h14.trans h20.symm)
                                · exact e40 (h11.trans h36.symm)
                                · exact e3 (h0.trans h36.symm)
                              · skip
                                rcases hfin (col 14) with h14 | h14 | h14
                                · exact e48 (h14.trans h16.symm)
                                · skip
                                  rcases hfin (col 33) with h33 | h33 | h33
                                  · exact e58 (h16.trans h33.symm)
                                  · skip
                                    rcases hfin (col 21) with h21 | h21 | h21
                                    · exact e30 (h9.trans h21.symm)
                                    · exact e65 (h21.trans h33.symm)
                                    · skip
                                      rcases hfin (col 37) with h37 | h37 | h37
                                      · skip
                                        rcases hfin (col 15) with h15 | h15 | h15
                                        · exact e51 (h15.trans h37.symm)
                                        · skip
                                          rcases hfin (col 3) with h3 | h3 | h3
                                          · exact e14 (h3.trans h16.symm)
                                          · exact e13 (h3.trans h15.symm)
                                          · exact e15 (h3.trans h21.symm)
                                        · exact e22 (h7.trans h15.symm)
                                      · exact e70 (h28.trans h37.symm)
                                      · exact e66 (h21.trans h37.symm)
                                  · exact e39 (h11.trans h33.symm)
                                · exact e38 (h11.trans h14.symm)
                            · exact e23 (h7.trans h27.symm)
                          · exact e36 (h10.trans h28.symm)
                          · skip
                            rcases hfin (col 25) with h25 | h25 | h25
                            · exact e26 (h8.trans h25.symm)
                            · skip
                              rcases hfin (col 26) with h26 | h26 | h26
                              · exact e55 (h16.trans h26.symm)
                              · skip
                                rcases hfin (col 11) with h11 | h11 | h11
                                · exact e29 (h9.trans h11.symm)
                                · skip
                                  rcases hfin (col 36) with h36 | h36 | h36
                                  · skip
                                    rcases hfin (col 20) with h20 | h20 | h20
                                    · exact e64 (h20.trans h36.symm)
                                    · exact e63 (h20.trans h22.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · exact e38 (h11.trans h14.symm)
                                      · exact e49 (h14.trans h20.symm)
                                  · exact e40 (h11.trans h36.symm)
                                  · exact e3 (h0.trans h36.symm)
                                · skip
                                  rcases hfin (col 14) with h14 | h14 | h14
                                  · exact e48 (h14.trans h16.symm)
                                  · skip
                                    rcases hfin (col 33) with h33 | h33 | h33
                                    · exact e58 (h16.trans h33.symm)
                                    · skip
                                      rcases hfin (col 21) with h21 | h21 | h21
                                      · exact e30 (h9.trans h21.symm)
                                      · exact e65 (h21.trans h33.symm)
                                      · skip
                                        rcases hfin (col 37) with h37 | h37 | h37
                                        · skip
                                          rcases hfin (col 15) with h15 | h15 | h15
                                          · exact e51 (h15.trans h37.symm)
                                          · skip
                                            rcases hfin (col 3) with h3 | h3 | h3
                                            · exact e14 (h3.trans h16.symm)
                                            · exact e13 (h3.trans h15.symm)
                                            · exact e15 (h3.trans h21.symm)
                                          · exact e22 (h7.trans h15.symm)
                                        · exact e70 (h28.trans h37.symm)
                                        · exact e66 (h21.trans h37.symm)
                                    · exact e39 (h11.trans h33.symm)
                                  · exact e38 (h11.trans h14.symm)
                              · exact e34 (h10.trans h26.symm)
                            · exact e33 (h10.trans h25.symm)
                        · skip
                          rcases hfin (col 24) with h24 | h24 | h24
                          · exact e25 (h8.trans h24.symm)
                          · exact e31 (h9.trans h24.symm)
                          · skip
                            rcases hfin (col 37) with h37 | h37 | h37
                            · skip
                              rcases hfin (col 15) with h15 | h15 | h15
                              · exact e51 (h15.trans h37.symm)
                              · skip
                                rcases hfin (col 21) with h21 | h21 | h21
                                · exact e66 (h21.trans h37.symm)
                                · exact e30 (h9.trans h21.symm)
                                · skip
                                  rcases hfin (col 3) with h3 | h3 | h3
                                  · exact e14 (h3.trans h16.symm)
                                  · exact e13 (h3.trans h15.symm)
                                  · exact e15 (h3.trans h21.symm)
                              · exact e22 (h7.trans h15.symm)
                            · exact e70 (h28.trans h37.symm)
                            · exact e68 (h24.trans h37.symm)
                        · exact e19 (h6.trans h9.symm)
                      · exact e24 (h7.trans h28.symm)
                    · skip
                      rcases hfin (col 28) with h28 | h28 | h28
                      · skip
                        rcases hfin (col 25) with h25 | h25 | h25
                        · exact e54 (h16.trans h25.symm)
                        · exact e26 (h8.trans h25.symm)
                        · skip
                          rcases hfin (col 10) with h10 | h10 | h10
                          · exact e36 (h10.trans h28.symm)
                          · skip
                            rcases hfin (col 27) with h27 | h27 | h27
                            · skip
                              rcases hfin (col 12) with h12 | h12 | h12
                              · exact e44 (h12.trans h27.symm)
                              · exact e42 (h12.trans h22.symm)
                              · skip
                                rcases hfin (col 26) with h26 | h26 | h26
                                · exact e55 (h16.trans h26.symm)
                                · exact e34 (h10.trans h26.symm)
                                · exact e43 (h12.trans h26.symm)
                            · exact e35 (h10.trans h27.symm)
                            · exact e23 (h7.trans h27.symm)
                          · exact e33 (h10.trans h25.symm)
                      · exact e27 (h8.trans h28.symm)
                      · exact e24 (h7.trans h28.symm)
                    · skip
                      rcases hfin (col 25) with h25 | h25 | h25
                      · exact e54 (h16.trans h25.symm)
                      · skip
                        rcases hfin (col 34) with h34 | h34 | h34
                        · exact e59 (h16.trans h34.symm)
                        · skip
                          rcases hfin (col 13) with h13 | h13 | h13
                          · skip
                            rcases hfin (col 24) with h24 | h24 | h24
                            · exact e45 (h13.trans h24.symm)
                            · skip
                              rcases hfin (col 9) with h9 | h9 | h9
                              · skip
                                rcases hfin (col 10) with h10 | h10 | h10
                                · skip
                                  rcases hfin (col 27) with h27 | h27 | h27
                                  · exact e35 (h10.trans h27.symm)
                                  · skip
                                    rcases hfin (col 28) with h28 | h28 | h28
                                    · exact e36 (h10.trans h28.symm)
                                    · skip
                                      rcases hfin (col 11) with h11 | h11 | h11
                                      · exact e29 (h9.trans h11.symm)
                                      · skip
                                        rcases hfin (col 36) with h36 | h36 | h36
                                        · skip
                                          rcases hfin (col 20) with h20 | h20 | h20
                                          · exact e64 (h20.trans h36.symm)
                                          · exact e63 (h20.trans h22.symm)
                                          · skip
                                            rcases hfin (col 14) with h14 | h14 | h14
                                            · exact e48 (h14.trans h16.symm)
                                            · exact e38 (h11.trans h14.symm)
                                            · exact e49 (h14.trans h20.symm)
                                        · exact e40 (h11.trans h36.symm)
                                        · exact e3 (h0.trans h36.symm)
                                      · skip
                                        rcases hfin (col 14) with h14 | h14 | h14
                                        · exact e48 (h14.trans h16.symm)
                                        · skip
                                          rcases hfin (col 33) with h33 | h33 | h33
                                          · exact e58 (h16.trans h33.symm)
                                          · skip
                                            rcases hfin (col 21) with h21 | h21 | h21
                                            · exact e30 (h9.trans h21.symm)
                                            · exact e65 (h21.trans h33.symm)
                                            · skip
                                              rcases hfin (col 37) with h37 | h37 | h37
                                              · skip
                                                rcases hfin (col 15) with h15 | h15 | h15
                                                · exact e51 (h15.trans h37.symm)
                                                · skip
                                                  rcases hfin (col 3) with h3 | h3 | h3
                                                  · exact e14 (h3.trans h16.symm)
                                                  · exact e13 (h3.trans h15.symm)
                                                  · exact e15 (h3.trans h21.symm)
                                                · exact e22 (h7.trans h15.symm)
                                              · exact e68 (h24.trans h37.symm)
                                              · exact e66 (h21.trans h37.symm)
                                          · exact e39 (h11.trans h33.symm)
                                        · exact e38 (h11.trans h14.symm)
                                    · exact e24 (h7.trans h28.symm)
                                  · exact e23 (h7.trans h27.symm)
                                · exact e33 (h10.trans h25.symm)
                                · skip
                                  rcases hfin (col 26) with h26 | h26 | h26
                                  · exact e55 (h16.trans h26.symm)
                                  · skip
                                    rcases hfin (col 11) with h11 | h11 | h11
                                    · exact e29 (h9.trans h11.symm)
                                    · skip
                                      rcases hfin (col 36) with h36 | h36 | h36
                                      · skip
                                        rcases hfin (col 20) with h20 | h20 | h20
                                        · exact e64 (h20.trans h36.symm)
                                        · exact e63 (h20.trans h22.symm)
                                        · skip
                                          rcases hfin (col 14) with h14 | h14 | h14
                                          · exact e48 (h14.trans h16.symm)
                                          · exact e38 (h11.trans h14.symm)
                                          · exact e49 (h14.trans h20.symm)
                                      · exact e40 (h11.trans h36.symm)
                                      · exact e3 (h0.trans h36.symm)
                                    · skip
                                      rcases hfin (col 14) with h14 | h14 | h14
                                      · exact e48 (h14.trans h16.symm)
                                      · skip
                                        rcases hfin (col 33) with h33 | h33 | h33
                                        · exact e58 (h16.trans h33.symm)
                                        · skip
                                          rcases hfin (col 21) with h21 | h21 | h21
                                          · exact e30 (h9.trans h21.symm)
                                          · exact e65 (h21.trans h33.symm)
                                          · skip
                                            rcases hfin (col 37) with h37 | h37 | h37
                                            · skip
                                              rcases hfin (col 15) with h15 | h15 | h15
                                              · exact e51 (h15.trans h37.symm)
                                              · skip
                                                rcases hfin (col 3) with h3 | h3 | h3
                                                · exact e14 (h3.trans h16.symm)
                                                · exact e13 (h3.trans h15.symm)
                                                · exact e15 (h3.trans h21.symm)
                                              · exact e22 (h7.trans h15.symm)
                                            · exact e68 (h24.trans h37.symm)
                                            · exact e66 (h21.trans h37.symm)
                                        · exact e39 (h11.trans h33.symm)
                                      · exact e38 (h11.trans h14.symm)
                                  · exact e34 (h10.trans h26.symm)
                              · exact e31 (h9.trans h24.symm)
                              · exact e19 (h6.trans h9.symm)
                            · exact e25 (h8.trans h24.symm)
                          · exact e47 (h13.trans h34.symm)
                          · exact e20 (h6.trans h13.symm)
                        · exact e28 (h8.trans h34.symm)
                      · exact e26 (h8.trans h25.symm)
          · exact e0 (h0.trans h4.symm)
    · skip
      rcases hfin (col 23) with h23 | h23 | h23
      · exact e53 (h16.trans h23.symm)
      · skip
        rcases hfin (col 35) with h35 | h35 | h35
        · skip
          rcases hfin (col 29) with h29 | h29 | h29
          · exact e71 (h29.trans h35.symm)
          · skip
            rcases hfin (col 19) with h19 | h19 | h19
            · skip
              rcases hfin (col 12) with h12 | h12 | h12
              · exact e41 (h12.trans h19.symm)
              · exact e42 (h12.trans h22.symm)
              · skip
                rcases hfin (col 20) with h20 | h20 | h20
                · exact e61 (h19.trans h20.symm)
                · exact e63 (h20.trans h22.symm)
                · skip
                  rcases hfin (col 27) with h27 | h27 | h27
                  · skip
                    rcases hfin (col 7) with h7 | h7 | h7
                    · exact e23 (h7.trans h27.symm)
                    · skip
                      rcases hfin (col 14) with h14 | h14 | h14
                      · exact e48 (h14.trans h16.symm)
                      · skip
                        rcases hfin (col 26) with h26 | h26 | h26
                        · exact e55 (h16.trans h26.symm)
                        · skip
                          rcases hfin (col 10) with h10 | h10 | h10
                          · exact e35 (h10.trans h27.symm)
                          · exact e34 (h10.trans h26.symm)
                          · skip
                            rcases hfin (col 28) with h28 | h28 | h28
                            · skip
                              rcases hfin (col 25) with h25 | h25 | h25
                              · exact e54 (h16.trans h25.symm)
                              · skip
                                rcases hfin (col 8) with h8 | h8 | h8
                                · exact e27 (h8.trans h28.symm)
                                · exact e26 (h8.trans h25.symm)
                                · skip
                                  rcases hfin (col 31) with h31 | h31 | h31
                                  · exact e57 (h16.trans h31.symm)
                                  · skip
                                    rcases hfin (col 34) with h34 | h34 | h34
                                    · exact e59 (h16.trans h34.symm)
                                    · skip
                                      rcases hfin (col 4) with h4 | h4 | h4
                                      · skip
                                        rcases hfin (col 6) with h6 | h6 | h6
                                        · exact e16 (h4.trans h6.symm)
                                        · skip
                                          rcases hfin (col 36) with h36 | h36 | h36
                                          · skip
                                            rcases hfin (col 11) with h11 | h11 | h11
                                            · exact e40 (h11.trans h36.symm)
                                            · exact e38 (h11.trans h14.symm)
                                            · skip
                                              rcases hfin (col 9) with h9 | h9 | h9
                                              · skip
                                                rcases hfin (col 24) with h24 | h24 | h24
                                                · exact e31 (h9.trans h24.symm)
                                                · skip
                                                  rcases hfin (col 37) with h37 | h37 | h37
                                                  · exact e70 (h28.trans h37.symm)
                                                  · exact e68 (h24.trans h37.symm)
                                                  · skip
                                                    rcases hfin (col 15) with h15 | h15 | h15
                                                    · skip
                                                      rcases hfin (col 21) with h21 | h21 | h21
                                                      · exact e30 (h9.trans h21.symm)
                                                      · skip
                                                        rcases hfin (col 33) with h33 | h33 | h33
                                                        · exact e58 (h16.trans h33.symm)
                                                        · exact e65 (h21.trans h33.symm)
                                                        · exact e39 (h11.trans h33.symm)
                                                      · exact e66 (h21.trans h37.symm)
                                                    · exact e22 (h7.trans h15.symm)
                                                    · exact e51 (h15.trans h37.symm)
                                                · exact e25 (h8.trans h24.symm)
                                              · exact e19 (h6.trans h9.symm)
                                              · exact e29 (h9.trans h11.symm)
                                          · exact e21 (h6.trans h36.symm)
                                          · exact e3 (h0.trans h36.symm)
                                        · skip
                                          rcases hfin (col 13) with h13 | h13 | h13
                                          · skip
                                            rcases hfin (col 24) with h24 | h24 | h24
                                            · exact e45 (h13.trans h24.symm)
                                            · skip
                                              rcases hfin (col 9) with h9 | h9 | h9
                                              · skip
                                                rcases hfin (col 11) with h11 | h11 | h11
                                                · exact e29 (h9.trans h11.symm)
                                                · exact e38 (h11.trans h14.symm)
                                                · skip
                                                  rcases hfin (col 37) with h37 | h37 | h37
                                                  · exact e70 (h28.trans h37.symm)
                                                  · exact e68 (h24.trans h37.symm)
                                                  · skip
                                                    rcases hfin (col 15) with h15 | h15 | h15
                                                    · skip
                                                      rcases hfin (col 21) with h21 | h21 | h21
                                                      · exact e30 (h9.trans h21.symm)
                                                      · skip
                                                        rcases hfin (col 33) with h33 | h33 | h33
                                                        · exact e58 (h16.trans h33.symm)
                                                        · exact e65 (h21.trans h33.symm)
                                                        · exact e39 (h11.trans h33.symm)
                                                      · exact e66 (h21.trans h37.symm)
                                                    · exact e22 (h7.trans h15.symm)
                                                    · exact e51 (h15.trans h37.symm)
                                              · exact e31 (h9.trans h24.symm)
                                              · exact e19 (h6.trans h9.symm)
                                            · exact e25 (h8.trans h24.symm)
                                          · exact e47 (h13.trans h34.symm)
                                          · exact e20 (h6.trans h13.symm)
                                      · skip
                                        rcases hfin (col 1) with h1 | h1 | h1
                                        · exact e6 (h1.trans h16.symm)
                                        · exact e4 (h1.trans h4.symm)
                                        · skip
                                          rcases hfin (col 30) with h30 | h30 | h30
                                          · exact e56 (h16.trans h30.symm)
                                          · exact e17 (h4.trans h30.symm)
                                          · skip
                                            rcases hfin (col 13) with h13 | h13 | h13
                                            · skip
                                              rcases hfin (col 6) with h6 | h6 | h6
                                              · exact e20 (h6.trans h13.symm)
                                              · exact e16 (h4.trans h6.symm)
                                              · skip
                                                rcases hfin (col 24) with h24 | h24 | h24
                                                · exact e45 (h13.trans h24.symm)
                                                · skip
                                                  rcases hfin (col 9) with h9 | h9 | h9
                                                  · skip
                                                    rcases hfin (col 11) with h11 | h11 | h11
                                                    · exact e29 (h9.trans h11.symm)
                                                    · exact e38 (h11.trans h14.symm)
                                                    · skip
                                                      rcases hfin (col 37) with h37 | h37 | h37
                                                      · exact e70 (h28.trans h37.symm)
                                                      · exact e68 (h24.trans h37.symm)
                                                      · skip
                                                        rcases hfin (col 15) with h15 | h15 | h15
                                                        · skip
                                                          rcases hfin (col 21) with h21 | h21 | h21
                                                          · exact e30 (h9.trans h21.symm)
                                                          · skip
                                                            rcases hfin (col 33) with h33 | h33 | h33
                                                            · exact e58 (h16.trans h33.symm)
                                                            · exact e65 (h21.trans h33.symm)
                                                            · exact e39 (h11.trans h33.symm)
                                                          · exact e66 (h21.trans h37.symm)
                                                        · exact e22 (h7.trans h15.symm)
                                                        · exact e51 (h15.trans h37.symm)
                                                  · exact e31 (h9.trans h24.symm)
                                                  · exact e19 (h6.trans h9.symm)
                                                · exact e25 (h8.trans h24.symm)
                                            · exact e47 (h13.trans h34.symm)
                                            · exact e46 (h13.trans h30.symm)
                                      · exact e0 (h0.trans h4.symm)
                                    · exact e28 (h8.trans h34.symm)
                                  · exact e12 (h2.trans h31.symm)
                              · exact e33 (h10.trans h25.symm)
                            · exact e24 (h7.trans h28.symm)
                            · exact e36 (h10.trans h28.symm)
                        · exact e43 (h12.trans h26.symm)
                      · exact e49 (h14.trans h20.symm)
                    · exact e9 (h2.trans h7.symm)
                  · exact e69 (h27.trans h29.symm)
                  · exact e44 (h12.trans h27.symm)
            · exact e62 (h19.trans h29.symm)
            · exact e1 (h0.trans h19.symm)
          · exact e11 (h2.trans h29.symm)
        · exact e67 (h23.trans h35.symm)
        · exact e2 (h0.trans h35.symm)
      · exact e10 (h2.trans h23.symm)

end PEqualNP.Outside.L_lib_27452_aux

theorem PEqualNP.Outside.L_lib_27452 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 19), (0, 35), (0, 36), (1, 4), (1, 5), (1, 16), (1, 18), (1, 35), (2, 7), (2, 23), (2, 29), (2, 31), (3, 15), (3, 16), (3, 21), (4, 6), (4, 30), (5, 18), (6, 9), (6, 13), (6, 36), (7, 15), (7, 27), (7, 28), (8, 24), (8, 25), (8, 28), (8, 34), (9, 11), (9, 21), (9, 24), (10, 17), (10, 25), (10, 26), (10, 27), (10, 28), (10, 32), (11, 14), (11, 33), (11, 36), (12, 19), (12, 22), (12, 26), (12, 27), (13, 24), (13, 30), (13, 34), (14, 16), (14, 20), (15, 31), (15, 37), (16, 22), (16, 23), (16, 25), (16, 26), (16, 30), (16, 31), (16, 33), (16, 34), (17, 32), (19, 20), (19, 29), (20, 22), (20, 36), (21, 33), (21, 37), (23, 35), (24, 37), (27, 29), (28, 37), (29, 35)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hne : col 16 ≠ col 22 := hcol (16, 22) (by simp)
  obtain ⟨hinj, h0, h1⟩ := PEqualNP.Outside.L_lib_27452_aux.fprop _ _ hne
  exact PEqualNP.Outside.L_lib_27452_aux.key (fun n => PEqualNP.Outside.L_lib_27452_aux.f (col 16) (col 22) (col n))
    (fun e he h => hcol e he (hinj _ _ h)) h0 h1
