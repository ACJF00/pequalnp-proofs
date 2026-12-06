import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27369_aux
theorem f3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
end PEqualNP.Outside.L_lib_27369_aux

open PEqualNP.Outside.L_lib_27369_aux in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27369 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 18), (0, 19), (0, 27), (1, 2), (1, 25), (1, 26), (1, 28), (2, 10), (2, 17), (2, 30), (3, 5), (3, 8), (4, 12), (4, 21), (4, 23), (4, 24), (5, 15), (5, 27), (6, 10), (6, 17), (6, 22), (6, 29), (7, 11), (7, 14), (7, 16), (7, 19), (8, 11), (8, 15), (8, 19), (9, 11), (9, 15), (9, 18), (9, 27), (10, 11), (11, 13), (11, 20), (11, 22), (11, 23), (11, 24), (11, 25), (11, 26), (12, 20), (12, 25), (12, 28), (13, 17), (13, 29), (14, 16), (14, 18), (14, 19), (16, 18), (16, 30), (17, 26), (20, 21), (21, 22), (21, 29), (23, 28), (24, 29), (28, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨c, h⟩
  subst hE
  have e0 : c 0 ≠ c 3 := h (0, 3) (by simp)
  have e1 : c 0 ≠ c 18 := h (0, 18) (by simp)
  have e2 : c 0 ≠ c 19 := h (0, 19) (by simp)
  have e3 : c 0 ≠ c 27 := h (0, 27) (by simp)
  have e4 : c 1 ≠ c 2 := h (1, 2) (by simp)
  have e5 : c 1 ≠ c 25 := h (1, 25) (by simp)
  have e6 : c 1 ≠ c 26 := h (1, 26) (by simp)
  have e7 : c 1 ≠ c 28 := h (1, 28) (by simp)
  have e8 : c 2 ≠ c 10 := h (2, 10) (by simp)
  have e9 : c 2 ≠ c 17 := h (2, 17) (by simp)
  have e10 : c 2 ≠ c 30 := h (2, 30) (by simp)
  have e11 : c 3 ≠ c 5 := h (3, 5) (by simp)
  have e12 : c 3 ≠ c 8 := h (3, 8) (by simp)
  have e13 : c 4 ≠ c 12 := h (4, 12) (by simp)
  have e14 : c 4 ≠ c 21 := h (4, 21) (by simp)
  have e15 : c 4 ≠ c 23 := h (4, 23) (by simp)
  have e16 : c 4 ≠ c 24 := h (4, 24) (by simp)
  have e17 : c 5 ≠ c 15 := h (5, 15) (by simp)
  have e18 : c 5 ≠ c 27 := h (5, 27) (by simp)
  have e19 : c 6 ≠ c 10 := h (6, 10) (by simp)
  have e20 : c 6 ≠ c 17 := h (6, 17) (by simp)
  have e21 : c 6 ≠ c 22 := h (6, 22) (by simp)
  have e22 : c 6 ≠ c 29 := h (6, 29) (by simp)
  have e23 : c 7 ≠ c 11 := h (7, 11) (by simp)
  have e24 : c 7 ≠ c 14 := h (7, 14) (by simp)
  have e25 : c 7 ≠ c 16 := h (7, 16) (by simp)
  have e26 : c 7 ≠ c 19 := h (7, 19) (by simp)
  have e27 : c 8 ≠ c 11 := h (8, 11) (by simp)
  have e28 : c 8 ≠ c 15 := h (8, 15) (by simp)
  have e29 : c 8 ≠ c 19 := h (8, 19) (by simp)
  have e30 : c 9 ≠ c 11 := h (9, 11) (by simp)
  have e31 : c 9 ≠ c 15 := h (9, 15) (by simp)
  have e32 : c 9 ≠ c 18 := h (9, 18) (by simp)
  have e33 : c 9 ≠ c 27 := h (9, 27) (by simp)
  have e34 : c 10 ≠ c 11 := h (10, 11) (by simp)
  have e35 : c 11 ≠ c 13 := h (11, 13) (by simp)
  have e36 : c 11 ≠ c 20 := h (11, 20) (by simp)
  have e37 : c 11 ≠ c 22 := h (11, 22) (by simp)
  have e38 : c 11 ≠ c 23 := h (11, 23) (by simp)
  have e39 : c 11 ≠ c 24 := h (11, 24) (by simp)
  have e40 : c 11 ≠ c 25 := h (11, 25) (by simp)
  have e41 : c 11 ≠ c 26 := h (11, 26) (by simp)
  have e42 : c 12 ≠ c 20 := h (12, 20) (by simp)
  have e43 : c 12 ≠ c 25 := h (12, 25) (by simp)
  have e44 : c 12 ≠ c 28 := h (12, 28) (by simp)
  have e45 : c 13 ≠ c 17 := h (13, 17) (by simp)
  have e46 : c 13 ≠ c 29 := h (13, 29) (by simp)
  have e47 : c 14 ≠ c 16 := h (14, 16) (by simp)
  have e48 : c 14 ≠ c 18 := h (14, 18) (by simp)
  have e49 : c 14 ≠ c 19 := h (14, 19) (by simp)
  have e50 : c 16 ≠ c 18 := h (16, 18) (by simp)
  have e51 : c 16 ≠ c 30 := h (16, 30) (by simp)
  have e52 : c 17 ≠ c 26 := h (17, 26) (by simp)
  have e53 : c 20 ≠ c 21 := h (20, 21) (by simp)
  have e54 : c 21 ≠ c 22 := h (21, 22) (by simp)
  have e55 : c 21 ≠ c 29 := h (21, 29) (by simp)
  have e56 : c 23 ≠ c 28 := h (23, 28) (by simp)
  have e57 : c 24 ≠ c 29 := h (24, 29) (by simp)
  have e58 : c 28 ≠ c 30 := h (28, 30) (by simp)
  rcases f3 (c 11) with h11 | h11 | h11
  · rcases f3 (c 10) with h10 | h10 | h10
    · exact e34 (h10.trans h11.symm)
    · rcases f3 (c 6) with h6 | h6 | h6
      · rcases f3 (c 17) with h17 | h17 | h17
        · exact e20 (h6.trans h17.symm)
        · rcases f3 (c 13) with h13 | h13 | h13
          · exact e35 (h11.trans h13.symm)
          · exact e45 (h13.trans h17.symm)
          · rcases f3 (c 26) with h26 | h26 | h26
            · exact e41 (h11.trans h26.symm)
            · exact e52 (h17.trans h26.symm)
            · rcases f3 (c 29) with h29 | h29 | h29
              · exact e22 (h6.trans h29.symm)
              · rcases f3 (c 24) with h24 | h24 | h24
                · exact e39 (h11.trans h24.symm)
                · exact e57 (h24.trans h29.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · rcases f3 (c 21) with h21 | h21 | h21
                    · exact e14 (h4.trans h21.symm)
                    · exact e55 (h21.trans h29.symm)
                    · rcases f3 (c 20) with h20 | h20 | h20
                      · exact e36 (h11.trans h20.symm)
                      · rcases f3 (c 12) with h12 | h12 | h12
                        · exact e13 (h4.trans h12.symm)
                        · exact e42 (h12.trans h20.symm)
                        · rcases f3 (c 22) with h22 | h22 | h22
                          · exact e21 (h6.trans h22.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e40 (h11.trans h25.symm)
                            · rcases f3 (c 1) with h1 | h1 | h1
                              · rcases f3 (c 2) with h2 | h2 | h2
                                · exact e4 (h1.trans h2.symm)
                                · exact e8 (h2.trans h10.symm)
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · exact e7 (h1.trans h28.symm)
                                  · rcases f3 (c 23) with h23 | h23 | h23
                                    · exact e15 (h4.trans h23.symm)
                                    · exact e56 (h23.trans h28.symm)
                                    · rcases f3 (c 30) with h30 | h30 | h30
                                      · rcases f3 (c 7) with h7 | h7 | h7
                                        · exact e23 (h7.trans h11.symm)
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · exact e51 (h16.trans h30.symm)
                                          · exact e25 (h7.trans h16.symm)
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · exact e48 (h14.trans h18.symm)
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · exact e30 (h9.trans h11.symm)
                                                · exact e32 (h9.trans h18.symm)
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · exact e49 (h14.trans h19.symm)
                                                  · exact e26 (h7.trans h19.symm)
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · exact e27 (h8.trans h11.symm)
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · exact e0 (h0.trans h3.symm)
                                                        · exact e12 (h3.trans h8.symm)
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · exact e17 (h5.trans h15.symm)
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e3 (h0.trans h27.symm)
                                                              · exact e18 (h5.trans h27.symm)
                                                              · exact e33 (h9.trans h27.symm)
                                                            · exact e11 (h3.trans h5.symm)
                                                          · exact e28 (h8.trans h15.symm)
                                                          · exact e31 (h9.trans h15.symm)
                                                      · exact e29 (h8.trans h19.symm)
                                                    · exact e1 (h0.trans h18.symm)
                                                    · exact e2 (h0.trans h19.symm)
                                              · exact e50 (h16.trans h18.symm)
                                            · exact e24 (h7.trans h14.symm)
                                            · exact e47 (h14.trans h16.symm)
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · exact e51 (h16.trans h30.symm)
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · exact e48 (h14.trans h18.symm)
                                              · exact e50 (h16.trans h18.symm)
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · exact e30 (h9.trans h11.symm)
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · exact e49 (h14.trans h19.symm)
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · exact e27 (h8.trans h11.symm)
                                                      · exact e29 (h8.trans h19.symm)
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · exact e0 (h0.trans h3.symm)
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · exact e17 (h5.trans h15.symm)
                                                            · exact e11 (h3.trans h5.symm)
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e3 (h0.trans h27.symm)
                                                              · exact e33 (h9.trans h27.symm)
                                                              · exact e18 (h5.trans h27.symm)
                                                          · exact e31 (h9.trans h15.symm)
                                                          · exact e28 (h8.trans h15.symm)
                                                        · exact e12 (h3.trans h8.symm)
                                                    · exact e2 (h0.trans h19.symm)
                                                    · exact e1 (h0.trans h18.symm)
                                                  · exact e26 (h7.trans h19.symm)
                                                · exact e32 (h9.trans h18.symm)
                                            · exact e47 (h14.trans h16.symm)
                                            · exact e24 (h7.trans h14.symm)
                                          · exact e25 (h7.trans h16.symm)
                                      · exact e58 (h28.trans h30.symm)
                                      · exact e10 (h2.trans h30.symm)
                                  · exact e44 (h12.trans h28.symm)
                              · exact e5 (h1.trans h25.symm)
                              · exact e6 (h1.trans h26.symm)
                            · exact e43 (h12.trans h25.symm)
                          · exact e54 (h21.trans h22.symm)
                      · exact e53 (h20.trans h21.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e38 (h11.trans h23.symm)
                    · exact e15 (h4.trans h23.symm)
                    · rcases f3 (c 7) with h7 | h7 | h7
                      · exact e23 (h7.trans h11.symm)
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · exact e4 (h1.trans h2.symm)
                          · exact e8 (h2.trans h10.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e7 (h1.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · exact e58 (h28.trans h30.symm)
                              · exact e10 (h2.trans h30.symm)
                            · exact e56 (h23.trans h28.symm)
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · exact e40 (h11.trans h25.symm)
                          · exact e5 (h1.trans h25.symm)
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e44 (h12.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                            · exact e13 (h4.trans h12.symm)
                            · exact e43 (h12.trans h25.symm)
                        · exact e6 (h1.trans h26.symm)
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · exact e4 (h1.trans h2.symm)
                          · exact e8 (h2.trans h10.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e7 (h1.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e25 (h7.trans h16.symm)
                              · exact e58 (h28.trans h30.symm)
                              · exact e10 (h2.trans h30.symm)
                            · exact e56 (h23.trans h28.symm)
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · exact e40 (h11.trans h25.symm)
                          · exact e5 (h1.trans h25.symm)
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e44 (h12.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                            · exact e13 (h4.trans h12.symm)
                            · exact e43 (h12.trans h25.symm)
                        · exact e6 (h1.trans h26.symm)
                  · exact e16 (h4.trans h24.symm)
              · exact e46 (h13.trans h29.symm)
        · rcases f3 (c 2) with h2 | h2 | h2
          · rcases f3 (c 13) with h13 | h13 | h13
            · exact e35 (h11.trans h13.symm)
            · rcases f3 (c 26) with h26 | h26 | h26
              · exact e41 (h11.trans h26.symm)
              · rcases f3 (c 1) with h1 | h1 | h1
                · exact e4 (h1.trans h2.symm)
                · exact e6 (h1.trans h26.symm)
                · rcases f3 (c 25) with h25 | h25 | h25
                  · exact e40 (h11.trans h25.symm)
                  · rcases f3 (c 29) with h29 | h29 | h29
                    · exact e22 (h6.trans h29.symm)
                    · exact e46 (h13.trans h29.symm)
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · exact e39 (h11.trans h24.symm)
                      · rcases f3 (c 4) with h4 | h4 | h4
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e13 (h4.trans h12.symm)
                          · exact e43 (h12.trans h25.symm)
                          · rcases f3 (c 20) with h20 | h20 | h20
                            · exact e36 (h11.trans h20.symm)
                            · rcases f3 (c 21) with h21 | h21 | h21
                              · exact e14 (h4.trans h21.symm)
                              · exact e53 (h20.trans h21.symm)
                              · exact e55 (h21.trans h29.symm)
                            · exact e42 (h12.trans h20.symm)
                        · exact e16 (h4.trans h24.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · rcases f3 (c 23) with h23 | h23 | h23
                            · exact e38 (h11.trans h23.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e44 (h12.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                            · exact e15 (h4.trans h23.symm)
                          · exact e43 (h12.trans h25.symm)
                          · exact e13 (h4.trans h12.symm)
                      · exact e57 (h24.trans h29.symm)
                  · exact e5 (h1.trans h25.symm)
              · exact e52 (h17.trans h26.symm)
            · exact e45 (h13.trans h17.symm)
          · exact e8 (h2.trans h10.symm)
          · exact e9 (h2.trans h17.symm)
      · exact e19 (h6.trans h10.symm)
      · rcases f3 (c 22) with h22 | h22 | h22
        · exact e37 (h11.trans h22.symm)
        · rcases f3 (c 21) with h21 | h21 | h21
          · rcases f3 (c 29) with h29 | h29 | h29
            · exact e55 (h21.trans h29.symm)
            · rcases f3 (c 13) with h13 | h13 | h13
              · exact e35 (h11.trans h13.symm)
              · exact e46 (h13.trans h29.symm)
              · rcases f3 (c 24) with h24 | h24 | h24
                · exact e39 (h11.trans h24.symm)
                · exact e57 (h24.trans h29.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · exact e14 (h4.trans h21.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e38 (h11.trans h23.symm)
                    · exact e15 (h4.trans h23.symm)
                    · rcases f3 (c 2) with h2 | h2 | h2
                      · rcases f3 (c 17) with h17 | h17 | h17
                        · exact e9 (h2.trans h17.symm)
                        · rcases f3 (c 26) with h26 | h26 | h26
                          · exact e41 (h11.trans h26.symm)
                          · exact e52 (h17.trans h26.symm)
                          · rcases f3 (c 1) with h1 | h1 | h1
                            · exact e4 (h1.trans h2.symm)
                            · rcases f3 (c 25) with h25 | h25 | h25
                              · exact e40 (h11.trans h25.symm)
                              · exact e5 (h1.trans h25.symm)
                              · rcases f3 (c 12) with h12 | h12 | h12
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · exact e44 (h12.trans h28.symm)
                                  · exact e7 (h1.trans h28.symm)
                                  · exact e56 (h23.trans h28.symm)
                                · exact e13 (h4.trans h12.symm)
                                · exact e43 (h12.trans h25.symm)
                            · exact e6 (h1.trans h26.symm)
                        · exact e20 (h6.trans h17.symm)
                      · exact e8 (h2.trans h10.symm)
                      · rcases f3 (c 7) with h7 | h7 | h7
                        · exact e23 (h7.trans h11.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e7 (h1.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · exact e58 (h28.trans h30.symm)
                              · exact e10 (h2.trans h30.symm)
                            · exact e56 (h23.trans h28.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e40 (h11.trans h25.symm)
                            · exact e5 (h1.trans h25.symm)
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e44 (h12.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                              · exact e13 (h4.trans h12.symm)
                              · exact e43 (h12.trans h25.symm)
                          · exact e4 (h1.trans h2.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e7 (h1.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e25 (h7.trans h16.symm)
                              · exact e58 (h28.trans h30.symm)
                              · exact e10 (h2.trans h30.symm)
                            · exact e56 (h23.trans h28.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e40 (h11.trans h25.symm)
                            · exact e5 (h1.trans h25.symm)
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e44 (h12.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                              · exact e13 (h4.trans h12.symm)
                              · exact e43 (h12.trans h25.symm)
                          · exact e4 (h1.trans h2.symm)
                  · exact e16 (h4.trans h24.symm)
            · exact e22 (h6.trans h29.symm)
          · exact e54 (h21.trans h22.symm)
          · rcases f3 (c 20) with h20 | h20 | h20
            · exact e36 (h11.trans h20.symm)
            · rcases f3 (c 2) with h2 | h2 | h2
              · rcases f3 (c 17) with h17 | h17 | h17
                · exact e9 (h2.trans h17.symm)
                · rcases f3 (c 13) with h13 | h13 | h13
                  · exact e35 (h11.trans h13.symm)
                  · exact e45 (h13.trans h17.symm)
                  · rcases f3 (c 26) with h26 | h26 | h26
                    · exact e41 (h11.trans h26.symm)
                    · exact e52 (h17.trans h26.symm)
                    · rcases f3 (c 1) with h1 | h1 | h1
                      · exact e4 (h1.trans h2.symm)
                      · rcases f3 (c 25) with h25 | h25 | h25
                        · exact e40 (h11.trans h25.symm)
                        · exact e5 (h1.trans h25.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · rcases f3 (c 4) with h4 | h4 | h4
                            · exact e13 (h4.trans h12.symm)
                            · rcases f3 (c 23) with h23 | h23 | h23
                              · exact e38 (h11.trans h23.symm)
                              · exact e15 (h4.trans h23.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e44 (h12.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                            · exact e14 (h4.trans h21.symm)
                          · exact e42 (h12.trans h20.symm)
                          · exact e43 (h12.trans h25.symm)
                      · exact e6 (h1.trans h26.symm)
                · exact e20 (h6.trans h17.symm)
              · exact e8 (h2.trans h10.symm)
              · rcases f3 (c 12) with h12 | h12 | h12
                · rcases f3 (c 4) with h4 | h4 | h4
                  · exact e13 (h4.trans h12.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e38 (h11.trans h23.symm)
                    · exact e15 (h4.trans h23.symm)
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · exact e39 (h11.trans h24.symm)
                      · exact e16 (h4.trans h24.symm)
                      · rcases f3 (c 28) with h28 | h28 | h28
                        · exact e44 (h12.trans h28.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · rcases f3 (c 30) with h30 | h30 | h30
                            · rcases f3 (c 7) with h7 | h7 | h7
                              · exact e23 (h7.trans h11.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e25 (h7.trans h16.symm)
                            · exact e58 (h28.trans h30.symm)
                            · exact e10 (h2.trans h30.symm)
                          · exact e7 (h1.trans h28.symm)
                          · exact e4 (h1.trans h2.symm)
                        · exact e56 (h23.trans h28.symm)
                  · exact e14 (h4.trans h21.symm)
                · exact e42 (h12.trans h20.symm)
                · rcases f3 (c 25) with h25 | h25 | h25
                  · exact e40 (h11.trans h25.symm)
                  · rcases f3 (c 1) with h1 | h1 | h1
                    · rcases f3 (c 28) with h28 | h28 | h28
                      · exact e7 (h1.trans h28.symm)
                      · rcases f3 (c 23) with h23 | h23 | h23
                        · exact e38 (h11.trans h23.symm)
                        · exact e56 (h23.trans h28.symm)
                        · rcases f3 (c 30) with h30 | h30 | h30
                          · rcases f3 (c 7) with h7 | h7 | h7
                            · exact e23 (h7.trans h11.symm)
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · exact e51 (h16.trans h30.symm)
                              · exact e25 (h7.trans h16.symm)
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · exact e48 (h14.trans h18.symm)
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · exact e30 (h9.trans h11.symm)
                                    · exact e32 (h9.trans h18.symm)
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · exact e49 (h14.trans h19.symm)
                                      · exact e26 (h7.trans h19.symm)
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · exact e27 (h8.trans h11.symm)
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · exact e0 (h0.trans h3.symm)
                                            · exact e12 (h3.trans h8.symm)
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · exact e17 (h5.trans h15.symm)
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e3 (h0.trans h27.symm)
                                                  · exact e18 (h5.trans h27.symm)
                                                  · exact e33 (h9.trans h27.symm)
                                                · exact e11 (h3.trans h5.symm)
                                              · exact e28 (h8.trans h15.symm)
                                              · exact e31 (h9.trans h15.symm)
                                          · exact e29 (h8.trans h19.symm)
                                        · exact e1 (h0.trans h18.symm)
                                        · exact e2 (h0.trans h19.symm)
                                  · exact e50 (h16.trans h18.symm)
                                · exact e24 (h7.trans h14.symm)
                                · exact e47 (h14.trans h16.symm)
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · exact e51 (h16.trans h30.symm)
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · exact e48 (h14.trans h18.symm)
                                  · exact e50 (h16.trans h18.symm)
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · exact e30 (h9.trans h11.symm)
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · exact e49 (h14.trans h19.symm)
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · exact e27 (h8.trans h11.symm)
                                          · exact e29 (h8.trans h19.symm)
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · exact e0 (h0.trans h3.symm)
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · exact e17 (h5.trans h15.symm)
                                                · exact e11 (h3.trans h5.symm)
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e3 (h0.trans h27.symm)
                                                  · exact e33 (h9.trans h27.symm)
                                                  · exact e18 (h5.trans h27.symm)
                                              · exact e31 (h9.trans h15.symm)
                                              · exact e28 (h8.trans h15.symm)
                                            · exact e12 (h3.trans h8.symm)
                                        · exact e2 (h0.trans h19.symm)
                                        · exact e1 (h0.trans h18.symm)
                                      · exact e26 (h7.trans h19.symm)
                                    · exact e32 (h9.trans h18.symm)
                                · exact e47 (h14.trans h16.symm)
                                · exact e24 (h7.trans h14.symm)
                              · exact e25 (h7.trans h16.symm)
                          · exact e58 (h28.trans h30.symm)
                          · exact e10 (h2.trans h30.symm)
                      · exact e44 (h12.trans h28.symm)
                    · exact e5 (h1.trans h25.symm)
                    · exact e4 (h1.trans h2.symm)
                  · exact e43 (h12.trans h25.symm)
            · exact e53 (h20.trans h21.symm)
        · exact e21 (h6.trans h22.symm)
    · rcases f3 (c 6) with h6 | h6 | h6
      · rcases f3 (c 17) with h17 | h17 | h17
        · exact e20 (h6.trans h17.symm)
        · rcases f3 (c 2) with h2 | h2 | h2
          · rcases f3 (c 13) with h13 | h13 | h13
            · exact e35 (h11.trans h13.symm)
            · exact e45 (h13.trans h17.symm)
            · rcases f3 (c 26) with h26 | h26 | h26
              · exact e41 (h11.trans h26.symm)
              · exact e52 (h17.trans h26.symm)
              · rcases f3 (c 1) with h1 | h1 | h1
                · exact e4 (h1.trans h2.symm)
                · rcases f3 (c 25) with h25 | h25 | h25
                  · exact e40 (h11.trans h25.symm)
                  · exact e5 (h1.trans h25.symm)
                  · rcases f3 (c 29) with h29 | h29 | h29
                    · exact e22 (h6.trans h29.symm)
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · exact e39 (h11.trans h24.symm)
                      · exact e57 (h24.trans h29.symm)
                      · rcases f3 (c 4) with h4 | h4 | h4
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e13 (h4.trans h12.symm)
                          · rcases f3 (c 20) with h20 | h20 | h20
                            · exact e36 (h11.trans h20.symm)
                            · exact e42 (h12.trans h20.symm)
                            · rcases f3 (c 21) with h21 | h21 | h21
                              · exact e14 (h4.trans h21.symm)
                              · exact e55 (h21.trans h29.symm)
                              · exact e53 (h20.trans h21.symm)
                          · exact e43 (h12.trans h25.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · rcases f3 (c 23) with h23 | h23 | h23
                            · exact e38 (h11.trans h23.symm)
                            · exact e15 (h4.trans h23.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e44 (h12.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                          · exact e13 (h4.trans h12.symm)
                          · exact e43 (h12.trans h25.symm)
                        · exact e16 (h4.trans h24.symm)
                    · exact e46 (h13.trans h29.symm)
                · exact e6 (h1.trans h26.symm)
          · exact e9 (h2.trans h17.symm)
          · exact e8 (h2.trans h10.symm)
        · rcases f3 (c 13) with h13 | h13 | h13
          · exact e35 (h11.trans h13.symm)
          · rcases f3 (c 26) with h26 | h26 | h26
            · exact e41 (h11.trans h26.symm)
            · rcases f3 (c 29) with h29 | h29 | h29
              · exact e22 (h6.trans h29.symm)
              · exact e46 (h13.trans h29.symm)
              · rcases f3 (c 24) with h24 | h24 | h24
                · exact e39 (h11.trans h24.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · rcases f3 (c 21) with h21 | h21 | h21
                    · exact e14 (h4.trans h21.symm)
                    · rcases f3 (c 20) with h20 | h20 | h20
                      · exact e36 (h11.trans h20.symm)
                      · exact e53 (h20.trans h21.symm)
                      · rcases f3 (c 12) with h12 | h12 | h12
                        · exact e13 (h4.trans h12.symm)
                        · rcases f3 (c 22) with h22 | h22 | h22
                          · exact e21 (h6.trans h22.symm)
                          · exact e54 (h21.trans h22.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e40 (h11.trans h25.symm)
                            · exact e43 (h12.trans h25.symm)
                            · rcases f3 (c 1) with h1 | h1 | h1
                              · rcases f3 (c 2) with h2 | h2 | h2
                                · exact e4 (h1.trans h2.symm)
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · exact e7 (h1.trans h28.symm)
                                  · exact e44 (h12.trans h28.symm)
                                  · rcases f3 (c 23) with h23 | h23 | h23
                                    · exact e15 (h4.trans h23.symm)
                                    · rcases f3 (c 30) with h30 | h30 | h30
                                      · rcases f3 (c 7) with h7 | h7 | h7
                                        · exact e23 (h7.trans h11.symm)
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · exact e51 (h16.trans h30.symm)
                                          · exact e25 (h7.trans h16.symm)
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · exact e48 (h14.trans h18.symm)
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · exact e30 (h9.trans h11.symm)
                                                · exact e32 (h9.trans h18.symm)
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · exact e49 (h14.trans h19.symm)
                                                  · exact e26 (h7.trans h19.symm)
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · exact e27 (h8.trans h11.symm)
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · exact e0 (h0.trans h3.symm)
                                                        · exact e12 (h3.trans h8.symm)
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · exact e17 (h5.trans h15.symm)
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e3 (h0.trans h27.symm)
                                                              · exact e18 (h5.trans h27.symm)
                                                              · exact e33 (h9.trans h27.symm)
                                                            · exact e11 (h3.trans h5.symm)
                                                          · exact e28 (h8.trans h15.symm)
                                                          · exact e31 (h9.trans h15.symm)
                                                      · exact e29 (h8.trans h19.symm)
                                                    · exact e1 (h0.trans h18.symm)
                                                    · exact e2 (h0.trans h19.symm)
                                              · exact e50 (h16.trans h18.symm)
                                            · exact e24 (h7.trans h14.symm)
                                            · exact e47 (h14.trans h16.symm)
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · exact e51 (h16.trans h30.symm)
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · exact e48 (h14.trans h18.symm)
                                              · exact e50 (h16.trans h18.symm)
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · exact e30 (h9.trans h11.symm)
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · exact e49 (h14.trans h19.symm)
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · exact e27 (h8.trans h11.symm)
                                                      · exact e29 (h8.trans h19.symm)
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · exact e0 (h0.trans h3.symm)
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · exact e17 (h5.trans h15.symm)
                                                            · exact e11 (h3.trans h5.symm)
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e3 (h0.trans h27.symm)
                                                              · exact e33 (h9.trans h27.symm)
                                                              · exact e18 (h5.trans h27.symm)
                                                          · exact e31 (h9.trans h15.symm)
                                                          · exact e28 (h8.trans h15.symm)
                                                        · exact e12 (h3.trans h8.symm)
                                                    · exact e2 (h0.trans h19.symm)
                                                    · exact e1 (h0.trans h18.symm)
                                                  · exact e26 (h7.trans h19.symm)
                                                · exact e32 (h9.trans h18.symm)
                                            · exact e47 (h14.trans h16.symm)
                                            · exact e24 (h7.trans h14.symm)
                                          · exact e25 (h7.trans h16.symm)
                                      · exact e10 (h2.trans h30.symm)
                                      · exact e58 (h28.trans h30.symm)
                                    · exact e56 (h23.trans h28.symm)
                                · exact e8 (h2.trans h10.symm)
                              · exact e6 (h1.trans h26.symm)
                              · exact e5 (h1.trans h25.symm)
                        · exact e42 (h12.trans h20.symm)
                    · exact e55 (h21.trans h29.symm)
                  · exact e16 (h4.trans h24.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e38 (h11.trans h23.symm)
                    · rcases f3 (c 7) with h7 | h7 | h7
                      · exact e23 (h7.trans h11.symm)
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e7 (h1.trans h28.symm)
                            · exact e56 (h23.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · exact e10 (h2.trans h30.symm)
                              · exact e58 (h28.trans h30.symm)
                          · exact e8 (h2.trans h10.symm)
                        · exact e6 (h1.trans h26.symm)
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · exact e40 (h11.trans h25.symm)
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e44 (h12.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                            · exact e43 (h12.trans h25.symm)
                            · exact e13 (h4.trans h12.symm)
                          · exact e5 (h1.trans h25.symm)
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e7 (h1.trans h28.symm)
                            · exact e56 (h23.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e25 (h7.trans h16.symm)
                              · exact e10 (h2.trans h30.symm)
                              · exact e58 (h28.trans h30.symm)
                          · exact e8 (h2.trans h10.symm)
                        · exact e6 (h1.trans h26.symm)
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · exact e40 (h11.trans h25.symm)
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e44 (h12.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                            · exact e43 (h12.trans h25.symm)
                            · exact e13 (h4.trans h12.symm)
                          · exact e5 (h1.trans h25.symm)
                    · exact e15 (h4.trans h23.symm)
                · exact e57 (h24.trans h29.symm)
            · exact e52 (h17.trans h26.symm)
          · exact e45 (h13.trans h17.symm)
      · rcases f3 (c 22) with h22 | h22 | h22
        · exact e37 (h11.trans h22.symm)
        · exact e21 (h6.trans h22.symm)
        · rcases f3 (c 21) with h21 | h21 | h21
          · rcases f3 (c 29) with h29 | h29 | h29
            · exact e55 (h21.trans h29.symm)
            · exact e22 (h6.trans h29.symm)
            · rcases f3 (c 13) with h13 | h13 | h13
              · exact e35 (h11.trans h13.symm)
              · rcases f3 (c 24) with h24 | h24 | h24
                · exact e39 (h11.trans h24.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · exact e14 (h4.trans h21.symm)
                  · exact e16 (h4.trans h24.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e38 (h11.trans h23.symm)
                    · rcases f3 (c 2) with h2 | h2 | h2
                      · rcases f3 (c 17) with h17 | h17 | h17
                        · exact e9 (h2.trans h17.symm)
                        · exact e20 (h6.trans h17.symm)
                        · rcases f3 (c 26) with h26 | h26 | h26
                          · exact e41 (h11.trans h26.symm)
                          · rcases f3 (c 1) with h1 | h1 | h1
                            · exact e4 (h1.trans h2.symm)
                            · exact e6 (h1.trans h26.symm)
                            · rcases f3 (c 25) with h25 | h25 | h25
                              · exact e40 (h11.trans h25.symm)
                              · rcases f3 (c 12) with h12 | h12 | h12
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · exact e44 (h12.trans h28.symm)
                                  · exact e56 (h23.trans h28.symm)
                                  · exact e7 (h1.trans h28.symm)
                                · exact e43 (h12.trans h25.symm)
                                · exact e13 (h4.trans h12.symm)
                              · exact e5 (h1.trans h25.symm)
                          · exact e52 (h17.trans h26.symm)
                      · rcases f3 (c 7) with h7 | h7 | h7
                        · exact e23 (h7.trans h11.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e7 (h1.trans h28.symm)
                            · exact e56 (h23.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · exact e10 (h2.trans h30.symm)
                              · exact e58 (h28.trans h30.symm)
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e40 (h11.trans h25.symm)
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e44 (h12.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                              · exact e43 (h12.trans h25.symm)
                              · exact e13 (h4.trans h12.symm)
                            · exact e5 (h1.trans h25.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e7 (h1.trans h28.symm)
                            · exact e56 (h23.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e25 (h7.trans h16.symm)
                              · exact e10 (h2.trans h30.symm)
                              · exact e58 (h28.trans h30.symm)
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e40 (h11.trans h25.symm)
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e44 (h12.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                              · exact e43 (h12.trans h25.symm)
                              · exact e13 (h4.trans h12.symm)
                            · exact e5 (h1.trans h25.symm)
                      · exact e8 (h2.trans h10.symm)
                    · exact e15 (h4.trans h23.symm)
                · exact e57 (h24.trans h29.symm)
              · exact e46 (h13.trans h29.symm)
          · rcases f3 (c 20) with h20 | h20 | h20
            · exact e36 (h11.trans h20.symm)
            · exact e53 (h20.trans h21.symm)
            · rcases f3 (c 2) with h2 | h2 | h2
              · rcases f3 (c 17) with h17 | h17 | h17
                · exact e9 (h2.trans h17.symm)
                · exact e20 (h6.trans h17.symm)
                · rcases f3 (c 13) with h13 | h13 | h13
                  · exact e35 (h11.trans h13.symm)
                  · rcases f3 (c 26) with h26 | h26 | h26
                    · exact e41 (h11.trans h26.symm)
                    · rcases f3 (c 1) with h1 | h1 | h1
                      · exact e4 (h1.trans h2.symm)
                      · exact e6 (h1.trans h26.symm)
                      · rcases f3 (c 25) with h25 | h25 | h25
                        · exact e40 (h11.trans h25.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · rcases f3 (c 4) with h4 | h4 | h4
                            · exact e13 (h4.trans h12.symm)
                            · exact e14 (h4.trans h21.symm)
                            · rcases f3 (c 23) with h23 | h23 | h23
                              · exact e38 (h11.trans h23.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e44 (h12.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                              · exact e15 (h4.trans h23.symm)
                          · exact e43 (h12.trans h25.symm)
                          · exact e42 (h12.trans h20.symm)
                        · exact e5 (h1.trans h25.symm)
                    · exact e52 (h17.trans h26.symm)
                  · exact e45 (h13.trans h17.symm)
              · rcases f3 (c 12) with h12 | h12 | h12
                · rcases f3 (c 4) with h4 | h4 | h4
                  · exact e13 (h4.trans h12.symm)
                  · exact e14 (h4.trans h21.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e38 (h11.trans h23.symm)
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · exact e39 (h11.trans h24.symm)
                      · rcases f3 (c 28) with h28 | h28 | h28
                        · exact e44 (h12.trans h28.symm)
                        · exact e56 (h23.trans h28.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · rcases f3 (c 30) with h30 | h30 | h30
                            · rcases f3 (c 7) with h7 | h7 | h7
                              · exact e23 (h7.trans h11.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e25 (h7.trans h16.symm)
                            · exact e10 (h2.trans h30.symm)
                            · exact e58 (h28.trans h30.symm)
                          · exact e4 (h1.trans h2.symm)
                          · exact e7 (h1.trans h28.symm)
                      · exact e16 (h4.trans h24.symm)
                    · exact e15 (h4.trans h23.symm)
                · rcases f3 (c 25) with h25 | h25 | h25
                  · exact e40 (h11.trans h25.symm)
                  · exact e43 (h12.trans h25.symm)
                  · rcases f3 (c 1) with h1 | h1 | h1
                    · rcases f3 (c 28) with h28 | h28 | h28
                      · exact e7 (h1.trans h28.symm)
                      · exact e44 (h12.trans h28.symm)
                      · rcases f3 (c 23) with h23 | h23 | h23
                        · exact e38 (h11.trans h23.symm)
                        · rcases f3 (c 30) with h30 | h30 | h30
                          · rcases f3 (c 7) with h7 | h7 | h7
                            · exact e23 (h7.trans h11.symm)
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · exact e51 (h16.trans h30.symm)
                              · exact e25 (h7.trans h16.symm)
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · exact e48 (h14.trans h18.symm)
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · exact e30 (h9.trans h11.symm)
                                    · exact e32 (h9.trans h18.symm)
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · exact e49 (h14.trans h19.symm)
                                      · exact e26 (h7.trans h19.symm)
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · exact e27 (h8.trans h11.symm)
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · exact e0 (h0.trans h3.symm)
                                            · exact e12 (h3.trans h8.symm)
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · exact e17 (h5.trans h15.symm)
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e3 (h0.trans h27.symm)
                                                  · exact e18 (h5.trans h27.symm)
                                                  · exact e33 (h9.trans h27.symm)
                                                · exact e11 (h3.trans h5.symm)
                                              · exact e28 (h8.trans h15.symm)
                                              · exact e31 (h9.trans h15.symm)
                                          · exact e29 (h8.trans h19.symm)
                                        · exact e1 (h0.trans h18.symm)
                                        · exact e2 (h0.trans h19.symm)
                                  · exact e50 (h16.trans h18.symm)
                                · exact e24 (h7.trans h14.symm)
                                · exact e47 (h14.trans h16.symm)
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · exact e51 (h16.trans h30.symm)
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · exact e48 (h14.trans h18.symm)
                                  · exact e50 (h16.trans h18.symm)
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · exact e30 (h9.trans h11.symm)
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · exact e49 (h14.trans h19.symm)
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · exact e27 (h8.trans h11.symm)
                                          · exact e29 (h8.trans h19.symm)
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · exact e0 (h0.trans h3.symm)
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · exact e17 (h5.trans h15.symm)
                                                · exact e11 (h3.trans h5.symm)
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e3 (h0.trans h27.symm)
                                                  · exact e33 (h9.trans h27.symm)
                                                  · exact e18 (h5.trans h27.symm)
                                              · exact e31 (h9.trans h15.symm)
                                              · exact e28 (h8.trans h15.symm)
                                            · exact e12 (h3.trans h8.symm)
                                        · exact e2 (h0.trans h19.symm)
                                        · exact e1 (h0.trans h18.symm)
                                      · exact e26 (h7.trans h19.symm)
                                    · exact e32 (h9.trans h18.symm)
                                · exact e47 (h14.trans h16.symm)
                                · exact e24 (h7.trans h14.symm)
                              · exact e25 (h7.trans h16.symm)
                          · exact e10 (h2.trans h30.symm)
                          · exact e58 (h28.trans h30.symm)
                        · exact e56 (h23.trans h28.symm)
                    · exact e4 (h1.trans h2.symm)
                    · exact e5 (h1.trans h25.symm)
                · exact e42 (h12.trans h20.symm)
              · exact e8 (h2.trans h10.symm)
          · exact e54 (h21.trans h22.symm)
      · exact e19 (h6.trans h10.symm)
  · rcases f3 (c 10) with h10 | h10 | h10
    · rcases f3 (c 6) with h6 | h6 | h6
      · exact e19 (h6.trans h10.symm)
      · rcases f3 (c 17) with h17 | h17 | h17
        · rcases f3 (c 13) with h13 | h13 | h13
          · exact e45 (h13.trans h17.symm)
          · exact e35 (h11.trans h13.symm)
          · rcases f3 (c 26) with h26 | h26 | h26
            · exact e52 (h17.trans h26.symm)
            · exact e41 (h11.trans h26.symm)
            · rcases f3 (c 29) with h29 | h29 | h29
              · rcases f3 (c 24) with h24 | h24 | h24
                · exact e57 (h24.trans h29.symm)
                · exact e39 (h11.trans h24.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e15 (h4.trans h23.symm)
                    · exact e38 (h11.trans h23.symm)
                    · rcases f3 (c 7) with h7 | h7 | h7
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · exact e5 (h1.trans h25.symm)
                          · exact e40 (h11.trans h25.symm)
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · exact e13 (h4.trans h12.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e7 (h1.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                            · exact e43 (h12.trans h25.symm)
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · exact e8 (h2.trans h10.symm)
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e58 (h28.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · exact e10 (h2.trans h30.symm)
                            · exact e7 (h1.trans h28.symm)
                            · exact e56 (h23.trans h28.symm)
                        · exact e6 (h1.trans h26.symm)
                      · exact e23 (h7.trans h11.symm)
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · exact e5 (h1.trans h25.symm)
                          · exact e40 (h11.trans h25.symm)
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · exact e13 (h4.trans h12.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e7 (h1.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                            · exact e43 (h12.trans h25.symm)
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · exact e8 (h2.trans h10.symm)
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e58 (h28.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                              · exact e10 (h2.trans h30.symm)
                            · exact e7 (h1.trans h28.symm)
                            · exact e56 (h23.trans h28.symm)
                        · exact e6 (h1.trans h26.symm)
                  · rcases f3 (c 21) with h21 | h21 | h21
                    · exact e55 (h21.trans h29.symm)
                    · exact e14 (h4.trans h21.symm)
                    · rcases f3 (c 20) with h20 | h20 | h20
                      · rcases f3 (c 12) with h12 | h12 | h12
                        · exact e42 (h12.trans h20.symm)
                        · exact e13 (h4.trans h12.symm)
                        · rcases f3 (c 22) with h22 | h22 | h22
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · rcases f3 (c 1) with h1 | h1 | h1
                              · exact e5 (h1.trans h25.symm)
                              · rcases f3 (c 2) with h2 | h2 | h2
                                · exact e8 (h2.trans h10.symm)
                                · exact e4 (h1.trans h2.symm)
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · rcases f3 (c 23) with h23 | h23 | h23
                                    · exact e56 (h23.trans h28.symm)
                                    · exact e15 (h4.trans h23.symm)
                                    · rcases f3 (c 30) with h30 | h30 | h30
                                      · exact e58 (h28.trans h30.symm)
                                      · rcases f3 (c 7) with h7 | h7 | h7
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · exact e25 (h7.trans h16.symm)
                                          · exact e51 (h16.trans h30.symm)
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · exact e24 (h7.trans h14.symm)
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · exact e32 (h9.trans h18.symm)
                                                · exact e30 (h9.trans h11.symm)
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · exact e26 (h7.trans h19.symm)
                                                  · exact e49 (h14.trans h19.symm)
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · exact e1 (h0.trans h18.symm)
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · exact e12 (h3.trans h8.symm)
                                                        · exact e0 (h0.trans h3.symm)
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · exact e28 (h8.trans h15.symm)
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e18 (h5.trans h27.symm)
                                                              · exact e3 (h0.trans h27.symm)
                                                              · exact e33 (h9.trans h27.symm)
                                                            · exact e17 (h5.trans h15.symm)
                                                            · exact e11 (h3.trans h5.symm)
                                                          · exact e31 (h9.trans h15.symm)
                                                      · exact e27 (h8.trans h11.symm)
                                                      · exact e29 (h8.trans h19.symm)
                                                    · exact e2 (h0.trans h19.symm)
                                              · exact e48 (h14.trans h18.symm)
                                              · exact e50 (h16.trans h18.symm)
                                            · exact e47 (h14.trans h16.symm)
                                        · exact e23 (h7.trans h11.symm)
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · exact e47 (h14.trans h16.symm)
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · exact e50 (h16.trans h18.symm)
                                              · exact e48 (h14.trans h18.symm)
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · exact e2 (h0.trans h19.symm)
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · exact e29 (h8.trans h19.symm)
                                                      · exact e27 (h8.trans h11.symm)
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · exact e31 (h9.trans h15.symm)
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · exact e11 (h3.trans h5.symm)
                                                            · exact e17 (h5.trans h15.symm)
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e33 (h9.trans h27.symm)
                                                              · exact e3 (h0.trans h27.symm)
                                                              · exact e18 (h5.trans h27.symm)
                                                          · exact e28 (h8.trans h15.symm)
                                                        · exact e0 (h0.trans h3.symm)
                                                        · exact e12 (h3.trans h8.symm)
                                                    · exact e1 (h0.trans h18.symm)
                                                  · exact e49 (h14.trans h19.symm)
                                                  · exact e26 (h7.trans h19.symm)
                                                · exact e30 (h9.trans h11.symm)
                                                · exact e32 (h9.trans h18.symm)
                                            · exact e24 (h7.trans h14.symm)
                                          · exact e51 (h16.trans h30.symm)
                                          · exact e25 (h7.trans h16.symm)
                                      · exact e10 (h2.trans h30.symm)
                                  · exact e7 (h1.trans h28.symm)
                                  · exact e44 (h12.trans h28.symm)
                              · exact e6 (h1.trans h26.symm)
                            · exact e40 (h11.trans h25.symm)
                            · exact e43 (h12.trans h25.symm)
                          · exact e21 (h6.trans h22.symm)
                          · exact e54 (h21.trans h22.symm)
                      · exact e36 (h11.trans h20.symm)
                      · exact e53 (h20.trans h21.symm)
                  · exact e16 (h4.trans h24.symm)
              · exact e22 (h6.trans h29.symm)
              · exact e46 (h13.trans h29.symm)
        · exact e20 (h6.trans h17.symm)
        · rcases f3 (c 2) with h2 | h2 | h2
          · exact e8 (h2.trans h10.symm)
          · rcases f3 (c 13) with h13 | h13 | h13
            · rcases f3 (c 26) with h26 | h26 | h26
              · rcases f3 (c 1) with h1 | h1 | h1
                · exact e6 (h1.trans h26.symm)
                · exact e4 (h1.trans h2.symm)
                · rcases f3 (c 25) with h25 | h25 | h25
                  · rcases f3 (c 29) with h29 | h29 | h29
                    · exact e46 (h13.trans h29.symm)
                    · exact e22 (h6.trans h29.symm)
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · rcases f3 (c 4) with h4 | h4 | h4
                        · exact e16 (h4.trans h24.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e43 (h12.trans h25.symm)
                          · exact e13 (h4.trans h12.symm)
                          · rcases f3 (c 20) with h20 | h20 | h20
                            · rcases f3 (c 21) with h21 | h21 | h21
                              · exact e53 (h20.trans h21.symm)
                              · exact e14 (h4.trans h21.symm)
                              · exact e55 (h21.trans h29.symm)
                            · exact e36 (h11.trans h20.symm)
                            · exact e42 (h12.trans h20.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e43 (h12.trans h25.symm)
                          · rcases f3 (c 23) with h23 | h23 | h23
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e56 (h23.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                            · exact e38 (h11.trans h23.symm)
                            · exact e15 (h4.trans h23.symm)
                          · exact e13 (h4.trans h12.symm)
                      · exact e39 (h11.trans h24.symm)
                      · exact e57 (h24.trans h29.symm)
                  · exact e40 (h11.trans h25.symm)
                  · exact e5 (h1.trans h25.symm)
              · exact e41 (h11.trans h26.symm)
              · exact e52 (h17.trans h26.symm)
            · exact e35 (h11.trans h13.symm)
            · exact e45 (h13.trans h17.symm)
          · exact e9 (h2.trans h17.symm)
      · rcases f3 (c 22) with h22 | h22 | h22
        · rcases f3 (c 21) with h21 | h21 | h21
          · exact e54 (h21.trans h22.symm)
          · rcases f3 (c 29) with h29 | h29 | h29
            · rcases f3 (c 13) with h13 | h13 | h13
              · exact e46 (h13.trans h29.symm)
              · exact e35 (h11.trans h13.symm)
              · rcases f3 (c 24) with h24 | h24 | h24
                · exact e57 (h24.trans h29.symm)
                · exact e39 (h11.trans h24.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e15 (h4.trans h23.symm)
                    · exact e38 (h11.trans h23.symm)
                    · rcases f3 (c 2) with h2 | h2 | h2
                      · exact e8 (h2.trans h10.symm)
                      · rcases f3 (c 17) with h17 | h17 | h17
                        · rcases f3 (c 26) with h26 | h26 | h26
                          · exact e52 (h17.trans h26.symm)
                          · exact e41 (h11.trans h26.symm)
                          · rcases f3 (c 1) with h1 | h1 | h1
                            · rcases f3 (c 25) with h25 | h25 | h25
                              · exact e5 (h1.trans h25.symm)
                              · exact e40 (h11.trans h25.symm)
                              · rcases f3 (c 12) with h12 | h12 | h12
                                · exact e13 (h4.trans h12.symm)
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · exact e7 (h1.trans h28.symm)
                                  · exact e44 (h12.trans h28.symm)
                                  · exact e56 (h23.trans h28.symm)
                                · exact e43 (h12.trans h25.symm)
                            · exact e4 (h1.trans h2.symm)
                            · exact e6 (h1.trans h26.symm)
                        · exact e9 (h2.trans h17.symm)
                        · exact e20 (h6.trans h17.symm)
                      · rcases f3 (c 7) with h7 | h7 | h7
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e5 (h1.trans h25.symm)
                            · exact e40 (h11.trans h25.symm)
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · exact e13 (h4.trans h12.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e7 (h1.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                              · exact e43 (h12.trans h25.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e58 (h28.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · exact e10 (h2.trans h30.symm)
                            · exact e7 (h1.trans h28.symm)
                            · exact e56 (h23.trans h28.symm)
                          · exact e4 (h1.trans h2.symm)
                        · exact e23 (h7.trans h11.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e5 (h1.trans h25.symm)
                            · exact e40 (h11.trans h25.symm)
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · exact e13 (h4.trans h12.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e7 (h1.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                              · exact e43 (h12.trans h25.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e58 (h28.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                              · exact e10 (h2.trans h30.symm)
                            · exact e7 (h1.trans h28.symm)
                            · exact e56 (h23.trans h28.symm)
                          · exact e4 (h1.trans h2.symm)
                  · exact e14 (h4.trans h21.symm)
                  · exact e16 (h4.trans h24.symm)
            · exact e55 (h21.trans h29.symm)
            · exact e22 (h6.trans h29.symm)
          · rcases f3 (c 20) with h20 | h20 | h20
            · rcases f3 (c 2) with h2 | h2 | h2
              · exact e8 (h2.trans h10.symm)
              · rcases f3 (c 17) with h17 | h17 | h17
                · rcases f3 (c 13) with h13 | h13 | h13
                  · exact e45 (h13.trans h17.symm)
                  · exact e35 (h11.trans h13.symm)
                  · rcases f3 (c 26) with h26 | h26 | h26
                    · exact e52 (h17.trans h26.symm)
                    · exact e41 (h11.trans h26.symm)
                    · rcases f3 (c 1) with h1 | h1 | h1
                      · rcases f3 (c 25) with h25 | h25 | h25
                        · exact e5 (h1.trans h25.symm)
                        · exact e40 (h11.trans h25.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e42 (h12.trans h20.symm)
                          · rcases f3 (c 4) with h4 | h4 | h4
                            · rcases f3 (c 23) with h23 | h23 | h23
                              · exact e15 (h4.trans h23.symm)
                              · exact e38 (h11.trans h23.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e7 (h1.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                            · exact e13 (h4.trans h12.symm)
                            · exact e14 (h4.trans h21.symm)
                          · exact e43 (h12.trans h25.symm)
                      · exact e4 (h1.trans h2.symm)
                      · exact e6 (h1.trans h26.symm)
                · exact e9 (h2.trans h17.symm)
                · exact e20 (h6.trans h17.symm)
              · rcases f3 (c 12) with h12 | h12 | h12
                · exact e42 (h12.trans h20.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e15 (h4.trans h23.symm)
                    · exact e38 (h11.trans h23.symm)
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · exact e16 (h4.trans h24.symm)
                      · exact e39 (h11.trans h24.symm)
                      · rcases f3 (c 28) with h28 | h28 | h28
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · exact e7 (h1.trans h28.symm)
                          · rcases f3 (c 30) with h30 | h30 | h30
                            · exact e58 (h28.trans h30.symm)
                            · rcases f3 (c 7) with h7 | h7 | h7
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · exact e23 (h7.trans h11.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                            · exact e10 (h2.trans h30.symm)
                          · exact e4 (h1.trans h2.symm)
                        · exact e44 (h12.trans h28.symm)
                        · exact e56 (h23.trans h28.symm)
                  · exact e13 (h4.trans h12.symm)
                  · exact e14 (h4.trans h21.symm)
                · rcases f3 (c 25) with h25 | h25 | h25
                  · rcases f3 (c 1) with h1 | h1 | h1
                    · exact e5 (h1.trans h25.symm)
                    · rcases f3 (c 28) with h28 | h28 | h28
                      · rcases f3 (c 23) with h23 | h23 | h23
                        · exact e56 (h23.trans h28.symm)
                        · exact e38 (h11.trans h23.symm)
                        · rcases f3 (c 30) with h30 | h30 | h30
                          · exact e58 (h28.trans h30.symm)
                          · rcases f3 (c 7) with h7 | h7 | h7
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · exact e25 (h7.trans h16.symm)
                              · exact e51 (h16.trans h30.symm)
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · exact e24 (h7.trans h14.symm)
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · exact e32 (h9.trans h18.symm)
                                    · exact e30 (h9.trans h11.symm)
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · exact e26 (h7.trans h19.symm)
                                      · exact e49 (h14.trans h19.symm)
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · exact e1 (h0.trans h18.symm)
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · exact e12 (h3.trans h8.symm)
                                            · exact e0 (h0.trans h3.symm)
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · exact e28 (h8.trans h15.symm)
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e18 (h5.trans h27.symm)
                                                  · exact e3 (h0.trans h27.symm)
                                                  · exact e33 (h9.trans h27.symm)
                                                · exact e17 (h5.trans h15.symm)
                                                · exact e11 (h3.trans h5.symm)
                                              · exact e31 (h9.trans h15.symm)
                                          · exact e27 (h8.trans h11.symm)
                                          · exact e29 (h8.trans h19.symm)
                                        · exact e2 (h0.trans h19.symm)
                                  · exact e48 (h14.trans h18.symm)
                                  · exact e50 (h16.trans h18.symm)
                                · exact e47 (h14.trans h16.symm)
                            · exact e23 (h7.trans h11.symm)
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · exact e47 (h14.trans h16.symm)
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · exact e50 (h16.trans h18.symm)
                                  · exact e48 (h14.trans h18.symm)
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · exact e2 (h0.trans h19.symm)
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · exact e29 (h8.trans h19.symm)
                                          · exact e27 (h8.trans h11.symm)
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · exact e31 (h9.trans h15.symm)
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · exact e11 (h3.trans h5.symm)
                                                · exact e17 (h5.trans h15.symm)
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e33 (h9.trans h27.symm)
                                                  · exact e3 (h0.trans h27.symm)
                                                  · exact e18 (h5.trans h27.symm)
                                              · exact e28 (h8.trans h15.symm)
                                            · exact e0 (h0.trans h3.symm)
                                            · exact e12 (h3.trans h8.symm)
                                        · exact e1 (h0.trans h18.symm)
                                      · exact e49 (h14.trans h19.symm)
                                      · exact e26 (h7.trans h19.symm)
                                    · exact e30 (h9.trans h11.symm)
                                    · exact e32 (h9.trans h18.symm)
                                · exact e24 (h7.trans h14.symm)
                              · exact e51 (h16.trans h30.symm)
                              · exact e25 (h7.trans h16.symm)
                          · exact e10 (h2.trans h30.symm)
                      · exact e7 (h1.trans h28.symm)
                      · exact e44 (h12.trans h28.symm)
                    · exact e4 (h1.trans h2.symm)
                  · exact e40 (h11.trans h25.symm)
                  · exact e43 (h12.trans h25.symm)
            · exact e36 (h11.trans h20.symm)
            · exact e53 (h20.trans h21.symm)
        · exact e37 (h11.trans h22.symm)
        · exact e21 (h6.trans h22.symm)
    · exact e34 (h10.trans h11.symm)
    · rcases f3 (c 6) with h6 | h6 | h6
      · rcases f3 (c 22) with h22 | h22 | h22
        · exact e21 (h6.trans h22.symm)
        · exact e37 (h11.trans h22.symm)
        · rcases f3 (c 21) with h21 | h21 | h21
          · rcases f3 (c 20) with h20 | h20 | h20
            · exact e53 (h20.trans h21.symm)
            · exact e36 (h11.trans h20.symm)
            · rcases f3 (c 2) with h2 | h2 | h2
              · rcases f3 (c 12) with h12 | h12 | h12
                · rcases f3 (c 25) with h25 | h25 | h25
                  · exact e43 (h12.trans h25.symm)
                  · exact e40 (h11.trans h25.symm)
                  · rcases f3 (c 1) with h1 | h1 | h1
                    · exact e4 (h1.trans h2.symm)
                    · rcases f3 (c 28) with h28 | h28 | h28
                      · exact e44 (h12.trans h28.symm)
                      · exact e7 (h1.trans h28.symm)
                      · rcases f3 (c 23) with h23 | h23 | h23
                        · rcases f3 (c 30) with h30 | h30 | h30
                          · exact e10 (h2.trans h30.symm)
                          · rcases f3 (c 7) with h7 | h7 | h7
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · exact e25 (h7.trans h16.symm)
                              · exact e51 (h16.trans h30.symm)
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · exact e24 (h7.trans h14.symm)
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · exact e32 (h9.trans h18.symm)
                                    · exact e30 (h9.trans h11.symm)
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · exact e26 (h7.trans h19.symm)
                                      · exact e49 (h14.trans h19.symm)
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · exact e1 (h0.trans h18.symm)
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · exact e12 (h3.trans h8.symm)
                                            · exact e0 (h0.trans h3.symm)
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · exact e28 (h8.trans h15.symm)
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e18 (h5.trans h27.symm)
                                                  · exact e3 (h0.trans h27.symm)
                                                  · exact e33 (h9.trans h27.symm)
                                                · exact e17 (h5.trans h15.symm)
                                                · exact e11 (h3.trans h5.symm)
                                              · exact e31 (h9.trans h15.symm)
                                          · exact e27 (h8.trans h11.symm)
                                          · exact e29 (h8.trans h19.symm)
                                        · exact e2 (h0.trans h19.symm)
                                  · exact e48 (h14.trans h18.symm)
                                  · exact e50 (h16.trans h18.symm)
                                · exact e47 (h14.trans h16.symm)
                            · exact e23 (h7.trans h11.symm)
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · exact e47 (h14.trans h16.symm)
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · exact e50 (h16.trans h18.symm)
                                  · exact e48 (h14.trans h18.symm)
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · exact e2 (h0.trans h19.symm)
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · exact e29 (h8.trans h19.symm)
                                          · exact e27 (h8.trans h11.symm)
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · exact e31 (h9.trans h15.symm)
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · exact e11 (h3.trans h5.symm)
                                                · exact e17 (h5.trans h15.symm)
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e33 (h9.trans h27.symm)
                                                  · exact e3 (h0.trans h27.symm)
                                                  · exact e18 (h5.trans h27.symm)
                                              · exact e28 (h8.trans h15.symm)
                                            · exact e0 (h0.trans h3.symm)
                                            · exact e12 (h3.trans h8.symm)
                                        · exact e1 (h0.trans h18.symm)
                                      · exact e49 (h14.trans h19.symm)
                                      · exact e26 (h7.trans h19.symm)
                                    · exact e30 (h9.trans h11.symm)
                                    · exact e32 (h9.trans h18.symm)
                                · exact e24 (h7.trans h14.symm)
                              · exact e51 (h16.trans h30.symm)
                              · exact e25 (h7.trans h16.symm)
                          · exact e58 (h28.trans h30.symm)
                        · exact e38 (h11.trans h23.symm)
                        · exact e56 (h23.trans h28.symm)
                    · exact e5 (h1.trans h25.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · exact e14 (h4.trans h21.symm)
                  · exact e13 (h4.trans h12.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · rcases f3 (c 28) with h28 | h28 | h28
                        · exact e56 (h23.trans h28.symm)
                        · exact e44 (h12.trans h28.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 30) with h30 | h30 | h30
                            · exact e10 (h2.trans h30.symm)
                            · rcases f3 (c 7) with h7 | h7 | h7
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · exact e23 (h7.trans h11.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                            · exact e58 (h28.trans h30.symm)
                          · exact e7 (h1.trans h28.symm)
                      · exact e39 (h11.trans h24.symm)
                      · exact e16 (h4.trans h24.symm)
                    · exact e38 (h11.trans h23.symm)
                    · exact e15 (h4.trans h23.symm)
                · exact e42 (h12.trans h20.symm)
              · rcases f3 (c 17) with h17 | h17 | h17
                · exact e20 (h6.trans h17.symm)
                · exact e9 (h2.trans h17.symm)
                · rcases f3 (c 13) with h13 | h13 | h13
                  · rcases f3 (c 26) with h26 | h26 | h26
                    · rcases f3 (c 1) with h1 | h1 | h1
                      · exact e6 (h1.trans h26.symm)
                      · exact e4 (h1.trans h2.symm)
                      · rcases f3 (c 25) with h25 | h25 | h25
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e43 (h12.trans h25.symm)
                          · rcases f3 (c 4) with h4 | h4 | h4
                            · exact e14 (h4.trans h21.symm)
                            · exact e13 (h4.trans h12.symm)
                            · rcases f3 (c 23) with h23 | h23 | h23
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e56 (h23.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                              · exact e38 (h11.trans h23.symm)
                              · exact e15 (h4.trans h23.symm)
                          · exact e42 (h12.trans h20.symm)
                        · exact e40 (h11.trans h25.symm)
                        · exact e5 (h1.trans h25.symm)
                    · exact e41 (h11.trans h26.symm)
                    · exact e52 (h17.trans h26.symm)
                  · exact e35 (h11.trans h13.symm)
                  · exact e45 (h13.trans h17.symm)
              · exact e8 (h2.trans h10.symm)
          · rcases f3 (c 29) with h29 | h29 | h29
            · exact e22 (h6.trans h29.symm)
            · exact e55 (h21.trans h29.symm)
            · rcases f3 (c 13) with h13 | h13 | h13
              · rcases f3 (c 24) with h24 | h24 | h24
                · rcases f3 (c 4) with h4 | h4 | h4
                  · exact e16 (h4.trans h24.symm)
                  · exact e14 (h4.trans h21.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · rcases f3 (c 2) with h2 | h2 | h2
                      · rcases f3 (c 7) with h7 | h7 | h7
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e56 (h23.trans h28.symm)
                            · exact e7 (h1.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e10 (h2.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · exact e58 (h28.trans h30.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · exact e43 (h12.trans h25.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e56 (h23.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                              · exact e13 (h4.trans h12.symm)
                            · exact e40 (h11.trans h25.symm)
                            · exact e5 (h1.trans h25.symm)
                        · exact e23 (h7.trans h11.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e56 (h23.trans h28.symm)
                            · exact e7 (h1.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e10 (h2.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                              · exact e58 (h28.trans h30.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · exact e43 (h12.trans h25.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e56 (h23.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                              · exact e13 (h4.trans h12.symm)
                            · exact e40 (h11.trans h25.symm)
                            · exact e5 (h1.trans h25.symm)
                      · rcases f3 (c 17) with h17 | h17 | h17
                        · exact e20 (h6.trans h17.symm)
                        · exact e9 (h2.trans h17.symm)
                        · rcases f3 (c 26) with h26 | h26 | h26
                          · rcases f3 (c 1) with h1 | h1 | h1
                            · exact e6 (h1.trans h26.symm)
                            · exact e4 (h1.trans h2.symm)
                            · rcases f3 (c 25) with h25 | h25 | h25
                              · rcases f3 (c 12) with h12 | h12 | h12
                                · exact e43 (h12.trans h25.symm)
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · exact e56 (h23.trans h28.symm)
                                  · exact e44 (h12.trans h28.symm)
                                  · exact e7 (h1.trans h28.symm)
                                · exact e13 (h4.trans h12.symm)
                              · exact e40 (h11.trans h25.symm)
                              · exact e5 (h1.trans h25.symm)
                          · exact e41 (h11.trans h26.symm)
                          · exact e52 (h17.trans h26.symm)
                      · exact e8 (h2.trans h10.symm)
                    · exact e38 (h11.trans h23.symm)
                    · exact e15 (h4.trans h23.symm)
                · exact e39 (h11.trans h24.symm)
                · exact e57 (h24.trans h29.symm)
              · exact e35 (h11.trans h13.symm)
              · exact e46 (h13.trans h29.symm)
          · exact e54 (h21.trans h22.symm)
      · rcases f3 (c 17) with h17 | h17 | h17
        · rcases f3 (c 2) with h2 | h2 | h2
          · exact e9 (h2.trans h17.symm)
          · rcases f3 (c 13) with h13 | h13 | h13
            · exact e45 (h13.trans h17.symm)
            · exact e35 (h11.trans h13.symm)
            · rcases f3 (c 26) with h26 | h26 | h26
              · exact e52 (h17.trans h26.symm)
              · exact e41 (h11.trans h26.symm)
              · rcases f3 (c 1) with h1 | h1 | h1
                · rcases f3 (c 25) with h25 | h25 | h25
                  · exact e5 (h1.trans h25.symm)
                  · exact e40 (h11.trans h25.symm)
                  · rcases f3 (c 29) with h29 | h29 | h29
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · exact e57 (h24.trans h29.symm)
                      · exact e39 (h11.trans h24.symm)
                      · rcases f3 (c 4) with h4 | h4 | h4
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e13 (h4.trans h12.symm)
                          · rcases f3 (c 23) with h23 | h23 | h23
                            · exact e15 (h4.trans h23.symm)
                            · exact e38 (h11.trans h23.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e7 (h1.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                          · exact e43 (h12.trans h25.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · rcases f3 (c 20) with h20 | h20 | h20
                            · exact e42 (h12.trans h20.symm)
                            · exact e36 (h11.trans h20.symm)
                            · rcases f3 (c 21) with h21 | h21 | h21
                              · exact e55 (h21.trans h29.symm)
                              · exact e14 (h4.trans h21.symm)
                              · exact e53 (h20.trans h21.symm)
                          · exact e13 (h4.trans h12.symm)
                          · exact e43 (h12.trans h25.symm)
                        · exact e16 (h4.trans h24.symm)
                    · exact e22 (h6.trans h29.symm)
                    · exact e46 (h13.trans h29.symm)
                · exact e4 (h1.trans h2.symm)
                · exact e6 (h1.trans h26.symm)
          · exact e8 (h2.trans h10.symm)
        · exact e20 (h6.trans h17.symm)
        · rcases f3 (c 13) with h13 | h13 | h13
          · rcases f3 (c 26) with h26 | h26 | h26
            · rcases f3 (c 29) with h29 | h29 | h29
              · exact e46 (h13.trans h29.symm)
              · exact e22 (h6.trans h29.symm)
              · rcases f3 (c 24) with h24 | h24 | h24
                · rcases f3 (c 4) with h4 | h4 | h4
                  · exact e16 (h4.trans h24.symm)
                  · rcases f3 (c 21) with h21 | h21 | h21
                    · rcases f3 (c 20) with h20 | h20 | h20
                      · exact e53 (h20.trans h21.symm)
                      · exact e36 (h11.trans h20.symm)
                      · rcases f3 (c 12) with h12 | h12 | h12
                        · rcases f3 (c 22) with h22 | h22 | h22
                          · exact e54 (h21.trans h22.symm)
                          · exact e21 (h6.trans h22.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e43 (h12.trans h25.symm)
                            · exact e40 (h11.trans h25.symm)
                            · rcases f3 (c 1) with h1 | h1 | h1
                              · exact e6 (h1.trans h26.symm)
                              · rcases f3 (c 2) with h2 | h2 | h2
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · exact e44 (h12.trans h28.symm)
                                  · exact e7 (h1.trans h28.symm)
                                  · rcases f3 (c 23) with h23 | h23 | h23
                                    · rcases f3 (c 30) with h30 | h30 | h30
                                      · exact e10 (h2.trans h30.symm)
                                      · rcases f3 (c 7) with h7 | h7 | h7
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · exact e25 (h7.trans h16.symm)
                                          · exact e51 (h16.trans h30.symm)
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · exact e24 (h7.trans h14.symm)
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · exact e32 (h9.trans h18.symm)
                                                · exact e30 (h9.trans h11.symm)
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · exact e26 (h7.trans h19.symm)
                                                  · exact e49 (h14.trans h19.symm)
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · exact e1 (h0.trans h18.symm)
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · exact e12 (h3.trans h8.symm)
                                                        · exact e0 (h0.trans h3.symm)
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · exact e28 (h8.trans h15.symm)
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e18 (h5.trans h27.symm)
                                                              · exact e3 (h0.trans h27.symm)
                                                              · exact e33 (h9.trans h27.symm)
                                                            · exact e17 (h5.trans h15.symm)
                                                            · exact e11 (h3.trans h5.symm)
                                                          · exact e31 (h9.trans h15.symm)
                                                      · exact e27 (h8.trans h11.symm)
                                                      · exact e29 (h8.trans h19.symm)
                                                    · exact e2 (h0.trans h19.symm)
                                              · exact e48 (h14.trans h18.symm)
                                              · exact e50 (h16.trans h18.symm)
                                            · exact e47 (h14.trans h16.symm)
                                        · exact e23 (h7.trans h11.symm)
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · exact e47 (h14.trans h16.symm)
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · exact e50 (h16.trans h18.symm)
                                              · exact e48 (h14.trans h18.symm)
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · exact e2 (h0.trans h19.symm)
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · exact e29 (h8.trans h19.symm)
                                                      · exact e27 (h8.trans h11.symm)
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · exact e31 (h9.trans h15.symm)
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · exact e11 (h3.trans h5.symm)
                                                            · exact e17 (h5.trans h15.symm)
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e33 (h9.trans h27.symm)
                                                              · exact e3 (h0.trans h27.symm)
                                                              · exact e18 (h5.trans h27.symm)
                                                          · exact e28 (h8.trans h15.symm)
                                                        · exact e0 (h0.trans h3.symm)
                                                        · exact e12 (h3.trans h8.symm)
                                                    · exact e1 (h0.trans h18.symm)
                                                  · exact e49 (h14.trans h19.symm)
                                                  · exact e26 (h7.trans h19.symm)
                                                · exact e30 (h9.trans h11.symm)
                                                · exact e32 (h9.trans h18.symm)
                                            · exact e24 (h7.trans h14.symm)
                                          · exact e51 (h16.trans h30.symm)
                                          · exact e25 (h7.trans h16.symm)
                                      · exact e58 (h28.trans h30.symm)
                                    · exact e15 (h4.trans h23.symm)
                                    · exact e56 (h23.trans h28.symm)
                                · exact e4 (h1.trans h2.symm)
                                · exact e8 (h2.trans h10.symm)
                              · exact e5 (h1.trans h25.symm)
                        · exact e13 (h4.trans h12.symm)
                        · exact e42 (h12.trans h20.symm)
                    · exact e14 (h4.trans h21.symm)
                    · exact e55 (h21.trans h29.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · rcases f3 (c 7) with h7 | h7 | h7
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · exact e6 (h1.trans h26.symm)
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e56 (h23.trans h28.symm)
                            · exact e7 (h1.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e10 (h2.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                · exact e31 (h9.trans h15.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · exact e29 (h8.trans h19.symm)
                                          · exact e2 (h0.trans h19.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · exact e50 (h16.trans h18.symm)
                                  · exact e47 (h14.trans h16.symm)
                              · exact e58 (h28.trans h30.symm)
                          · exact e4 (h1.trans h2.symm)
                          · exact e8 (h2.trans h10.symm)
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · exact e43 (h12.trans h25.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e56 (h23.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                            · exact e13 (h4.trans h12.symm)
                          · exact e40 (h11.trans h25.symm)
                          · exact e5 (h1.trans h25.symm)
                      · exact e23 (h7.trans h11.symm)
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · exact e6 (h1.trans h26.symm)
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e56 (h23.trans h28.symm)
                            · exact e7 (h1.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e10 (h2.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                · exact e28 (h8.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                              · exact e12 (h3.trans h8.symm)
                                          · exact e1 (h0.trans h18.symm)
                                        · exact e49 (h14.trans h19.symm)
                                        · exact e26 (h7.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                      · exact e32 (h9.trans h18.symm)
                                  · exact e24 (h7.trans h14.symm)
                                · exact e51 (h16.trans h30.symm)
                                · exact e25 (h7.trans h16.symm)
                              · exact e58 (h28.trans h30.symm)
                          · exact e4 (h1.trans h2.symm)
                          · exact e8 (h2.trans h10.symm)
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · exact e43 (h12.trans h25.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e56 (h23.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                            · exact e13 (h4.trans h12.symm)
                          · exact e40 (h11.trans h25.symm)
                          · exact e5 (h1.trans h25.symm)
                    · exact e38 (h11.trans h23.symm)
                    · exact e15 (h4.trans h23.symm)
                · exact e39 (h11.trans h24.symm)
                · exact e57 (h24.trans h29.symm)
            · exact e41 (h11.trans h26.symm)
            · exact e52 (h17.trans h26.symm)
          · exact e35 (h11.trans h13.symm)
          · exact e45 (h13.trans h17.symm)
      · exact e19 (h6.trans h10.symm)
  · rcases f3 (c 10) with h10 | h10 | h10
    · rcases f3 (c 6) with h6 | h6 | h6
      · exact e19 (h6.trans h10.symm)
      · rcases f3 (c 22) with h22 | h22 | h22
        · rcases f3 (c 21) with h21 | h21 | h21
          · exact e54 (h21.trans h22.symm)
          · rcases f3 (c 20) with h20 | h20 | h20
            · rcases f3 (c 2) with h2 | h2 | h2
              · exact e8 (h2.trans h10.symm)
              · rcases f3 (c 12) with h12 | h12 | h12
                · exact e42 (h12.trans h20.symm)
                · rcases f3 (c 25) with h25 | h25 | h25
                  · rcases f3 (c 1) with h1 | h1 | h1
                    · exact e5 (h1.trans h25.symm)
                    · exact e4 (h1.trans h2.symm)
                    · rcases f3 (c 28) with h28 | h28 | h28
                      · rcases f3 (c 23) with h23 | h23 | h23
                        · exact e56 (h23.trans h28.symm)
                        · rcases f3 (c 30) with h30 | h30 | h30
                          · exact e58 (h28.trans h30.symm)
                          · exact e10 (h2.trans h30.symm)
                          · rcases f3 (c 7) with h7 | h7 | h7
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · exact e25 (h7.trans h16.symm)
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · exact e24 (h7.trans h14.symm)
                                · exact e47 (h14.trans h16.symm)
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · exact e32 (h9.trans h18.symm)
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · exact e26 (h7.trans h19.symm)
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · exact e1 (h0.trans h18.symm)
                                        · exact e2 (h0.trans h19.symm)
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · exact e12 (h3.trans h8.symm)
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · exact e28 (h8.trans h15.symm)
                                              · exact e31 (h9.trans h15.symm)
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e18 (h5.trans h27.symm)
                                                  · exact e33 (h9.trans h27.symm)
                                                  · exact e3 (h0.trans h27.symm)
                                                · exact e11 (h3.trans h5.symm)
                                                · exact e17 (h5.trans h15.symm)
                                            · exact e0 (h0.trans h3.symm)
                                          · exact e29 (h8.trans h19.symm)
                                          · exact e27 (h8.trans h11.symm)
                                      · exact e49 (h14.trans h19.symm)
                                    · exact e30 (h9.trans h11.symm)
                                  · exact e50 (h16.trans h18.symm)
                                  · exact e48 (h14.trans h18.symm)
                              · exact e51 (h16.trans h30.symm)
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · exact e47 (h14.trans h16.symm)
                                · exact e24 (h7.trans h14.symm)
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · exact e50 (h16.trans h18.symm)
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · exact e2 (h0.trans h19.symm)
                                        · exact e1 (h0.trans h18.symm)
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · exact e29 (h8.trans h19.symm)
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · exact e31 (h9.trans h15.symm)
                                              · exact e28 (h8.trans h15.symm)
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · exact e11 (h3.trans h5.symm)
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e33 (h9.trans h27.symm)
                                                  · exact e18 (h5.trans h27.symm)
                                                  · exact e3 (h0.trans h27.symm)
                                                · exact e17 (h5.trans h15.symm)
                                            · exact e12 (h3.trans h8.symm)
                                            · exact e0 (h0.trans h3.symm)
                                          · exact e27 (h8.trans h11.symm)
                                      · exact e26 (h7.trans h19.symm)
                                      · exact e49 (h14.trans h19.symm)
                                    · exact e32 (h9.trans h18.symm)
                                    · exact e30 (h9.trans h11.symm)
                                  · exact e48 (h14.trans h18.symm)
                              · exact e25 (h7.trans h16.symm)
                              · exact e51 (h16.trans h30.symm)
                            · exact e23 (h7.trans h11.symm)
                        · exact e38 (h11.trans h23.symm)
                      · exact e44 (h12.trans h28.symm)
                      · exact e7 (h1.trans h28.symm)
                  · exact e43 (h12.trans h25.symm)
                  · exact e40 (h11.trans h25.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e15 (h4.trans h23.symm)
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · exact e16 (h4.trans h24.symm)
                      · rcases f3 (c 28) with h28 | h28 | h28
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · exact e7 (h1.trans h28.symm)
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 30) with h30 | h30 | h30
                            · exact e58 (h28.trans h30.symm)
                            · exact e10 (h2.trans h30.symm)
                            · rcases f3 (c 7) with h7 | h7 | h7
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e51 (h16.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                              · exact e23 (h7.trans h11.symm)
                        · exact e56 (h23.trans h28.symm)
                        · exact e44 (h12.trans h28.symm)
                      · exact e39 (h11.trans h24.symm)
                    · exact e38 (h11.trans h23.symm)
                  · exact e14 (h4.trans h21.symm)
                  · exact e13 (h4.trans h12.symm)
              · rcases f3 (c 17) with h17 | h17 | h17
                · rcases f3 (c 13) with h13 | h13 | h13
                  · exact e45 (h13.trans h17.symm)
                  · rcases f3 (c 26) with h26 | h26 | h26
                    · exact e52 (h17.trans h26.symm)
                    · rcases f3 (c 1) with h1 | h1 | h1
                      · rcases f3 (c 25) with h25 | h25 | h25
                        · exact e5 (h1.trans h25.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e42 (h12.trans h20.symm)
                          · exact e43 (h12.trans h25.symm)
                          · rcases f3 (c 4) with h4 | h4 | h4
                            · rcases f3 (c 23) with h23 | h23 | h23
                              · exact e15 (h4.trans h23.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e7 (h1.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                              · exact e38 (h11.trans h23.symm)
                            · exact e14 (h4.trans h21.symm)
                            · exact e13 (h4.trans h12.symm)
                        · exact e40 (h11.trans h25.symm)
                      · exact e6 (h1.trans h26.symm)
                      · exact e4 (h1.trans h2.symm)
                    · exact e41 (h11.trans h26.symm)
                  · exact e35 (h11.trans h13.symm)
                · exact e20 (h6.trans h17.symm)
                · exact e9 (h2.trans h17.symm)
            · exact e53 (h20.trans h21.symm)
            · exact e36 (h11.trans h20.symm)
          · rcases f3 (c 29) with h29 | h29 | h29
            · rcases f3 (c 13) with h13 | h13 | h13
              · exact e46 (h13.trans h29.symm)
              · rcases f3 (c 24) with h24 | h24 | h24
                · exact e57 (h24.trans h29.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e15 (h4.trans h23.symm)
                    · rcases f3 (c 2) with h2 | h2 | h2
                      · exact e8 (h2.trans h10.symm)
                      · rcases f3 (c 7) with h7 | h7 | h7
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e5 (h1.trans h25.symm)
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · exact e13 (h4.trans h12.symm)
                              · exact e43 (h12.trans h25.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e7 (h1.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                            · exact e40 (h11.trans h25.symm)
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e58 (h28.trans h30.symm)
                              · exact e10 (h2.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e51 (h16.trans h30.symm)
                            · exact e56 (h23.trans h28.symm)
                            · exact e7 (h1.trans h28.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e5 (h1.trans h25.symm)
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · exact e13 (h4.trans h12.symm)
                              · exact e43 (h12.trans h25.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e7 (h1.trans h28.symm)
                                · exact e56 (h23.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                            · exact e40 (h11.trans h25.symm)
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e58 (h28.trans h30.symm)
                              · exact e10 (h2.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                            · exact e56 (h23.trans h28.symm)
                            · exact e7 (h1.trans h28.symm)
                        · exact e23 (h7.trans h11.symm)
                      · rcases f3 (c 17) with h17 | h17 | h17
                        · rcases f3 (c 26) with h26 | h26 | h26
                          · exact e52 (h17.trans h26.symm)
                          · rcases f3 (c 1) with h1 | h1 | h1
                            · rcases f3 (c 25) with h25 | h25 | h25
                              · exact e5 (h1.trans h25.symm)
                              · rcases f3 (c 12) with h12 | h12 | h12
                                · exact e13 (h4.trans h12.symm)
                                · exact e43 (h12.trans h25.symm)
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · exact e7 (h1.trans h28.symm)
                                  · exact e56 (h23.trans h28.symm)
                                  · exact e44 (h12.trans h28.symm)
                              · exact e40 (h11.trans h25.symm)
                            · exact e6 (h1.trans h26.symm)
                            · exact e4 (h1.trans h2.symm)
                          · exact e41 (h11.trans h26.symm)
                        · exact e20 (h6.trans h17.symm)
                        · exact e9 (h2.trans h17.symm)
                    · exact e38 (h11.trans h23.symm)
                  · exact e16 (h4.trans h24.symm)
                  · exact e14 (h4.trans h21.symm)
                · exact e39 (h11.trans h24.symm)
              · exact e35 (h11.trans h13.symm)
            · exact e22 (h6.trans h29.symm)
            · exact e55 (h21.trans h29.symm)
        · exact e21 (h6.trans h22.symm)
        · exact e37 (h11.trans h22.symm)
      · rcases f3 (c 17) with h17 | h17 | h17
        · rcases f3 (c 13) with h13 | h13 | h13
          · exact e45 (h13.trans h17.symm)
          · rcases f3 (c 26) with h26 | h26 | h26
            · exact e52 (h17.trans h26.symm)
            · rcases f3 (c 29) with h29 | h29 | h29
              · rcases f3 (c 24) with h24 | h24 | h24
                · exact e57 (h24.trans h29.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · exact e15 (h4.trans h23.symm)
                    · rcases f3 (c 7) with h7 | h7 | h7
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · exact e5 (h1.trans h25.symm)
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · exact e13 (h4.trans h12.symm)
                            · exact e43 (h12.trans h25.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e7 (h1.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                          · exact e40 (h11.trans h25.symm)
                        · exact e6 (h1.trans h26.symm)
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · exact e8 (h2.trans h10.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e58 (h28.trans h30.symm)
                              · exact e10 (h2.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e51 (h16.trans h30.symm)
                            · exact e56 (h23.trans h28.symm)
                            · exact e7 (h1.trans h28.symm)
                          · exact e4 (h1.trans h2.symm)
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · exact e5 (h1.trans h25.symm)
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · exact e13 (h4.trans h12.symm)
                            · exact e43 (h12.trans h25.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e7 (h1.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                          · exact e40 (h11.trans h25.symm)
                        · exact e6 (h1.trans h26.symm)
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · exact e8 (h2.trans h10.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e58 (h28.trans h30.symm)
                              · exact e10 (h2.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                            · exact e56 (h23.trans h28.symm)
                            · exact e7 (h1.trans h28.symm)
                          · exact e4 (h1.trans h2.symm)
                      · exact e23 (h7.trans h11.symm)
                    · exact e38 (h11.trans h23.symm)
                  · exact e16 (h4.trans h24.symm)
                  · rcases f3 (c 21) with h21 | h21 | h21
                    · exact e55 (h21.trans h29.symm)
                    · rcases f3 (c 20) with h20 | h20 | h20
                      · rcases f3 (c 12) with h12 | h12 | h12
                        · exact e42 (h12.trans h20.symm)
                        · rcases f3 (c 22) with h22 | h22 | h22
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · rcases f3 (c 1) with h1 | h1 | h1
                              · exact e5 (h1.trans h25.symm)
                              · exact e6 (h1.trans h26.symm)
                              · rcases f3 (c 2) with h2 | h2 | h2
                                · exact e8 (h2.trans h10.symm)
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · rcases f3 (c 23) with h23 | h23 | h23
                                    · exact e56 (h23.trans h28.symm)
                                    · rcases f3 (c 30) with h30 | h30 | h30
                                      · exact e58 (h28.trans h30.symm)
                                      · exact e10 (h2.trans h30.symm)
                                      · rcases f3 (c 7) with h7 | h7 | h7
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · exact e25 (h7.trans h16.symm)
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · exact e24 (h7.trans h14.symm)
                                            · exact e47 (h14.trans h16.symm)
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · exact e32 (h9.trans h18.symm)
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · exact e26 (h7.trans h19.symm)
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · exact e1 (h0.trans h18.symm)
                                                    · exact e2 (h0.trans h19.symm)
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · exact e12 (h3.trans h8.symm)
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · exact e28 (h8.trans h15.symm)
                                                          · exact e31 (h9.trans h15.symm)
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e18 (h5.trans h27.symm)
                                                              · exact e33 (h9.trans h27.symm)
                                                              · exact e3 (h0.trans h27.symm)
                                                            · exact e11 (h3.trans h5.symm)
                                                            · exact e17 (h5.trans h15.symm)
                                                        · exact e0 (h0.trans h3.symm)
                                                      · exact e29 (h8.trans h19.symm)
                                                      · exact e27 (h8.trans h11.symm)
                                                  · exact e49 (h14.trans h19.symm)
                                                · exact e30 (h9.trans h11.symm)
                                              · exact e50 (h16.trans h18.symm)
                                              · exact e48 (h14.trans h18.symm)
                                          · exact e51 (h16.trans h30.symm)
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · exact e47 (h14.trans h16.symm)
                                            · exact e24 (h7.trans h14.symm)
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · exact e50 (h16.trans h18.symm)
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · exact e2 (h0.trans h19.symm)
                                                    · exact e1 (h0.trans h18.symm)
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · exact e29 (h8.trans h19.symm)
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · exact e31 (h9.trans h15.symm)
                                                          · exact e28 (h8.trans h15.symm)
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · exact e11 (h3.trans h5.symm)
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e33 (h9.trans h27.symm)
                                                              · exact e18 (h5.trans h27.symm)
                                                              · exact e3 (h0.trans h27.symm)
                                                            · exact e17 (h5.trans h15.symm)
                                                        · exact e12 (h3.trans h8.symm)
                                                        · exact e0 (h0.trans h3.symm)
                                                      · exact e27 (h8.trans h11.symm)
                                                  · exact e26 (h7.trans h19.symm)
                                                  · exact e49 (h14.trans h19.symm)
                                                · exact e32 (h9.trans h18.symm)
                                                · exact e30 (h9.trans h11.symm)
                                              · exact e48 (h14.trans h18.symm)
                                          · exact e25 (h7.trans h16.symm)
                                          · exact e51 (h16.trans h30.symm)
                                        · exact e23 (h7.trans h11.symm)
                                    · exact e15 (h4.trans h23.symm)
                                  · exact e44 (h12.trans h28.symm)
                                  · exact e7 (h1.trans h28.symm)
                                · exact e4 (h1.trans h2.symm)
                            · exact e43 (h12.trans h25.symm)
                            · exact e40 (h11.trans h25.symm)
                          · exact e54 (h21.trans h22.symm)
                          · exact e21 (h6.trans h22.symm)
                        · exact e13 (h4.trans h12.symm)
                      · exact e53 (h20.trans h21.symm)
                      · exact e36 (h11.trans h20.symm)
                    · exact e14 (h4.trans h21.symm)
                · exact e39 (h11.trans h24.symm)
              · exact e46 (h13.trans h29.symm)
              · exact e22 (h6.trans h29.symm)
            · exact e41 (h11.trans h26.symm)
          · exact e35 (h11.trans h13.symm)
        · rcases f3 (c 2) with h2 | h2 | h2
          · exact e8 (h2.trans h10.symm)
          · exact e9 (h2.trans h17.symm)
          · rcases f3 (c 13) with h13 | h13 | h13
            · rcases f3 (c 26) with h26 | h26 | h26
              · rcases f3 (c 1) with h1 | h1 | h1
                · exact e6 (h1.trans h26.symm)
                · rcases f3 (c 25) with h25 | h25 | h25
                  · rcases f3 (c 29) with h29 | h29 | h29
                    · exact e46 (h13.trans h29.symm)
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · rcases f3 (c 4) with h4 | h4 | h4
                        · exact e16 (h4.trans h24.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e43 (h12.trans h25.symm)
                          · exact e13 (h4.trans h12.symm)
                          · rcases f3 (c 23) with h23 | h23 | h23
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e56 (h23.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                            · exact e15 (h4.trans h23.symm)
                            · exact e38 (h11.trans h23.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e43 (h12.trans h25.symm)
                          · rcases f3 (c 20) with h20 | h20 | h20
                            · rcases f3 (c 21) with h21 | h21 | h21
                              · exact e53 (h20.trans h21.symm)
                              · exact e55 (h21.trans h29.symm)
                              · exact e14 (h4.trans h21.symm)
                            · exact e42 (h12.trans h20.symm)
                            · exact e36 (h11.trans h20.symm)
                          · exact e13 (h4.trans h12.symm)
                      · exact e57 (h24.trans h29.symm)
                      · exact e39 (h11.trans h24.symm)
                    · exact e22 (h6.trans h29.symm)
                  · exact e5 (h1.trans h25.symm)
                  · exact e40 (h11.trans h25.symm)
                · exact e4 (h1.trans h2.symm)
              · exact e52 (h17.trans h26.symm)
              · exact e41 (h11.trans h26.symm)
            · exact e45 (h13.trans h17.symm)
            · exact e35 (h11.trans h13.symm)
        · exact e20 (h6.trans h17.symm)
    · rcases f3 (c 6) with h6 | h6 | h6
      · rcases f3 (c 22) with h22 | h22 | h22
        · exact e21 (h6.trans h22.symm)
        · rcases f3 (c 21) with h21 | h21 | h21
          · rcases f3 (c 20) with h20 | h20 | h20
            · exact e53 (h20.trans h21.symm)
            · rcases f3 (c 2) with h2 | h2 | h2
              · rcases f3 (c 12) with h12 | h12 | h12
                · rcases f3 (c 25) with h25 | h25 | h25
                  · exact e43 (h12.trans h25.symm)
                  · rcases f3 (c 1) with h1 | h1 | h1
                    · exact e4 (h1.trans h2.symm)
                    · exact e5 (h1.trans h25.symm)
                    · rcases f3 (c 28) with h28 | h28 | h28
                      · exact e44 (h12.trans h28.symm)
                      · rcases f3 (c 23) with h23 | h23 | h23
                        · rcases f3 (c 30) with h30 | h30 | h30
                          · exact e10 (h2.trans h30.symm)
                          · exact e58 (h28.trans h30.symm)
                          · rcases f3 (c 7) with h7 | h7 | h7
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · exact e25 (h7.trans h16.symm)
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · exact e24 (h7.trans h14.symm)
                                · exact e47 (h14.trans h16.symm)
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · exact e32 (h9.trans h18.symm)
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · exact e26 (h7.trans h19.symm)
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · exact e1 (h0.trans h18.symm)
                                        · exact e2 (h0.trans h19.symm)
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · exact e12 (h3.trans h8.symm)
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · exact e28 (h8.trans h15.symm)
                                              · exact e31 (h9.trans h15.symm)
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e18 (h5.trans h27.symm)
                                                  · exact e33 (h9.trans h27.symm)
                                                  · exact e3 (h0.trans h27.symm)
                                                · exact e11 (h3.trans h5.symm)
                                                · exact e17 (h5.trans h15.symm)
                                            · exact e0 (h0.trans h3.symm)
                                          · exact e29 (h8.trans h19.symm)
                                          · exact e27 (h8.trans h11.symm)
                                      · exact e49 (h14.trans h19.symm)
                                    · exact e30 (h9.trans h11.symm)
                                  · exact e50 (h16.trans h18.symm)
                                  · exact e48 (h14.trans h18.symm)
                              · exact e51 (h16.trans h30.symm)
                            · rcases f3 (c 16) with h16 | h16 | h16
                              · rcases f3 (c 14) with h14 | h14 | h14
                                · exact e47 (h14.trans h16.symm)
                                · exact e24 (h7.trans h14.symm)
                                · rcases f3 (c 18) with h18 | h18 | h18
                                  · exact e50 (h16.trans h18.symm)
                                  · rcases f3 (c 9) with h9 | h9 | h9
                                    · rcases f3 (c 19) with h19 | h19 | h19
                                      · rcases f3 (c 0) with h0 | h0 | h0
                                        · exact e2 (h0.trans h19.symm)
                                        · exact e1 (h0.trans h18.symm)
                                        · rcases f3 (c 8) with h8 | h8 | h8
                                          · exact e29 (h8.trans h19.symm)
                                          · rcases f3 (c 3) with h3 | h3 | h3
                                            · rcases f3 (c 15) with h15 | h15 | h15
                                              · exact e31 (h9.trans h15.symm)
                                              · exact e28 (h8.trans h15.symm)
                                              · rcases f3 (c 5) with h5 | h5 | h5
                                                · exact e11 (h3.trans h5.symm)
                                                · rcases f3 (c 27) with h27 | h27 | h27
                                                  · exact e33 (h9.trans h27.symm)
                                                  · exact e18 (h5.trans h27.symm)
                                                  · exact e3 (h0.trans h27.symm)
                                                · exact e17 (h5.trans h15.symm)
                                            · exact e12 (h3.trans h8.symm)
                                            · exact e0 (h0.trans h3.symm)
                                          · exact e27 (h8.trans h11.symm)
                                      · exact e26 (h7.trans h19.symm)
                                      · exact e49 (h14.trans h19.symm)
                                    · exact e32 (h9.trans h18.symm)
                                    · exact e30 (h9.trans h11.symm)
                                  · exact e48 (h14.trans h18.symm)
                              · exact e25 (h7.trans h16.symm)
                              · exact e51 (h16.trans h30.symm)
                            · exact e23 (h7.trans h11.symm)
                        · exact e56 (h23.trans h28.symm)
                        · exact e38 (h11.trans h23.symm)
                      · exact e7 (h1.trans h28.symm)
                  · exact e40 (h11.trans h25.symm)
                · exact e42 (h12.trans h20.symm)
                · rcases f3 (c 4) with h4 | h4 | h4
                  · exact e14 (h4.trans h21.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · rcases f3 (c 28) with h28 | h28 | h28
                        · exact e56 (h23.trans h28.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · exact e4 (h1.trans h2.symm)
                          · exact e7 (h1.trans h28.symm)
                          · rcases f3 (c 30) with h30 | h30 | h30
                            · exact e10 (h2.trans h30.symm)
                            · exact e58 (h28.trans h30.symm)
                            · rcases f3 (c 7) with h7 | h7 | h7
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e51 (h16.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                              · exact e23 (h7.trans h11.symm)
                        · exact e44 (h12.trans h28.symm)
                      · exact e16 (h4.trans h24.symm)
                      · exact e39 (h11.trans h24.symm)
                    · exact e15 (h4.trans h23.symm)
                    · exact e38 (h11.trans h23.symm)
                  · exact e13 (h4.trans h12.symm)
              · exact e8 (h2.trans h10.symm)
              · rcases f3 (c 17) with h17 | h17 | h17
                · exact e20 (h6.trans h17.symm)
                · rcases f3 (c 13) with h13 | h13 | h13
                  · rcases f3 (c 26) with h26 | h26 | h26
                    · rcases f3 (c 1) with h1 | h1 | h1
                      · exact e6 (h1.trans h26.symm)
                      · rcases f3 (c 25) with h25 | h25 | h25
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e43 (h12.trans h25.symm)
                          · exact e42 (h12.trans h20.symm)
                          · rcases f3 (c 4) with h4 | h4 | h4
                            · exact e14 (h4.trans h21.symm)
                            · rcases f3 (c 23) with h23 | h23 | h23
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e56 (h23.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                              · exact e15 (h4.trans h23.symm)
                              · exact e38 (h11.trans h23.symm)
                            · exact e13 (h4.trans h12.symm)
                        · exact e5 (h1.trans h25.symm)
                        · exact e40 (h11.trans h25.symm)
                      · exact e4 (h1.trans h2.symm)
                    · exact e52 (h17.trans h26.symm)
                    · exact e41 (h11.trans h26.symm)
                  · exact e45 (h13.trans h17.symm)
                  · exact e35 (h11.trans h13.symm)
                · exact e9 (h2.trans h17.symm)
            · exact e36 (h11.trans h20.symm)
          · exact e54 (h21.trans h22.symm)
          · rcases f3 (c 29) with h29 | h29 | h29
            · exact e22 (h6.trans h29.symm)
            · rcases f3 (c 13) with h13 | h13 | h13
              · rcases f3 (c 24) with h24 | h24 | h24
                · rcases f3 (c 4) with h4 | h4 | h4
                  · exact e16 (h4.trans h24.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · rcases f3 (c 2) with h2 | h2 | h2
                      · rcases f3 (c 7) with h7 | h7 | h7
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · exact e43 (h12.trans h25.symm)
                              · exact e13 (h4.trans h12.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e56 (h23.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                            · exact e5 (h1.trans h25.symm)
                            · exact e40 (h11.trans h25.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e56 (h23.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e10 (h2.trans h30.symm)
                              · exact e58 (h28.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e51 (h16.trans h30.symm)
                            · exact e7 (h1.trans h28.symm)
                        · rcases f3 (c 1) with h1 | h1 | h1
                          · exact e4 (h1.trans h2.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · rcases f3 (c 12) with h12 | h12 | h12
                              · exact e43 (h12.trans h25.symm)
                              · exact e13 (h4.trans h12.symm)
                              · rcases f3 (c 28) with h28 | h28 | h28
                                · exact e56 (h23.trans h28.symm)
                                · exact e7 (h1.trans h28.symm)
                                · exact e44 (h12.trans h28.symm)
                            · exact e5 (h1.trans h25.symm)
                            · exact e40 (h11.trans h25.symm)
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e56 (h23.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e10 (h2.trans h30.symm)
                              · exact e58 (h28.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                            · exact e7 (h1.trans h28.symm)
                        · exact e23 (h7.trans h11.symm)
                      · exact e8 (h2.trans h10.symm)
                      · rcases f3 (c 17) with h17 | h17 | h17
                        · exact e20 (h6.trans h17.symm)
                        · rcases f3 (c 26) with h26 | h26 | h26
                          · rcases f3 (c 1) with h1 | h1 | h1
                            · exact e6 (h1.trans h26.symm)
                            · rcases f3 (c 25) with h25 | h25 | h25
                              · rcases f3 (c 12) with h12 | h12 | h12
                                · exact e43 (h12.trans h25.symm)
                                · exact e13 (h4.trans h12.symm)
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · exact e56 (h23.trans h28.symm)
                                  · exact e7 (h1.trans h28.symm)
                                  · exact e44 (h12.trans h28.symm)
                              · exact e5 (h1.trans h25.symm)
                              · exact e40 (h11.trans h25.symm)
                            · exact e4 (h1.trans h2.symm)
                          · exact e52 (h17.trans h26.symm)
                          · exact e41 (h11.trans h26.symm)
                        · exact e9 (h2.trans h17.symm)
                    · exact e15 (h4.trans h23.symm)
                    · exact e38 (h11.trans h23.symm)
                  · exact e14 (h4.trans h21.symm)
                · exact e57 (h24.trans h29.symm)
                · exact e39 (h11.trans h24.symm)
              · exact e46 (h13.trans h29.symm)
              · exact e35 (h11.trans h13.symm)
            · exact e55 (h21.trans h29.symm)
        · exact e37 (h11.trans h22.symm)
      · exact e19 (h6.trans h10.symm)
      · rcases f3 (c 17) with h17 | h17 | h17
        · rcases f3 (c 2) with h2 | h2 | h2
          · exact e9 (h2.trans h17.symm)
          · exact e8 (h2.trans h10.symm)
          · rcases f3 (c 13) with h13 | h13 | h13
            · exact e45 (h13.trans h17.symm)
            · rcases f3 (c 26) with h26 | h26 | h26
              · exact e52 (h17.trans h26.symm)
              · rcases f3 (c 1) with h1 | h1 | h1
                · rcases f3 (c 25) with h25 | h25 | h25
                  · exact e5 (h1.trans h25.symm)
                  · rcases f3 (c 29) with h29 | h29 | h29
                    · rcases f3 (c 24) with h24 | h24 | h24
                      · exact e57 (h24.trans h29.symm)
                      · rcases f3 (c 4) with h4 | h4 | h4
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · exact e13 (h4.trans h12.symm)
                          · exact e43 (h12.trans h25.symm)
                          · rcases f3 (c 23) with h23 | h23 | h23
                            · exact e15 (h4.trans h23.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e7 (h1.trans h28.symm)
                              · exact e56 (h23.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                            · exact e38 (h11.trans h23.symm)
                        · exact e16 (h4.trans h24.symm)
                        · rcases f3 (c 12) with h12 | h12 | h12
                          · rcases f3 (c 20) with h20 | h20 | h20
                            · exact e42 (h12.trans h20.symm)
                            · rcases f3 (c 21) with h21 | h21 | h21
                              · exact e55 (h21.trans h29.symm)
                              · exact e53 (h20.trans h21.symm)
                              · exact e14 (h4.trans h21.symm)
                            · exact e36 (h11.trans h20.symm)
                          · exact e43 (h12.trans h25.symm)
                          · exact e13 (h4.trans h12.symm)
                      · exact e39 (h11.trans h24.symm)
                    · exact e46 (h13.trans h29.symm)
                    · exact e22 (h6.trans h29.symm)
                  · exact e40 (h11.trans h25.symm)
                · exact e6 (h1.trans h26.symm)
                · exact e4 (h1.trans h2.symm)
              · exact e41 (h11.trans h26.symm)
            · exact e35 (h11.trans h13.symm)
        · rcases f3 (c 13) with h13 | h13 | h13
          · rcases f3 (c 26) with h26 | h26 | h26
            · rcases f3 (c 29) with h29 | h29 | h29
              · exact e46 (h13.trans h29.symm)
              · rcases f3 (c 24) with h24 | h24 | h24
                · rcases f3 (c 4) with h4 | h4 | h4
                  · exact e16 (h4.trans h24.symm)
                  · rcases f3 (c 23) with h23 | h23 | h23
                    · rcases f3 (c 7) with h7 | h7 | h7
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · exact e6 (h1.trans h26.symm)
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · exact e43 (h12.trans h25.symm)
                            · exact e13 (h4.trans h12.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e56 (h23.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                          · exact e5 (h1.trans h25.symm)
                          · exact e40 (h11.trans h25.symm)
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e56 (h23.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e10 (h2.trans h30.symm)
                              · exact e58 (h28.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · exact e25 (h7.trans h16.symm)
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e24 (h7.trans h14.symm)
                                  · exact e47 (h14.trans h16.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · exact e32 (h9.trans h18.symm)
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · exact e26 (h7.trans h19.symm)
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e1 (h0.trans h18.symm)
                                          · exact e2 (h0.trans h19.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · exact e12 (h3.trans h8.symm)
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e28 (h8.trans h15.symm)
                                                · exact e31 (h9.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e11 (h3.trans h5.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e29 (h8.trans h19.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e50 (h16.trans h18.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e51 (h16.trans h30.symm)
                            · exact e7 (h1.trans h28.symm)
                          · exact e8 (h2.trans h10.symm)
                          · exact e4 (h1.trans h2.symm)
                      · rcases f3 (c 1) with h1 | h1 | h1
                        · exact e6 (h1.trans h26.symm)
                        · rcases f3 (c 25) with h25 | h25 | h25
                          · rcases f3 (c 12) with h12 | h12 | h12
                            · exact e43 (h12.trans h25.symm)
                            · exact e13 (h4.trans h12.symm)
                            · rcases f3 (c 28) with h28 | h28 | h28
                              · exact e56 (h23.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                              · exact e44 (h12.trans h28.symm)
                          · exact e5 (h1.trans h25.symm)
                          · exact e40 (h11.trans h25.symm)
                        · rcases f3 (c 2) with h2 | h2 | h2
                          · rcases f3 (c 28) with h28 | h28 | h28
                            · exact e56 (h23.trans h28.symm)
                            · rcases f3 (c 30) with h30 | h30 | h30
                              · exact e10 (h2.trans h30.symm)
                              · exact e58 (h28.trans h30.symm)
                              · rcases f3 (c 16) with h16 | h16 | h16
                                · rcases f3 (c 14) with h14 | h14 | h14
                                  · exact e47 (h14.trans h16.symm)
                                  · exact e24 (h7.trans h14.symm)
                                  · rcases f3 (c 18) with h18 | h18 | h18
                                    · exact e50 (h16.trans h18.symm)
                                    · rcases f3 (c 9) with h9 | h9 | h9
                                      · rcases f3 (c 19) with h19 | h19 | h19
                                        · rcases f3 (c 0) with h0 | h0 | h0
                                          · exact e2 (h0.trans h19.symm)
                                          · exact e1 (h0.trans h18.symm)
                                          · rcases f3 (c 8) with h8 | h8 | h8
                                            · exact e29 (h8.trans h19.symm)
                                            · rcases f3 (c 3) with h3 | h3 | h3
                                              · rcases f3 (c 15) with h15 | h15 | h15
                                                · exact e31 (h9.trans h15.symm)
                                                · exact e28 (h8.trans h15.symm)
                                                · rcases f3 (c 5) with h5 | h5 | h5
                                                  · exact e11 (h3.trans h5.symm)
                                                  · rcases f3 (c 27) with h27 | h27 | h27
                                                    · exact e33 (h9.trans h27.symm)
                                                    · exact e18 (h5.trans h27.symm)
                                                    · exact e3 (h0.trans h27.symm)
                                                  · exact e17 (h5.trans h15.symm)
                                              · exact e12 (h3.trans h8.symm)
                                              · exact e0 (h0.trans h3.symm)
                                            · exact e27 (h8.trans h11.symm)
                                        · exact e26 (h7.trans h19.symm)
                                        · exact e49 (h14.trans h19.symm)
                                      · exact e32 (h9.trans h18.symm)
                                      · exact e30 (h9.trans h11.symm)
                                    · exact e48 (h14.trans h18.symm)
                                · exact e25 (h7.trans h16.symm)
                                · exact e51 (h16.trans h30.symm)
                            · exact e7 (h1.trans h28.symm)
                          · exact e8 (h2.trans h10.symm)
                          · exact e4 (h1.trans h2.symm)
                      · exact e23 (h7.trans h11.symm)
                    · exact e15 (h4.trans h23.symm)
                    · exact e38 (h11.trans h23.symm)
                  · rcases f3 (c 21) with h21 | h21 | h21
                    · rcases f3 (c 20) with h20 | h20 | h20
                      · exact e53 (h20.trans h21.symm)
                      · rcases f3 (c 12) with h12 | h12 | h12
                        · rcases f3 (c 22) with h22 | h22 | h22
                          · exact e54 (h21.trans h22.symm)
                          · rcases f3 (c 25) with h25 | h25 | h25
                            · exact e43 (h12.trans h25.symm)
                            · rcases f3 (c 1) with h1 | h1 | h1
                              · exact e6 (h1.trans h26.symm)
                              · exact e5 (h1.trans h25.symm)
                              · rcases f3 (c 2) with h2 | h2 | h2
                                · rcases f3 (c 28) with h28 | h28 | h28
                                  · exact e44 (h12.trans h28.symm)
                                  · rcases f3 (c 23) with h23 | h23 | h23
                                    · rcases f3 (c 30) with h30 | h30 | h30
                                      · exact e10 (h2.trans h30.symm)
                                      · exact e58 (h28.trans h30.symm)
                                      · rcases f3 (c 7) with h7 | h7 | h7
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · exact e25 (h7.trans h16.symm)
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · exact e24 (h7.trans h14.symm)
                                            · exact e47 (h14.trans h16.symm)
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · exact e32 (h9.trans h18.symm)
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · exact e26 (h7.trans h19.symm)
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · exact e1 (h0.trans h18.symm)
                                                    · exact e2 (h0.trans h19.symm)
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · exact e12 (h3.trans h8.symm)
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · exact e28 (h8.trans h15.symm)
                                                          · exact e31 (h9.trans h15.symm)
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e18 (h5.trans h27.symm)
                                                              · exact e33 (h9.trans h27.symm)
                                                              · exact e3 (h0.trans h27.symm)
                                                            · exact e11 (h3.trans h5.symm)
                                                            · exact e17 (h5.trans h15.symm)
                                                        · exact e0 (h0.trans h3.symm)
                                                      · exact e29 (h8.trans h19.symm)
                                                      · exact e27 (h8.trans h11.symm)
                                                  · exact e49 (h14.trans h19.symm)
                                                · exact e30 (h9.trans h11.symm)
                                              · exact e50 (h16.trans h18.symm)
                                              · exact e48 (h14.trans h18.symm)
                                          · exact e51 (h16.trans h30.symm)
                                        · rcases f3 (c 16) with h16 | h16 | h16
                                          · rcases f3 (c 14) with h14 | h14 | h14
                                            · exact e47 (h14.trans h16.symm)
                                            · exact e24 (h7.trans h14.symm)
                                            · rcases f3 (c 18) with h18 | h18 | h18
                                              · exact e50 (h16.trans h18.symm)
                                              · rcases f3 (c 9) with h9 | h9 | h9
                                                · rcases f3 (c 19) with h19 | h19 | h19
                                                  · rcases f3 (c 0) with h0 | h0 | h0
                                                    · exact e2 (h0.trans h19.symm)
                                                    · exact e1 (h0.trans h18.symm)
                                                    · rcases f3 (c 8) with h8 | h8 | h8
                                                      · exact e29 (h8.trans h19.symm)
                                                      · rcases f3 (c 3) with h3 | h3 | h3
                                                        · rcases f3 (c 15) with h15 | h15 | h15
                                                          · exact e31 (h9.trans h15.symm)
                                                          · exact e28 (h8.trans h15.symm)
                                                          · rcases f3 (c 5) with h5 | h5 | h5
                                                            · exact e11 (h3.trans h5.symm)
                                                            · rcases f3 (c 27) with h27 | h27 | h27
                                                              · exact e33 (h9.trans h27.symm)
                                                              · exact e18 (h5.trans h27.symm)
                                                              · exact e3 (h0.trans h27.symm)
                                                            · exact e17 (h5.trans h15.symm)
                                                        · exact e12 (h3.trans h8.symm)
                                                        · exact e0 (h0.trans h3.symm)
                                                      · exact e27 (h8.trans h11.symm)
                                                  · exact e26 (h7.trans h19.symm)
                                                  · exact e49 (h14.trans h19.symm)
                                                · exact e32 (h9.trans h18.symm)
                                                · exact e30 (h9.trans h11.symm)
                                              · exact e48 (h14.trans h18.symm)
                                          · exact e25 (h7.trans h16.symm)
                                          · exact e51 (h16.trans h30.symm)
                                        · exact e23 (h7.trans h11.symm)
                                    · exact e56 (h23.trans h28.symm)
                                    · exact e15 (h4.trans h23.symm)
                                  · exact e7 (h1.trans h28.symm)
                                · exact e8 (h2.trans h10.symm)
                                · exact e4 (h1.trans h2.symm)
                            · exact e40 (h11.trans h25.symm)
                          · exact e21 (h6.trans h22.symm)
                        · exact e42 (h12.trans h20.symm)
                        · exact e13 (h4.trans h12.symm)
                      · exact e36 (h11.trans h20.symm)
                    · exact e55 (h21.trans h29.symm)
                    · exact e14 (h4.trans h21.symm)
                · exact e57 (h24.trans h29.symm)
                · exact e39 (h11.trans h24.symm)
              · exact e22 (h6.trans h29.symm)
            · exact e52 (h17.trans h26.symm)
            · exact e41 (h11.trans h26.symm)
          · exact e45 (h13.trans h17.symm)
          · exact e35 (h11.trans h13.symm)
        · exact e20 (h6.trans h17.symm)
    · exact e34 (h10.trans h11.symm)
