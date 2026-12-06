import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27468_aux

theorem sym : ∀ x y : Fin 3, x ≠ y → ∃ σ : Fin 3 → Fin 3, (∀ u v, σ u = σ v → u = v) ∧ σ x = 0 ∧ σ y = 1 := by
  decide

set_option maxHeartbeats 0 in
theorem core (c : ℕ → Fin 3) (hc : ∀ e ∈ ([(0, 25), (0, 32), (0, 37), (1, 5), (1, 24), (1, 33), (2, 4), (2, 26), (2, 35), (3, 5), (3, 8), (3, 31), (3, 34), (3, 36), (4, 15), (4, 22), (4, 34), (5, 24), (5, 34), (5, 36), (6, 12), (6, 23), (6, 29), (6, 35), (7, 11), (7, 25), (7, 30), (7, 38), (8, 28), (8, 33), (9, 22), (9, 26), (9, 29), (10, 27), (10, 30), (10, 37), (11, 13), (11, 15), (11, 27), (12, 18), (12, 26), (13, 16), (13, 20), (13, 38), (14, 22), (14, 26), (14, 34), (15, 19), (15, 32), (16, 32), (16, 37), (17, 26), (17, 29), (17, 35), (18, 22), (18, 25), (18, 29), (19, 27), (19, 30), (19, 38), (20, 27), (20, 37), (21, 25), (21, 30), (21, 37), (23, 24), (23, 26), (24, 28), (24, 33), (25, 26), (28, 31), (31, 36), (32, 38), (34, 35)] : List (ℕ × ℕ)), c e.1 ≠ c e.2) (h0 : c 0 = 0) (h32 : c 32 = 1) : False := by
  have key : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have e0 : c 0 ≠ c 25 := hc (0, 25) (by simp)
  have e1 : c 0 ≠ c 32 := hc (0, 32) (by simp)
  have e2 : c 0 ≠ c 37 := hc (0, 37) (by simp)
  have e3 : c 1 ≠ c 5 := hc (1, 5) (by simp)
  have e4 : c 1 ≠ c 24 := hc (1, 24) (by simp)
  have e5 : c 1 ≠ c 33 := hc (1, 33) (by simp)
  have e6 : c 2 ≠ c 4 := hc (2, 4) (by simp)
  have e7 : c 2 ≠ c 26 := hc (2, 26) (by simp)
  have e8 : c 2 ≠ c 35 := hc (2, 35) (by simp)
  have e9 : c 3 ≠ c 5 := hc (3, 5) (by simp)
  have e10 : c 3 ≠ c 8 := hc (3, 8) (by simp)
  have e11 : c 3 ≠ c 31 := hc (3, 31) (by simp)
  have e12 : c 3 ≠ c 34 := hc (3, 34) (by simp)
  have e13 : c 3 ≠ c 36 := hc (3, 36) (by simp)
  have e14 : c 4 ≠ c 15 := hc (4, 15) (by simp)
  have e15 : c 4 ≠ c 22 := hc (4, 22) (by simp)
  have e16 : c 4 ≠ c 34 := hc (4, 34) (by simp)
  have e17 : c 5 ≠ c 24 := hc (5, 24) (by simp)
  have e18 : c 5 ≠ c 34 := hc (5, 34) (by simp)
  have e19 : c 5 ≠ c 36 := hc (5, 36) (by simp)
  have e20 : c 6 ≠ c 12 := hc (6, 12) (by simp)
  have e21 : c 6 ≠ c 23 := hc (6, 23) (by simp)
  have e22 : c 6 ≠ c 29 := hc (6, 29) (by simp)
  have e23 : c 6 ≠ c 35 := hc (6, 35) (by simp)
  have e24 : c 7 ≠ c 11 := hc (7, 11) (by simp)
  have e25 : c 7 ≠ c 25 := hc (7, 25) (by simp)
  have e26 : c 7 ≠ c 30 := hc (7, 30) (by simp)
  have e27 : c 7 ≠ c 38 := hc (7, 38) (by simp)
  have e28 : c 8 ≠ c 28 := hc (8, 28) (by simp)
  have e29 : c 8 ≠ c 33 := hc (8, 33) (by simp)
  have e30 : c 9 ≠ c 22 := hc (9, 22) (by simp)
  have e31 : c 9 ≠ c 26 := hc (9, 26) (by simp)
  have e32 : c 9 ≠ c 29 := hc (9, 29) (by simp)
  have e33 : c 10 ≠ c 27 := hc (10, 27) (by simp)
  have e34 : c 10 ≠ c 30 := hc (10, 30) (by simp)
  have e35 : c 10 ≠ c 37 := hc (10, 37) (by simp)
  have e36 : c 11 ≠ c 13 := hc (11, 13) (by simp)
  have e37 : c 11 ≠ c 15 := hc (11, 15) (by simp)
  have e38 : c 11 ≠ c 27 := hc (11, 27) (by simp)
  have e39 : c 12 ≠ c 18 := hc (12, 18) (by simp)
  have e40 : c 12 ≠ c 26 := hc (12, 26) (by simp)
  have e41 : c 13 ≠ c 16 := hc (13, 16) (by simp)
  have e42 : c 13 ≠ c 20 := hc (13, 20) (by simp)
  have e43 : c 13 ≠ c 38 := hc (13, 38) (by simp)
  have e44 : c 14 ≠ c 22 := hc (14, 22) (by simp)
  have e45 : c 14 ≠ c 26 := hc (14, 26) (by simp)
  have e46 : c 14 ≠ c 34 := hc (14, 34) (by simp)
  have e47 : c 15 ≠ c 19 := hc (15, 19) (by simp)
  have e48 : c 15 ≠ c 32 := hc (15, 32) (by simp)
  have e49 : c 16 ≠ c 32 := hc (16, 32) (by simp)
  have e50 : c 16 ≠ c 37 := hc (16, 37) (by simp)
  have e51 : c 17 ≠ c 26 := hc (17, 26) (by simp)
  have e52 : c 17 ≠ c 29 := hc (17, 29) (by simp)
  have e53 : c 17 ≠ c 35 := hc (17, 35) (by simp)
  have e54 : c 18 ≠ c 22 := hc (18, 22) (by simp)
  have e55 : c 18 ≠ c 25 := hc (18, 25) (by simp)
  have e56 : c 18 ≠ c 29 := hc (18, 29) (by simp)
  have e57 : c 19 ≠ c 27 := hc (19, 27) (by simp)
  have e58 : c 19 ≠ c 30 := hc (19, 30) (by simp)
  have e59 : c 19 ≠ c 38 := hc (19, 38) (by simp)
  have e60 : c 20 ≠ c 27 := hc (20, 27) (by simp)
  have e61 : c 20 ≠ c 37 := hc (20, 37) (by simp)
  have e62 : c 21 ≠ c 25 := hc (21, 25) (by simp)
  have e63 : c 21 ≠ c 30 := hc (21, 30) (by simp)
  have e64 : c 21 ≠ c 37 := hc (21, 37) (by simp)
  have e65 : c 23 ≠ c 24 := hc (23, 24) (by simp)
  have e66 : c 23 ≠ c 26 := hc (23, 26) (by simp)
  have e67 : c 24 ≠ c 28 := hc (24, 28) (by simp)
  have e68 : c 24 ≠ c 33 := hc (24, 33) (by simp)
  have e69 : c 25 ≠ c 26 := hc (25, 26) (by simp)
  have e70 : c 28 ≠ c 31 := hc (28, 31) (by simp)
  have e71 : c 31 ≠ c 36 := hc (31, 36) (by simp)
  have e72 : c 32 ≠ c 38 := hc (32, 38) (by simp)
  have e73 : c 34 ≠ c 35 := hc (34, 35) (by simp)
  rcases key (c 25) with h25 | h25 | h25
  · exact e0 (h0.trans h25.symm)
  · rcases key (c 7) with h7 | h7 | h7
    · rcases key (c 38) with h38 | h38 | h38
      · exact e27 (h7.trans h38.symm)
      · exact e72 (h32.trans h38.symm)
      · rcases key (c 11) with h11 | h11 | h11
        · exact e24 (h7.trans h11.symm)
        · rcases key (c 13) with h13 | h13 | h13
          · rcases key (c 16) with h16 | h16 | h16
            · exact e41 (h13.trans h16.symm)
            · exact e49 (h16.trans h32.symm)
            · rcases key (c 37) with h37 | h37 | h37
              · exact e2 (h0.trans h37.symm)
              · rcases key (c 20) with h20 | h20 | h20
                · exact e42 (h13.trans h20.symm)
                · exact e61 (h20.trans h37.symm)
                · rcases key (c 27) with h27 | h27 | h27
                  · rcases key (c 19) with h19 | h19 | h19
                    · exact e57 (h19.trans h27.symm)
                    · rcases key (c 30) with h30 | h30 | h30
                      · exact e26 (h7.trans h30.symm)
                      · exact e58 (h19.trans h30.symm)
                      · rcases key (c 10) with h10 | h10 | h10
                        · exact e33 (h10.trans h27.symm)
                        · exact e35 (h10.trans h37.symm)
                        · exact e34 (h10.trans h30.symm)
                    · exact e59 (h19.trans h38.symm)
                  · exact e38 (h11.trans h27.symm)
                  · exact e60 (h20.trans h27.symm)
              · exact e50 (h16.trans h37.symm)
          · exact e36 (h11.trans h13.symm)
          · exact e43 (h13.trans h38.symm)
        · rcases key (c 15) with h15 | h15 | h15
          · rcases key (c 19) with h19 | h19 | h19
            · exact e47 (h15.trans h19.symm)
            · rcases key (c 27) with h27 | h27 | h27
              · rcases key (c 30) with h30 | h30 | h30
                · exact e26 (h7.trans h30.symm)
                · exact e58 (h19.trans h30.symm)
                · rcases key (c 10) with h10 | h10 | h10
                  · exact e33 (h10.trans h27.symm)
                  · rcases key (c 37) with h37 | h37 | h37
                    · exact e2 (h0.trans h37.symm)
                    · exact e35 (h10.trans h37.symm)
                    · rcases key (c 16) with h16 | h16 | h16
                      · rcases key (c 13) with h13 | h13 | h13
                        · exact e41 (h13.trans h16.symm)
                        · rcases key (c 20) with h20 | h20 | h20
                          · exact e60 (h20.trans h27.symm)
                          · exact e42 (h13.trans h20.symm)
                          · exact e61 (h20.trans h37.symm)
                        · exact e36 (h11.trans h13.symm)
                      · exact e49 (h16.trans h32.symm)
                      · exact e50 (h16.trans h37.symm)
                  · exact e34 (h10.trans h30.symm)
              · exact e57 (h19.trans h27.symm)
              · exact e38 (h11.trans h27.symm)
            · exact e59 (h19.trans h38.symm)
          · exact e48 (h15.trans h32.symm)
          · exact e37 (h11.trans h15.symm)
    · exact e25 (h7.trans h25.symm)
    · rcases key (c 37) with h37 | h37 | h37
      · exact e2 (h0.trans h37.symm)
      · rcases key (c 38) with h38 | h38 | h38
        · rcases key (c 11) with h11 | h11 | h11
          · rcases key (c 15) with h15 | h15 | h15
            · exact e37 (h11.trans h15.symm)
            · exact e48 (h15.trans h32.symm)
            · rcases key (c 19) with h19 | h19 | h19
              · exact e59 (h19.trans h38.symm)
              · rcases key (c 27) with h27 | h27 | h27
                · exact e38 (h11.trans h27.symm)
                · exact e57 (h19.trans h27.symm)
                · rcases key (c 30) with h30 | h30 | h30
                  · rcases key (c 10) with h10 | h10 | h10
                    · exact e34 (h10.trans h30.symm)
                    · exact e35 (h10.trans h37.symm)
                    · exact e33 (h10.trans h27.symm)
                  · exact e58 (h19.trans h30.symm)
                  · exact e26 (h7.trans h30.symm)
              · exact e47 (h15.trans h19.symm)
          · rcases key (c 13) with h13 | h13 | h13
            · exact e43 (h13.trans h38.symm)
            · exact e36 (h11.trans h13.symm)
            · rcases key (c 20) with h20 | h20 | h20
              · rcases key (c 27) with h27 | h27 | h27
                · exact e60 (h20.trans h27.symm)
                · exact e38 (h11.trans h27.symm)
                · rcases key (c 19) with h19 | h19 | h19
                  · exact e59 (h19.trans h38.symm)
                  · rcases key (c 30) with h30 | h30 | h30
                    · rcases key (c 10) with h10 | h10 | h10
                      · exact e34 (h10.trans h30.symm)
                      · exact e35 (h10.trans h37.symm)
                      · exact e33 (h10.trans h27.symm)
                    · exact e58 (h19.trans h30.symm)
                    · exact e26 (h7.trans h30.symm)
                  · exact e57 (h19.trans h27.symm)
              · exact e61 (h20.trans h37.symm)
              · exact e42 (h13.trans h20.symm)
          · exact e24 (h7.trans h11.symm)
        · exact e72 (h32.trans h38.symm)
        · exact e27 (h7.trans h38.symm)
      · rcases key (c 38) with h38 | h38 | h38
        · rcases key (c 21) with h21 | h21 | h21
          · rcases key (c 30) with h30 | h30 | h30
            · exact e63 (h21.trans h30.symm)
            · rcases key (c 19) with h19 | h19 | h19
              · exact e59 (h19.trans h38.symm)
              · exact e58 (h19.trans h30.symm)
              · rcases key (c 15) with h15 | h15 | h15
                · rcases key (c 11) with h11 | h11 | h11
                  · exact e37 (h11.trans h15.symm)
                  · rcases key (c 27) with h27 | h27 | h27
                    · rcases key (c 10) with h10 | h10 | h10
                      · exact e33 (h10.trans h27.symm)
                      · exact e34 (h10.trans h30.symm)
                      · exact e35 (h10.trans h37.symm)
                    · exact e38 (h11.trans h27.symm)
                    · exact e57 (h19.trans h27.symm)
                  · exact e24 (h7.trans h11.symm)
                · exact e48 (h15.trans h32.symm)
                · exact e47 (h15.trans h19.symm)
            · exact e26 (h7.trans h30.symm)
          · exact e62 (h21.trans h25.symm)
          · exact e64 (h21.trans h37.symm)
        · exact e72 (h32.trans h38.symm)
        · exact e27 (h7.trans h38.symm)
  · rcases key (c 15) with h15 | h15 | h15
    · rcases key (c 37) with h37 | h37 | h37
      · exact e2 (h0.trans h37.symm)
      · rcases key (c 21) with h21 | h21 | h21
        · rcases key (c 7) with h7 | h7 | h7
          · rcases key (c 38) with h38 | h38 | h38
            · exact e27 (h7.trans h38.symm)
            · exact e72 (h32.trans h38.symm)
            · rcases key (c 19) with h19 | h19 | h19
              · exact e47 (h15.trans h19.symm)
              · rcases key (c 30) with h30 | h30 | h30
                · exact e26 (h7.trans h30.symm)
                · exact e58 (h19.trans h30.symm)
                · rcases key (c 10) with h10 | h10 | h10
                  · rcases key (c 27) with h27 | h27 | h27
                    · exact e33 (h10.trans h27.symm)
                    · exact e57 (h19.trans h27.symm)
                    · rcases key (c 11) with h11 | h11 | h11
                      · exact e24 (h7.trans h11.symm)
                      · rcases key (c 13) with h13 | h13 | h13
                        · rcases key (c 20) with h20 | h20 | h20
                          · exact e42 (h13.trans h20.symm)
                          · exact e61 (h20.trans h37.symm)
                          · exact e60 (h20.trans h27.symm)
                        · exact e36 (h11.trans h13.symm)
                        · exact e43 (h13.trans h38.symm)
                      · exact e38 (h11.trans h27.symm)
                  · exact e35 (h10.trans h37.symm)
                  · exact e34 (h10.trans h30.symm)
              · exact e59 (h19.trans h38.symm)
          · rcases key (c 11) with h11 | h11 | h11
            · exact e37 (h11.trans h15.symm)
            · exact e24 (h7.trans h11.symm)
            · rcases key (c 30) with h30 | h30 | h30
              · exact e63 (h21.trans h30.symm)
              · exact e26 (h7.trans h30.symm)
              · rcases key (c 19) with h19 | h19 | h19
                · exact e47 (h15.trans h19.symm)
                · rcases key (c 27) with h27 | h27 | h27
                  · rcases key (c 10) with h10 | h10 | h10
                    · exact e33 (h10.trans h27.symm)
                    · exact e35 (h10.trans h37.symm)
                    · exact e34 (h10.trans h30.symm)
                  · exact e57 (h19.trans h27.symm)
                  · exact e38 (h11.trans h27.symm)
                · exact e58 (h19.trans h30.symm)
          · exact e25 (h7.trans h25.symm)
        · exact e64 (h21.trans h37.symm)
        · exact e62 (h21.trans h25.symm)
      · rcases key (c 16) with h16 | h16 | h16
        · rcases key (c 11) with h11 | h11 | h11
          · exact e37 (h11.trans h15.symm)
          · rcases key (c 7) with h7 | h7 | h7
            · rcases key (c 13) with h13 | h13 | h13
              · exact e41 (h13.trans h16.symm)
              · exact e36 (h11.trans h13.symm)
              · rcases key (c 38) with h38 | h38 | h38
                · exact e27 (h7.trans h38.symm)
                · exact e72 (h32.trans h38.symm)
                · exact e43 (h13.trans h38.symm)
            · exact e24 (h7.trans h11.symm)
            · exact e25 (h7.trans h25.symm)
          · rcases key (c 13) with h13 | h13 | h13
            · exact e41 (h13.trans h16.symm)
            · rcases key (c 20) with h20 | h20 | h20
              · rcases key (c 27) with h27 | h27 | h27
                · exact e60 (h20.trans h27.symm)
                · rcases key (c 19) with h19 | h19 | h19
                  · exact e47 (h15.trans h19.symm)
                  · exact e57 (h19.trans h27.symm)
                  · rcases key (c 38) with h38 | h38 | h38
                    · rcases key (c 7) with h7 | h7 | h7
                      · exact e27 (h7.trans h38.symm)
                      · rcases key (c 30) with h30 | h30 | h30
                        · rcases key (c 10) with h10 | h10 | h10
                          · exact e34 (h10.trans h30.symm)
                          · exact e33 (h10.trans h27.symm)
                          · exact e35 (h10.trans h37.symm)
                        · exact e26 (h7.trans h30.symm)
                        · exact e58 (h19.trans h30.symm)
                      · exact e24 (h7.trans h11.symm)
                    · exact e43 (h13.trans h38.symm)
                    · exact e59 (h19.trans h38.symm)
                · exact e38 (h11.trans h27.symm)
              · exact e42 (h13.trans h20.symm)
              · exact e61 (h20.trans h37.symm)
            · exact e36 (h11.trans h13.symm)
        · exact e49 (h16.trans h32.symm)
        · exact e50 (h16.trans h37.symm)
    · exact e48 (h15.trans h32.symm)
    · rcases key (c 26) with h26 | h26 | h26
      · rcases key (c 4) with h4 | h4 | h4
        · rcases key (c 34) with h34 | h34 | h34
          · exact e16 (h4.trans h34.symm)
          · rcases key (c 14) with h14 | h14 | h14
            · exact e45 (h14.trans h26.symm)
            · exact e46 (h14.trans h34.symm)
            · rcases key (c 22) with h22 | h22 | h22
              · exact e15 (h4.trans h22.symm)
              · rcases key (c 18) with h18 | h18 | h18
                · rcases key (c 9) with h9 | h9 | h9
                  · exact e31 (h9.trans h26.symm)
                  · exact e30 (h9.trans h22.symm)
                  · rcases key (c 29) with h29 | h29 | h29
                    · exact e56 (h18.trans h29.symm)
                    · rcases key (c 17) with h17 | h17 | h17
                      · exact e51 (h17.trans h26.symm)
                      · exact e52 (h17.trans h29.symm)
                      · rcases key (c 35) with h35 | h35 | h35
                        · rcases key (c 6) with h6 | h6 | h6
                          · exact e23 (h6.trans h35.symm)
                          · exact e22 (h6.trans h29.symm)
                          · rcases key (c 12) with h12 | h12 | h12
                            · exact e39 (h12.trans h18.symm)
                            · rcases key (c 23) with h23 | h23 | h23
                              · exact e66 (h23.trans h26.symm)
                              · rcases key (c 3) with h3 | h3 | h3
                                · rcases key (c 5) with h5 | h5 | h5
                                  · exact e9 (h3.trans h5.symm)
                                  · exact e18 (h5.trans h34.symm)
                                  · rcases key (c 24) with h24 | h24 | h24
                                    · rcases key (c 1) with h1 | h1 | h1
                                      · exact e4 (h1.trans h24.symm)
                                      · rcases key (c 33) with h33 | h33 | h33
                                        · exact e68 (h24.trans h33.symm)
                                        · exact e5 (h1.trans h33.symm)
                                        · rcases key (c 8) with h8 | h8 | h8
                                          · exact e10 (h3.trans h8.symm)
                                          · rcases key (c 28) with h28 | h28 | h28
                                            · exact e67 (h24.trans h28.symm)
                                            · exact e28 (h8.trans h28.symm)
                                            · rcases key (c 31) with h31 | h31 | h31
                                              · exact e11 (h3.trans h31.symm)
                                              · rcases key (c 36) with h36 | h36 | h36
                                                · exact e13 (h3.trans h36.symm)
                                                · exact e71 (h31.trans h36.symm)
                                                · exact e19 (h5.trans h36.symm)
                                              · exact e70 (h28.trans h31.symm)
                                          · exact e29 (h8.trans h33.symm)
                                      · exact e3 (h1.trans h5.symm)
                                    · exact e65 (h23.trans h24.symm)
                                    · exact e17 (h5.trans h24.symm)
                                · exact e12 (h3.trans h34.symm)
                                · rcases key (c 5) with h5 | h5 | h5
                                  · rcases key (c 24) with h24 | h24 | h24
                                    · exact e17 (h5.trans h24.symm)
                                    · exact e65 (h23.trans h24.symm)
                                    · rcases key (c 1) with h1 | h1 | h1
                                      · exact e3 (h1.trans h5.symm)
                                      · rcases key (c 33) with h33 | h33 | h33
                                        · rcases key (c 8) with h8 | h8 | h8
                                          · exact e29 (h8.trans h33.symm)
                                          · rcases key (c 28) with h28 | h28 | h28
                                            · rcases key (c 31) with h31 | h31 | h31
                                              · exact e70 (h28.trans h31.symm)
                                              · rcases key (c 36) with h36 | h36 | h36
                                                · exact e19 (h5.trans h36.symm)
                                                · exact e71 (h31.trans h36.symm)
                                                · exact e13 (h3.trans h36.symm)
                                              · exact e11 (h3.trans h31.symm)
                                            · exact e28 (h8.trans h28.symm)
                                            · exact e67 (h24.trans h28.symm)
                                          · exact e10 (h3.trans h8.symm)
                                        · exact e5 (h1.trans h33.symm)
                                        · exact e68 (h24.trans h33.symm)
                                      · exact e4 (h1.trans h24.symm)
                                  · exact e18 (h5.trans h34.symm)
                                  · exact e9 (h3.trans h5.symm)
                              · exact e21 (h6.trans h23.symm)
                            · exact e20 (h6.trans h12.symm)
                        · exact e73 (h34.trans h35.symm)
                        · exact e53 (h17.trans h35.symm)
                    · exact e32 (h9.trans h29.symm)
                · exact e54 (h18.trans h22.symm)
                · exact e55 (h18.trans h25.symm)
              · exact e44 (h14.trans h22.symm)
          · rcases key (c 14) with h14 | h14 | h14
            · exact e45 (h14.trans h26.symm)
            · rcases key (c 22) with h22 | h22 | h22
              · exact e15 (h4.trans h22.symm)
              · exact e44 (h14.trans h22.symm)
              · rcases key (c 9) with h9 | h9 | h9
                · exact e31 (h9.trans h26.symm)
                · rcases key (c 3) with h3 | h3 | h3
                  · rcases key (c 5) with h5 | h5 | h5
                    · exact e9 (h3.trans h5.symm)
                    · rcases key (c 36) with h36 | h36 | h36
                      · exact e13 (h3.trans h36.symm)
                      · exact e19 (h5.trans h36.symm)
                      · rcases key (c 31) with h31 | h31 | h31
                        · exact e11 (h3.trans h31.symm)
                        · rcases key (c 24) with h24 | h24 | h24
                          · rcases key (c 1) with h1 | h1 | h1
                            · exact e4 (h1.trans h24.symm)
                            · exact e3 (h1.trans h5.symm)
                            · rcases key (c 28) with h28 | h28 | h28
                              · exact e67 (h24.trans h28.symm)
                              · exact e70 (h28.trans h31.symm)
                              · rcases key (c 8) with h8 | h8 | h8
                                · exact e10 (h3.trans h8.symm)
                                · rcases key (c 33) with h33 | h33 | h33
                                  · exact e68 (h24.trans h33.symm)
                                  · exact e29 (h8.trans h33.symm)
                                  · exact e5 (h1.trans h33.symm)
                                · exact e28 (h8.trans h28.symm)
                          · exact e17 (h5.trans h24.symm)
                          · rcases key (c 23) with h23 | h23 | h23
                            · exact e66 (h23.trans h26.symm)
                            · rcases key (c 6) with h6 | h6 | h6
                              · rcases key (c 29) with h29 | h29 | h29
                                · exact e22 (h6.trans h29.symm)
                                · exact e32 (h9.trans h29.symm)
                                · rcases key (c 35) with h35 | h35 | h35
                                  · exact e23 (h6.trans h35.symm)
                                  · rcases key (c 17) with h17 | h17 | h17
                                    · exact e51 (h17.trans h26.symm)
                                    · exact e53 (h17.trans h35.symm)
                                    · exact e52 (h17.trans h29.symm)
                                  · exact e73 (h34.trans h35.symm)
                              · exact e21 (h6.trans h23.symm)
                              · rcases key (c 29) with h29 | h29 | h29
                                · rcases key (c 18) with h18 | h18 | h18
                                  · exact e56 (h18.trans h29.symm)
                                  · rcases key (c 12) with h12 | h12 | h12
                                    · exact e40 (h12.trans h26.symm)
                                    · exact e39 (h12.trans h18.symm)
                                    · exact e20 (h6.trans h12.symm)
                                  · exact e54 (h18.trans h22.symm)
                                · exact e32 (h9.trans h29.symm)
                                · exact e22 (h6.trans h29.symm)
                            · exact e65 (h23.trans h24.symm)
                        · exact e71 (h31.trans h36.symm)
                    · exact e18 (h5.trans h34.symm)
                  · rcases key (c 5) with h5 | h5 | h5
                    · rcases key (c 36) with h36 | h36 | h36
                      · exact e19 (h5.trans h36.symm)
                      · exact e13 (h3.trans h36.symm)
                      · rcases key (c 31) with h31 | h31 | h31
                        · rcases key (c 24) with h24 | h24 | h24
                          · exact e17 (h5.trans h24.symm)
                          · rcases key (c 1) with h1 | h1 | h1
                            · exact e3 (h1.trans h5.symm)
                            · exact e4 (h1.trans h24.symm)
                            · rcases key (c 28) with h28 | h28 | h28
                              · exact e70 (h28.trans h31.symm)
                              · exact e67 (h24.trans h28.symm)
                              · rcases key (c 8) with h8 | h8 | h8
                                · rcases key (c 33) with h33 | h33 | h33
                                  · exact e29 (h8.trans h33.symm)
                                  · exact e68 (h24.trans h33.symm)
                                  · exact e5 (h1.trans h33.symm)
                                · exact e10 (h3.trans h8.symm)
                                · exact e28 (h8.trans h28.symm)
                          · rcases key (c 23) with h23 | h23 | h23
                            · exact e66 (h23.trans h26.symm)
                            · rcases key (c 6) with h6 | h6 | h6
                              · rcases key (c 29) with h29 | h29 | h29
                                · exact e22 (h6.trans h29.symm)
                                · exact e32 (h9.trans h29.symm)
                                · rcases key (c 35) with h35 | h35 | h35
                                  · exact e23 (h6.trans h35.symm)
                                  · rcases key (c 17) with h17 | h17 | h17
                                    · exact e51 (h17.trans h26.symm)
                                    · exact e53 (h17.trans h35.symm)
                                    · exact e52 (h17.trans h29.symm)
                                  · exact e73 (h34.trans h35.symm)
                              · exact e21 (h6.trans h23.symm)
                              · rcases key (c 29) with h29 | h29 | h29
                                · rcases key (c 18) with h18 | h18 | h18
                                  · exact e56 (h18.trans h29.symm)
                                  · rcases key (c 12) with h12 | h12 | h12
                                    · exact e40 (h12.trans h26.symm)
                                    · exact e39 (h12.trans h18.symm)
                                    · exact e20 (h6.trans h12.symm)
                                  · exact e54 (h18.trans h22.symm)
                                · exact e32 (h9.trans h29.symm)
                                · exact e22 (h6.trans h29.symm)
                            · exact e65 (h23.trans h24.symm)
                        · exact e11 (h3.trans h31.symm)
                        · exact e71 (h31.trans h36.symm)
                    · exact e9 (h3.trans h5.symm)
                    · exact e18 (h5.trans h34.symm)
                  · exact e12 (h3.trans h34.symm)
                · exact e30 (h9.trans h22.symm)
            · exact e46 (h14.trans h34.symm)
        · rcases key (c 2) with h2 | h2 | h2
          · exact e7 (h2.trans h26.symm)
          · exact e6 (h2.trans h4.symm)
          · rcases key (c 7) with h7 | h7 | h7
            · rcases key (c 11) with h11 | h11 | h11
              · exact e24 (h7.trans h11.symm)
              · rcases key (c 38) with h38 | h38 | h38
                · exact e27 (h7.trans h38.symm)
                · exact e72 (h32.trans h38.symm)
                · rcases key (c 13) with h13 | h13 | h13
                  · rcases key (c 16) with h16 | h16 | h16
                    · exact e41 (h13.trans h16.symm)
                    · exact e49 (h16.trans h32.symm)
                    · rcases key (c 37) with h37 | h37 | h37
                      · exact e2 (h0.trans h37.symm)
                      · rcases key (c 20) with h20 | h20 | h20
                        · exact e42 (h13.trans h20.symm)
                        · exact e61 (h20.trans h37.symm)
                        · rcases key (c 27) with h27 | h27 | h27
                          · rcases key (c 19) with h19 | h19 | h19
                            · exact e57 (h19.trans h27.symm)
                            · rcases key (c 30) with h30 | h30 | h30
                              · exact e26 (h7.trans h30.symm)
                              · exact e58 (h19.trans h30.symm)
                              · rcases key (c 10) with h10 | h10 | h10
                                · exact e33 (h10.trans h27.symm)
                                · exact e35 (h10.trans h37.symm)
                                · exact e34 (h10.trans h30.symm)
                            · exact e47 (h15.trans h19.symm)
                          · exact e38 (h11.trans h27.symm)
                          · exact e60 (h20.trans h27.symm)
                      · exact e50 (h16.trans h37.symm)
                  · exact e36 (h11.trans h13.symm)
                  · exact e43 (h13.trans h38.symm)
              · exact e37 (h11.trans h15.symm)
            · rcases key (c 11) with h11 | h11 | h11
              · rcases key (c 18) with h18 | h18 | h18
                · rcases key (c 22) with h22 | h22 | h22
                  · exact e54 (h18.trans h22.symm)
                  · exact e15 (h4.trans h22.symm)
                  · rcases key (c 9) with h9 | h9 | h9
                    · exact e31 (h9.trans h26.symm)
                    · rcases key (c 29) with h29 | h29 | h29
                      · exact e56 (h18.trans h29.symm)
                      · exact e32 (h9.trans h29.symm)
                      · rcases key (c 14) with h14 | h14 | h14
                        · exact e45 (h14.trans h26.symm)
                        · rcases key (c 17) with h17 | h17 | h17
                          · exact e51 (h17.trans h26.symm)
                          · rcases key (c 35) with h35 | h35 | h35
                            · rcases key (c 34) with h34 | h34 | h34
                              · exact e73 (h34.trans h35.symm)
                              · exact e16 (h4.trans h34.symm)
                              · rcases key (c 6) with h6 | h6 | h6
                                · exact e23 (h6.trans h35.symm)
                                · rcases key (c 12) with h12 | h12 | h12
                                  · exact e39 (h12.trans h18.symm)
                                  · exact e20 (h6.trans h12.symm)
                                  · rcases key (c 23) with h23 | h23 | h23
                                    · exact e66 (h23.trans h26.symm)
                                    · exact e21 (h6.trans h23.symm)
                                    · rcases key (c 3) with h3 | h3 | h3
                                      · rcases key (c 5) with h5 | h5 | h5
                                        · exact e9 (h3.trans h5.symm)
                                        · rcases key (c 24) with h24 | h24 | h24
                                          · rcases key (c 1) with h1 | h1 | h1
                                            · exact e4 (h1.trans h24.symm)
                                            · exact e3 (h1.trans h5.symm)
                                            · rcases key (c 33) with h33 | h33 | h33
                                              · exact e68 (h24.trans h33.symm)
                                              · rcases key (c 8) with h8 | h8 | h8
                                                · exact e10 (h3.trans h8.symm)
                                                · exact e29 (h8.trans h33.symm)
                                                · rcases key (c 28) with h28 | h28 | h28
                                                  · exact e67 (h24.trans h28.symm)
                                                  · rcases key (c 31) with h31 | h31 | h31
                                                    · exact e11 (h3.trans h31.symm)
                                                    · exact e70 (h28.trans h31.symm)
                                                    · rcases key (c 36) with h36 | h36 | h36
                                                      · exact e13 (h3.trans h36.symm)
                                                      · exact e19 (h5.trans h36.symm)
                                                      · exact e71 (h31.trans h36.symm)
                                                  · exact e28 (h8.trans h28.symm)
                                              · exact e5 (h1.trans h33.symm)
                                          · exact e17 (h5.trans h24.symm)
                                          · exact e65 (h23.trans h24.symm)
                                        · exact e18 (h5.trans h34.symm)
                                      · rcases key (c 5) with h5 | h5 | h5
                                        · rcases key (c 24) with h24 | h24 | h24
                                          · exact e17 (h5.trans h24.symm)
                                          · rcases key (c 1) with h1 | h1 | h1
                                            · exact e3 (h1.trans h5.symm)
                                            · exact e4 (h1.trans h24.symm)
                                            · rcases key (c 33) with h33 | h33 | h33
                                              · rcases key (c 8) with h8 | h8 | h8
                                                · exact e29 (h8.trans h33.symm)
                                                · exact e10 (h3.trans h8.symm)
                                                · rcases key (c 28) with h28 | h28 | h28
                                                  · rcases key (c 31) with h31 | h31 | h31
                                                    · exact e70 (h28.trans h31.symm)
                                                    · exact e11 (h3.trans h31.symm)
                                                    · rcases key (c 36) with h36 | h36 | h36
                                                      · exact e19 (h5.trans h36.symm)
                                                      · exact e13 (h3.trans h36.symm)
                                                      · exact e71 (h31.trans h36.symm)
                                                  · exact e67 (h24.trans h28.symm)
                                                  · exact e28 (h8.trans h28.symm)
                                              · exact e68 (h24.trans h33.symm)
                                              · exact e5 (h1.trans h33.symm)
                                          · exact e65 (h23.trans h24.symm)
                                        · exact e9 (h3.trans h5.symm)
                                        · exact e18 (h5.trans h34.symm)
                                      · exact e12 (h3.trans h34.symm)
                                · exact e22 (h6.trans h29.symm)
                            · exact e53 (h17.trans h35.symm)
                            · exact e8 (h2.trans h35.symm)
                          · exact e52 (h17.trans h29.symm)
                        · exact e44 (h14.trans h22.symm)
                    · exact e30 (h9.trans h22.symm)
                · rcases key (c 12) with h12 | h12 | h12
                  · exact e40 (h12.trans h26.symm)
                  · exact e39 (h12.trans h18.symm)
                  · rcases key (c 6) with h6 | h6 | h6
                    · rcases key (c 29) with h29 | h29 | h29
                      · exact e22 (h6.trans h29.symm)
                      · exact e56 (h18.trans h29.symm)
                      · rcases key (c 35) with h35 | h35 | h35
                        · exact e23 (h6.trans h35.symm)
                        · rcases key (c 17) with h17 | h17 | h17
                          · exact e51 (h17.trans h26.symm)
                          · exact e53 (h17.trans h35.symm)
                          · exact e52 (h17.trans h29.symm)
                        · exact e8 (h2.trans h35.symm)
                    · rcases key (c 35) with h35 | h35 | h35
                      · rcases key (c 34) with h34 | h34 | h34
                        · exact e73 (h34.trans h35.symm)
                        · exact e16 (h4.trans h34.symm)
                        · rcases key (c 14) with h14 | h14 | h14
                          · exact e45 (h14.trans h26.symm)
                          · rcases key (c 23) with h23 | h23 | h23
                            · exact e66 (h23.trans h26.symm)
                            · exact e21 (h6.trans h23.symm)
                            · rcases key (c 3) with h3 | h3 | h3
                              · rcases key (c 5) with h5 | h5 | h5
                                · exact e9 (h3.trans h5.symm)
                                · rcases key (c 24) with h24 | h24 | h24
                                  · rcases key (c 1) with h1 | h1 | h1
                                    · exact e4 (h1.trans h24.symm)
                                    · exact e3 (h1.trans h5.symm)
                                    · rcases key (c 33) with h33 | h33 | h33
                                      · exact e68 (h24.trans h33.symm)
                                      · rcases key (c 8) with h8 | h8 | h8
                                        · exact e10 (h3.trans h8.symm)
                                        · exact e29 (h8.trans h33.symm)
                                        · rcases key (c 28) with h28 | h28 | h28
                                          · exact e67 (h24.trans h28.symm)
                                          · rcases key (c 31) with h31 | h31 | h31
                                            · exact e11 (h3.trans h31.symm)
                                            · exact e70 (h28.trans h31.symm)
                                            · rcases key (c 36) with h36 | h36 | h36
                                              · exact e13 (h3.trans h36.symm)
                                              · exact e19 (h5.trans h36.symm)
                                              · exact e71 (h31.trans h36.symm)
                                          · exact e28 (h8.trans h28.symm)
                                      · exact e5 (h1.trans h33.symm)
                                  · exact e17 (h5.trans h24.symm)
                                  · exact e65 (h23.trans h24.symm)
                                · exact e18 (h5.trans h34.symm)
                              · rcases key (c 5) with h5 | h5 | h5
                                · rcases key (c 24) with h24 | h24 | h24
                                  · exact e17 (h5.trans h24.symm)
                                  · rcases key (c 1) with h1 | h1 | h1
                                    · exact e3 (h1.trans h5.symm)
                                    · exact e4 (h1.trans h24.symm)
                                    · rcases key (c 33) with h33 | h33 | h33
                                      · rcases key (c 8) with h8 | h8 | h8
                                        · exact e29 (h8.trans h33.symm)
                                        · exact e10 (h3.trans h8.symm)
                                        · rcases key (c 28) with h28 | h28 | h28
                                          · rcases key (c 31) with h31 | h31 | h31
                                            · exact e70 (h28.trans h31.symm)
                                            · exact e11 (h3.trans h31.symm)
                                            · rcases key (c 36) with h36 | h36 | h36
                                              · exact e19 (h5.trans h36.symm)
                                              · exact e13 (h3.trans h36.symm)
                                              · exact e71 (h31.trans h36.symm)
                                          · exact e67 (h24.trans h28.symm)
                                          · exact e28 (h8.trans h28.symm)
                                      · exact e68 (h24.trans h33.symm)
                                      · exact e5 (h1.trans h33.symm)
                                  · exact e65 (h23.trans h24.symm)
                                · exact e9 (h3.trans h5.symm)
                                · exact e18 (h5.trans h34.symm)
                              · exact e12 (h3.trans h34.symm)
                          · exact e46 (h14.trans h34.symm)
                      · exact e23 (h6.trans h35.symm)
                      · exact e8 (h2.trans h35.symm)
                    · exact e20 (h6.trans h12.symm)
                · exact e55 (h18.trans h25.symm)
              · exact e24 (h7.trans h11.symm)
              · exact e37 (h11.trans h15.symm)
            · exact e25 (h7.trans h25.symm)
        · exact e14 (h4.trans h15.symm)
      · rcases key (c 4) with h4 | h4 | h4
        · rcases key (c 2) with h2 | h2 | h2
          · exact e6 (h2.trans h4.symm)
          · exact e7 (h2.trans h26.symm)
          · rcases key (c 7) with h7 | h7 | h7
            · rcases key (c 11) with h11 | h11 | h11
              · exact e24 (h7.trans h11.symm)
              · rcases key (c 38) with h38 | h38 | h38
                · exact e27 (h7.trans h38.symm)
                · exact e72 (h32.trans h38.symm)
                · rcases key (c 13) with h13 | h13 | h13
                  · rcases key (c 16) with h16 | h16 | h16
                    · exact e41 (h13.trans h16.symm)
                    · exact e49 (h16.trans h32.symm)
                    · rcases key (c 37) with h37 | h37 | h37
                      · exact e2 (h0.trans h37.symm)
                      · rcases key (c 20) with h20 | h20 | h20
                        · exact e42 (h13.trans h20.symm)
                        · exact e61 (h20.trans h37.symm)
                        · rcases key (c 27) with h27 | h27 | h27
                          · rcases key (c 19) with h19 | h19 | h19
                            · exact e57 (h19.trans h27.symm)
                            · rcases key (c 30) with h30 | h30 | h30
                              · exact e26 (h7.trans h30.symm)
                              · exact e58 (h19.trans h30.symm)
                              · rcases key (c 10) with h10 | h10 | h10
                                · exact e33 (h10.trans h27.symm)
                                · exact e35 (h10.trans h37.symm)
                                · exact e34 (h10.trans h30.symm)
                            · exact e47 (h15.trans h19.symm)
                          · exact e38 (h11.trans h27.symm)
                          · exact e60 (h20.trans h27.symm)
                      · exact e50 (h16.trans h37.symm)
                  · exact e36 (h11.trans h13.symm)
                  · exact e43 (h13.trans h38.symm)
              · exact e37 (h11.trans h15.symm)
            · rcases key (c 11) with h11 | h11 | h11
              · rcases key (c 18) with h18 | h18 | h18
                · rcases key (c 12) with h12 | h12 | h12
                  · exact e39 (h12.trans h18.symm)
                  · exact e40 (h12.trans h26.symm)
                  · rcases key (c 6) with h6 | h6 | h6
                    · rcases key (c 35) with h35 | h35 | h35
                      · exact e23 (h6.trans h35.symm)
                      · rcases key (c 34) with h34 | h34 | h34
                        · exact e16 (h4.trans h34.symm)
                        · exact e73 (h34.trans h35.symm)
                        · rcases key (c 14) with h14 | h14 | h14
                          · rcases key (c 23) with h23 | h23 | h23
                            · exact e21 (h6.trans h23.symm)
                            · exact e66 (h23.trans h26.symm)
                            · rcases key (c 3) with h3 | h3 | h3
                              · rcases key (c 5) with h5 | h5 | h5
                                · exact e9 (h3.trans h5.symm)
                                · rcases key (c 24) with h24 | h24 | h24
                                  · rcases key (c 1) with h1 | h1 | h1
                                    · exact e4 (h1.trans h24.symm)
                                    · exact e3 (h1.trans h5.symm)
                                    · rcases key (c 33) with h33 | h33 | h33
                                      · exact e68 (h24.trans h33.symm)
                                      · rcases key (c 8) with h8 | h8 | h8
                                        · exact e10 (h3.trans h8.symm)
                                        · exact e29 (h8.trans h33.symm)
                                        · rcases key (c 28) with h28 | h28 | h28
                                          · exact e67 (h24.trans h28.symm)
                                          · rcases key (c 31) with h31 | h31 | h31
                                            · exact e11 (h3.trans h31.symm)
                                            · exact e70 (h28.trans h31.symm)
                                            · rcases key (c 36) with h36 | h36 | h36
                                              · exact e13 (h3.trans h36.symm)
                                              · exact e19 (h5.trans h36.symm)
                                              · exact e71 (h31.trans h36.symm)
                                          · exact e28 (h8.trans h28.symm)
                                      · exact e5 (h1.trans h33.symm)
                                  · exact e17 (h5.trans h24.symm)
                                  · exact e65 (h23.trans h24.symm)
                                · exact e18 (h5.trans h34.symm)
                              · rcases key (c 5) with h5 | h5 | h5
                                · rcases key (c 24) with h24 | h24 | h24
                                  · exact e17 (h5.trans h24.symm)
                                  · rcases key (c 1) with h1 | h1 | h1
                                    · exact e3 (h1.trans h5.symm)
                                    · exact e4 (h1.trans h24.symm)
                                    · rcases key (c 33) with h33 | h33 | h33
                                      · rcases key (c 8) with h8 | h8 | h8
                                        · exact e29 (h8.trans h33.symm)
                                        · exact e10 (h3.trans h8.symm)
                                        · rcases key (c 28) with h28 | h28 | h28
                                          · rcases key (c 31) with h31 | h31 | h31
                                            · exact e70 (h28.trans h31.symm)
                                            · exact e11 (h3.trans h31.symm)
                                            · rcases key (c 36) with h36 | h36 | h36
                                              · exact e19 (h5.trans h36.symm)
                                              · exact e13 (h3.trans h36.symm)
                                              · exact e71 (h31.trans h36.symm)
                                          · exact e67 (h24.trans h28.symm)
                                          · exact e28 (h8.trans h28.symm)
                                      · exact e68 (h24.trans h33.symm)
                                      · exact e5 (h1.trans h33.symm)
                                  · exact e65 (h23.trans h24.symm)
                                · exact e9 (h3.trans h5.symm)
                                · exact e18 (h5.trans h34.symm)
                              · exact e12 (h3.trans h34.symm)
                          · exact e45 (h14.trans h26.symm)
                          · exact e46 (h14.trans h34.symm)
                      · exact e8 (h2.trans h35.symm)
                    · rcases key (c 29) with h29 | h29 | h29
                      · exact e56 (h18.trans h29.symm)
                      · exact e22 (h6.trans h29.symm)
                      · rcases key (c 35) with h35 | h35 | h35
                        · rcases key (c 17) with h17 | h17 | h17
                          · exact e53 (h17.trans h35.symm)
                          · exact e51 (h17.trans h26.symm)
                          · exact e52 (h17.trans h29.symm)
                        · exact e23 (h6.trans h35.symm)
                        · exact e8 (h2.trans h35.symm)
                    · exact e20 (h6.trans h12.symm)
                · rcases key (c 22) with h22 | h22 | h22
                  · exact e15 (h4.trans h22.symm)
                  · exact e54 (h18.trans h22.symm)
                  · rcases key (c 9) with h9 | h9 | h9
                    · rcases key (c 29) with h29 | h29 | h29
                      · exact e32 (h9.trans h29.symm)
                      · exact e56 (h18.trans h29.symm)
                      · rcases key (c 14) with h14 | h14 | h14
                        · rcases key (c 17) with h17 | h17 | h17
                          · rcases key (c 35) with h35 | h35 | h35
                            · exact e53 (h17.trans h35.symm)
                            · rcases key (c 34) with h34 | h34 | h34
                              · exact e16 (h4.trans h34.symm)
                              · exact e73 (h34.trans h35.symm)
                              · rcases key (c 6) with h6 | h6 | h6
                                · rcases key (c 12) with h12 | h12 | h12
                                  · exact e20 (h6.trans h12.symm)
                                  · exact e39 (h12.trans h18.symm)
                                  · rcases key (c 23) with h23 | h23 | h23
                                    · exact e21 (h6.trans h23.symm)
                                    · exact e66 (h23.trans h26.symm)
                                    · rcases key (c 3) with h3 | h3 | h3
                                      · rcases key (c 5) with h5 | h5 | h5
                                        · exact e9 (h3.trans h5.symm)
                                        · rcases key (c 24) with h24 | h24 | h24
                                          · rcases key (c 1) with h1 | h1 | h1
                                            · exact e4 (h1.trans h24.symm)
                                            · exact e3 (h1.trans h5.symm)
                                            · rcases key (c 33) with h33 | h33 | h33
                                              · exact e68 (h24.trans h33.symm)
                                              · rcases key (c 8) with h8 | h8 | h8
                                                · exact e10 (h3.trans h8.symm)
                                                · exact e29 (h8.trans h33.symm)
                                                · rcases key (c 28) with h28 | h28 | h28
                                                  · exact e67 (h24.trans h28.symm)
                                                  · rcases key (c 31) with h31 | h31 | h31
                                                    · exact e11 (h3.trans h31.symm)
                                                    · exact e70 (h28.trans h31.symm)
                                                    · rcases key (c 36) with h36 | h36 | h36
                                                      · exact e13 (h3.trans h36.symm)
                                                      · exact e19 (h5.trans h36.symm)
                                                      · exact e71 (h31.trans h36.symm)
                                                  · exact e28 (h8.trans h28.symm)
                                              · exact e5 (h1.trans h33.symm)
                                          · exact e17 (h5.trans h24.symm)
                                          · exact e65 (h23.trans h24.symm)
                                        · exact e18 (h5.trans h34.symm)
                                      · rcases key (c 5) with h5 | h5 | h5
                                        · rcases key (c 24) with h24 | h24 | h24
                                          · exact e17 (h5.trans h24.symm)
                                          · rcases key (c 1) with h1 | h1 | h1
                                            · exact e3 (h1.trans h5.symm)
                                            · exact e4 (h1.trans h24.symm)
                                            · rcases key (c 33) with h33 | h33 | h33
                                              · rcases key (c 8) with h8 | h8 | h8
                                                · exact e29 (h8.trans h33.symm)
                                                · exact e10 (h3.trans h8.symm)
                                                · rcases key (c 28) with h28 | h28 | h28
                                                  · rcases key (c 31) with h31 | h31 | h31
                                                    · exact e70 (h28.trans h31.symm)
                                                    · exact e11 (h3.trans h31.symm)
                                                    · rcases key (c 36) with h36 | h36 | h36
                                                      · exact e19 (h5.trans h36.symm)
                                                      · exact e13 (h3.trans h36.symm)
                                                      · exact e71 (h31.trans h36.symm)
                                                  · exact e67 (h24.trans h28.symm)
                                                  · exact e28 (h8.trans h28.symm)
                                              · exact e68 (h24.trans h33.symm)
                                              · exact e5 (h1.trans h33.symm)
                                          · exact e65 (h23.trans h24.symm)
                                        · exact e9 (h3.trans h5.symm)
                                        · exact e18 (h5.trans h34.symm)
                                      · exact e12 (h3.trans h34.symm)
                                · exact e23 (h6.trans h35.symm)
                                · exact e22 (h6.trans h29.symm)
                            · exact e8 (h2.trans h35.symm)
                          · exact e51 (h17.trans h26.symm)
                          · exact e52 (h17.trans h29.symm)
                        · exact e45 (h14.trans h26.symm)
                        · exact e44 (h14.trans h22.symm)
                    · exact e31 (h9.trans h26.symm)
                    · exact e30 (h9.trans h22.symm)
                · exact e55 (h18.trans h25.symm)
              · exact e24 (h7.trans h11.symm)
              · exact e37 (h11.trans h15.symm)
            · exact e25 (h7.trans h25.symm)
        · rcases key (c 34) with h34 | h34 | h34
          · rcases key (c 14) with h14 | h14 | h14
            · exact e46 (h14.trans h34.symm)
            · exact e45 (h14.trans h26.symm)
            · rcases key (c 22) with h22 | h22 | h22
              · rcases key (c 18) with h18 | h18 | h18
                · exact e54 (h18.trans h22.symm)
                · rcases key (c 9) with h9 | h9 | h9
                  · exact e30 (h9.trans h22.symm)
                  · exact e31 (h9.trans h26.symm)
                  · rcases key (c 29) with h29 | h29 | h29
                    · rcases key (c 17) with h17 | h17 | h17
                      · exact e52 (h17.trans h29.symm)
                      · exact e51 (h17.trans h26.symm)
                      · rcases key (c 35) with h35 | h35 | h35
                        · exact e73 (h34.trans h35.symm)
                        · rcases key (c 6) with h6 | h6 | h6
                          · exact e22 (h6.trans h29.symm)
                          · exact e23 (h6.trans h35.symm)
                          · rcases key (c 12) with h12 | h12 | h12
                            · rcases key (c 23) with h23 | h23 | h23
                              · rcases key (c 3) with h3 | h3 | h3
                                · exact e12 (h3.trans h34.symm)
                                · rcases key (c 5) with h5 | h5 | h5
                                  · exact e18 (h5.trans h34.symm)
                                  · exact e9 (h3.trans h5.symm)
                                  · rcases key (c 24) with h24 | h24 | h24
                                    · exact e65 (h23.trans h24.symm)
                                    · rcases key (c 1) with h1 | h1 | h1
                                      · rcases key (c 33) with h33 | h33 | h33
                                        · exact e5 (h1.trans h33.symm)
                                        · exact e68 (h24.trans h33.symm)
                                        · rcases key (c 8) with h8 | h8 | h8
                                          · rcases key (c 28) with h28 | h28 | h28
                                            · exact e28 (h8.trans h28.symm)
                                            · exact e67 (h24.trans h28.symm)
                                            · rcases key (c 31) with h31 | h31 | h31
                                              · rcases key (c 36) with h36 | h36 | h36
                                                · exact e71 (h31.trans h36.symm)
                                                · exact e13 (h3.trans h36.symm)
                                                · exact e19 (h5.trans h36.symm)
                                              · exact e11 (h3.trans h31.symm)
                                              · exact e70 (h28.trans h31.symm)
                                          · exact e10 (h3.trans h8.symm)
                                          · exact e29 (h8.trans h33.symm)
                                      · exact e4 (h1.trans h24.symm)
                                      · exact e3 (h1.trans h5.symm)
                                    · exact e17 (h5.trans h24.symm)
                                · rcases key (c 5) with h5 | h5 | h5
                                  · exact e18 (h5.trans h34.symm)
                                  · rcases key (c 24) with h24 | h24 | h24
                                    · exact e65 (h23.trans h24.symm)
                                    · exact e17 (h5.trans h24.symm)
                                    · rcases key (c 1) with h1 | h1 | h1
                                      · rcases key (c 33) with h33 | h33 | h33
                                        · exact e5 (h1.trans h33.symm)
                                        · rcases key (c 8) with h8 | h8 | h8
                                          · rcases key (c 28) with h28 | h28 | h28
                                            · exact e28 (h8.trans h28.symm)
                                            · rcases key (c 31) with h31 | h31 | h31
                                              · rcases key (c 36) with h36 | h36 | h36
                                                · exact e71 (h31.trans h36.symm)
                                                · exact e19 (h5.trans h36.symm)
                                                · exact e13 (h3.trans h36.symm)
                                              · exact e70 (h28.trans h31.symm)
                                              · exact e11 (h3.trans h31.symm)
                                            · exact e67 (h24.trans h28.symm)
                                          · exact e29 (h8.trans h33.symm)
                                          · exact e10 (h3.trans h8.symm)
                                        · exact e68 (h24.trans h33.symm)
                                      · exact e3 (h1.trans h5.symm)
                                      · exact e4 (h1.trans h24.symm)
                                  · exact e9 (h3.trans h5.symm)
                              · exact e66 (h23.trans h26.symm)
                              · exact e21 (h6.trans h23.symm)
                            · exact e39 (h12.trans h18.symm)
                            · exact e20 (h6.trans h12.symm)
                        · exact e53 (h17.trans h35.symm)
                    · exact e56 (h18.trans h29.symm)
                    · exact e32 (h9.trans h29.symm)
                · exact e55 (h18.trans h25.symm)
              · exact e15 (h4.trans h22.symm)
              · exact e44 (h14.trans h22.symm)
          · exact e16 (h4.trans h34.symm)
          · rcases key (c 14) with h14 | h14 | h14
            · rcases key (c 22) with h22 | h22 | h22
              · exact e44 (h14.trans h22.symm)
              · exact e15 (h4.trans h22.symm)
              · rcases key (c 9) with h9 | h9 | h9
                · rcases key (c 3) with h3 | h3 | h3
                  · rcases key (c 5) with h5 | h5 | h5
                    · exact e9 (h3.trans h5.symm)
                    · rcases key (c 36) with h36 | h36 | h36
                      · exact e13 (h3.trans h36.symm)
                      · exact e19 (h5.trans h36.symm)
                      · rcases key (c 31) with h31 | h31 | h31
                        · exact e11 (h3.trans h31.symm)
                        · rcases key (c 24) with h24 | h24 | h24
                          · rcases key (c 1) with h1 | h1 | h1
                            · exact e4 (h1.trans h24.symm)
                            · exact e3 (h1.trans h5.symm)
                            · rcases key (c 28) with h28 | h28 | h28
                              · exact e67 (h24.trans h28.symm)
                              · exact e70 (h28.trans h31.symm)
                              · rcases key (c 8) with h8 | h8 | h8
                                · exact e10 (h3.trans h8.symm)
                                · rcases key (c 33) with h33 | h33 | h33
                                  · exact e68 (h24.trans h33.symm)
                                  · exact e29 (h8.trans h33.symm)
                                  · exact e5 (h1.trans h33.symm)
                                · exact e28 (h8.trans h28.symm)
                          · exact e17 (h5.trans h24.symm)
                          · rcases key (c 23) with h23 | h23 | h23
                            · rcases key (c 6) with h6 | h6 | h6
                              · exact e21 (h6.trans h23.symm)
                              · rcases key (c 29) with h29 | h29 | h29
                                · exact e32 (h9.trans h29.symm)
                                · exact e22 (h6.trans h29.symm)
                                · rcases key (c 35) with h35 | h35 | h35
                                  · rcases key (c 17) with h17 | h17 | h17
                                    · exact e53 (h17.trans h35.symm)
                                    · exact e51 (h17.trans h26.symm)
                                    · exact e52 (h17.trans h29.symm)
                                  · exact e23 (h6.trans h35.symm)
                                  · exact e73 (h34.trans h35.symm)
                              · rcases key (c 29) with h29 | h29 | h29
                                · exact e32 (h9.trans h29.symm)
                                · rcases key (c 18) with h18 | h18 | h18
                                  · rcases key (c 12) with h12 | h12 | h12
                                    · exact e39 (h12.trans h18.symm)
                                    · exact e40 (h12.trans h26.symm)
                                    · exact e20 (h6.trans h12.symm)
                                  · exact e56 (h18.trans h29.symm)
                                  · exact e54 (h18.trans h22.symm)
                                · exact e22 (h6.trans h29.symm)
                            · exact e66 (h23.trans h26.symm)
                            · exact e65 (h23.trans h24.symm)
                        · exact e71 (h31.trans h36.symm)
                    · exact e18 (h5.trans h34.symm)
                  · rcases key (c 5) with h5 | h5 | h5
                    · rcases key (c 36) with h36 | h36 | h36
                      · exact e19 (h5.trans h36.symm)
                      · exact e13 (h3.trans h36.symm)
                      · rcases key (c 31) with h31 | h31 | h31
                        · rcases key (c 24) with h24 | h24 | h24
                          · exact e17 (h5.trans h24.symm)
                          · rcases key (c 1) with h1 | h1 | h1
                            · exact e3 (h1.trans h5.symm)
                            · exact e4 (h1.trans h24.symm)
                            · rcases key (c 28) with h28 | h28 | h28
                              · exact e70 (h28.trans h31.symm)
                              · exact e67 (h24.trans h28.symm)
                              · rcases key (c 8) with h8 | h8 | h8
                                · rcases key (c 33) with h33 | h33 | h33
                                  · exact e29 (h8.trans h33.symm)
                                  · exact e68 (h24.trans h33.symm)
                                  · exact e5 (h1.trans h33.symm)
                                · exact e10 (h3.trans h8.symm)
                                · exact e28 (h8.trans h28.symm)
                          · rcases key (c 23) with h23 | h23 | h23
                            · rcases key (c 6) with h6 | h6 | h6
                              · exact e21 (h6.trans h23.symm)
                              · rcases key (c 29) with h29 | h29 | h29
                                · exact e32 (h9.trans h29.symm)
                                · exact e22 (h6.trans h29.symm)
                                · rcases key (c 35) with h35 | h35 | h35
                                  · rcases key (c 17) with h17 | h17 | h17
                                    · exact e53 (h17.trans h35.symm)
                                    · exact e51 (h17.trans h26.symm)
                                    · exact e52 (h17.trans h29.symm)
                                  · exact e23 (h6.trans h35.symm)
                                  · exact e73 (h34.trans h35.symm)
                              · rcases key (c 29) with h29 | h29 | h29
                                · exact e32 (h9.trans h29.symm)
                                · rcases key (c 18) with h18 | h18 | h18
                                  · rcases key (c 12) with h12 | h12 | h12
                                    · exact e39 (h12.trans h18.symm)
                                    · exact e40 (h12.trans h26.symm)
                                    · exact e20 (h6.trans h12.symm)
                                  · exact e56 (h18.trans h29.symm)
                                  · exact e54 (h18.trans h22.symm)
                                · exact e22 (h6.trans h29.symm)
                            · exact e66 (h23.trans h26.symm)
                            · exact e65 (h23.trans h24.symm)
                        · exact e11 (h3.trans h31.symm)
                        · exact e71 (h31.trans h36.symm)
                    · exact e9 (h3.trans h5.symm)
                    · exact e18 (h5.trans h34.symm)
                  · exact e12 (h3.trans h34.symm)
                · exact e31 (h9.trans h26.symm)
                · exact e30 (h9.trans h22.symm)
            · exact e45 (h14.trans h26.symm)
            · exact e46 (h14.trans h34.symm)
        · exact e14 (h4.trans h15.symm)
      · exact e69 (h25.trans h26.symm)

end PEqualNP.Outside.L_lib_27468_aux

theorem PEqualNP.Outside.L_lib_27468 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 25), (0, 32), (0, 37), (1, 5), (1, 24), (1, 33), (2, 4), (2, 26), (2, 35), (3, 5), (3, 8), (3, 31), (3, 34), (3, 36), (4, 15), (4, 22), (4, 34), (5, 24), (5, 34), (5, 36), (6, 12), (6, 23), (6, 29), (6, 35), (7, 11), (7, 25), (7, 30), (7, 38), (8, 28), (8, 33), (9, 22), (9, 26), (9, 29), (10, 27), (10, 30), (10, 37), (11, 13), (11, 15), (11, 27), (12, 18), (12, 26), (13, 16), (13, 20), (13, 38), (14, 22), (14, 26), (14, 34), (15, 19), (15, 32), (16, 32), (16, 37), (17, 26), (17, 29), (17, 35), (18, 22), (18, 25), (18, 29), (19, 27), (19, 30), (19, 38), (20, 27), (20, 37), (21, 25), (21, 30), (21, 37), (23, 24), (23, 26), (24, 28), (24, 33), (25, 26), (28, 31), (31, 36), (32, 38), (34, 35)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  obtain ⟨σ, hσ, hA, hB⟩ := PEqualNP.Outside.L_lib_27468_aux.sym (col 0) (col 32) (h (0, 32) (by simp))
  exact PEqualNP.Outside.L_lib_27468_aux.core (fun n => σ (col n)) (fun e he hq => h e he (hσ _ _ hq)) hA hB
