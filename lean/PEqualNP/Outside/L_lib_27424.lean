import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27424_aux
theorem f01 {x y z : Fin 3} (h1 : x ≠ y) (h2 : x ≠ z) (hy : y = 0) (hz : z = 1) : x = 2 := by
  subst hy hz; revert x; decide
theorem f02 {x y z : Fin 3} (h1 : x ≠ y) (h2 : x ≠ z) (hy : y = 0) (hz : z = 2) : x = 1 := by
  subst hy hz; revert x; decide
theorem f10 {x y z : Fin 3} (h1 : x ≠ y) (h2 : x ≠ z) (hy : y = 1) (hz : z = 0) : x = 2 := by
  subst hy hz; revert x; decide
theorem f12 {x y z : Fin 3} (h1 : x ≠ y) (h2 : x ≠ z) (hy : y = 1) (hz : z = 2) : x = 0 := by
  subst hy hz; revert x; decide
theorem f20 {x y z : Fin 3} (h1 : x ≠ y) (h2 : x ≠ z) (hy : y = 2) (hz : z = 0) : x = 1 := by
  subst hy hz; revert x; decide
theorem f21 {x y z : Fin 3} (h1 : x ≠ y) (h2 : x ≠ z) (hy : y = 2) (hz : z = 1) : x = 0 := by
  subst hy hz; revert x; decide
theorem t0 {x y : Fin 3} (h1 : x ≠ y) (hy : y = 0) : x = 1 ∨ x = 2 := by
  subst hy; revert x; decide
theorem t1 {x y : Fin 3} (h1 : x ≠ y) (hy : y = 1) : x = 0 ∨ x = 2 := by
  subst hy; revert x; decide
theorem t2 {x y : Fin 3} (h1 : x ≠ y) (hy : y = 2) : x = 0 ∨ x = 1 := by
  subst hy; revert x; decide
theorem g3 {x y z w : Fin 3} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (hy : y = 0) (hz : z = 1) (hw : w = 2) : False := by
  subst hy hz hw; revert x; decide

def sg (x y : Fin 3) (z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by
  unfold sg; decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by
  unfold sg; decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by
  unfold sg; decide

set_option maxHeartbeats 4000000 in
theorem core (col : ℕ → Fin 3) (hc : ∀ e ∈ [(0, 3), (0, 9), (0, 11), (0, 25), (1, 14), (1, 18), (1, 22), (1, 23), (2, 17), (2, 19), (2, 21), (2, 24), (3, 27), (3, 29), (4, 21), (4, 22), (4, 23), (4, 24), (5, 20), (5, 29), (5, 30), (6, 8), (6, 17), (6, 19), (6, 22), (6, 34), (7, 10), (7, 13), (7, 16), (7, 31), (8, 12), (8, 26), (8, 28), (8, 32), (9, 12), (9, 29), (10, 29), (10, 33), (11, 18), (11, 23), (11, 27), (12, 25), (12, 34), (13, 19), (13, 24), (13, 33), (14, 20), (14, 29), (15, 29), (15, 30), (15, 33), (16, 27), (16, 29), (17, 29), (18, 20), (18, 25), (19, 32), (20, 26), (20, 28), (21, 29), (22, 29), (23, 31), (24, 31), (25, 28), (27, 31), (28, 30), (29, 34), (30, 32), (32, 33)], col e.1 ≠ col e.2)
    (h1 : col 1 = 0) (h14 : col 14 = 1) : False := by
  have e0 : col 0 ≠ col 3 := hc (0, 3) (by simp)
  have e1 : col 0 ≠ col 9 := hc (0, 9) (by simp)
  have e2 : col 0 ≠ col 11 := hc (0, 11) (by simp)
  have e3 : col 0 ≠ col 25 := hc (0, 25) (by simp)
  have e4 : col 1 ≠ col 14 := hc (1, 14) (by simp)
  have e5 : col 1 ≠ col 18 := hc (1, 18) (by simp)
  have e6 : col 1 ≠ col 22 := hc (1, 22) (by simp)
  have e7 : col 1 ≠ col 23 := hc (1, 23) (by simp)
  have e8 : col 2 ≠ col 17 := hc (2, 17) (by simp)
  have e9 : col 2 ≠ col 19 := hc (2, 19) (by simp)
  have e10 : col 2 ≠ col 21 := hc (2, 21) (by simp)
  have e11 : col 2 ≠ col 24 := hc (2, 24) (by simp)
  have e12 : col 3 ≠ col 27 := hc (3, 27) (by simp)
  have e13 : col 3 ≠ col 29 := hc (3, 29) (by simp)
  have e14 : col 4 ≠ col 21 := hc (4, 21) (by simp)
  have e15 : col 4 ≠ col 22 := hc (4, 22) (by simp)
  have e16 : col 4 ≠ col 23 := hc (4, 23) (by simp)
  have e17 : col 4 ≠ col 24 := hc (4, 24) (by simp)
  have e18 : col 5 ≠ col 20 := hc (5, 20) (by simp)
  have e19 : col 5 ≠ col 29 := hc (5, 29) (by simp)
  have e20 : col 5 ≠ col 30 := hc (5, 30) (by simp)
  have e21 : col 6 ≠ col 8 := hc (6, 8) (by simp)
  have e22 : col 6 ≠ col 17 := hc (6, 17) (by simp)
  have e23 : col 6 ≠ col 19 := hc (6, 19) (by simp)
  have e24 : col 6 ≠ col 22 := hc (6, 22) (by simp)
  have e25 : col 6 ≠ col 34 := hc (6, 34) (by simp)
  have e26 : col 7 ≠ col 10 := hc (7, 10) (by simp)
  have e27 : col 7 ≠ col 13 := hc (7, 13) (by simp)
  have e28 : col 7 ≠ col 16 := hc (7, 16) (by simp)
  have e29 : col 7 ≠ col 31 := hc (7, 31) (by simp)
  have e30 : col 8 ≠ col 12 := hc (8, 12) (by simp)
  have e31 : col 8 ≠ col 26 := hc (8, 26) (by simp)
  have e32 : col 8 ≠ col 28 := hc (8, 28) (by simp)
  have e33 : col 8 ≠ col 32 := hc (8, 32) (by simp)
  have e34 : col 9 ≠ col 12 := hc (9, 12) (by simp)
  have e35 : col 9 ≠ col 29 := hc (9, 29) (by simp)
  have e36 : col 10 ≠ col 29 := hc (10, 29) (by simp)
  have e37 : col 10 ≠ col 33 := hc (10, 33) (by simp)
  have e38 : col 11 ≠ col 18 := hc (11, 18) (by simp)
  have e39 : col 11 ≠ col 23 := hc (11, 23) (by simp)
  have e40 : col 11 ≠ col 27 := hc (11, 27) (by simp)
  have e41 : col 12 ≠ col 25 := hc (12, 25) (by simp)
  have e42 : col 12 ≠ col 34 := hc (12, 34) (by simp)
  have e43 : col 13 ≠ col 19 := hc (13, 19) (by simp)
  have e44 : col 13 ≠ col 24 := hc (13, 24) (by simp)
  have e45 : col 13 ≠ col 33 := hc (13, 33) (by simp)
  have e46 : col 14 ≠ col 20 := hc (14, 20) (by simp)
  have e47 : col 14 ≠ col 29 := hc (14, 29) (by simp)
  have e48 : col 15 ≠ col 29 := hc (15, 29) (by simp)
  have e49 : col 15 ≠ col 30 := hc (15, 30) (by simp)
  have e50 : col 15 ≠ col 33 := hc (15, 33) (by simp)
  have e51 : col 16 ≠ col 27 := hc (16, 27) (by simp)
  have e52 : col 16 ≠ col 29 := hc (16, 29) (by simp)
  have e53 : col 17 ≠ col 29 := hc (17, 29) (by simp)
  have e54 : col 18 ≠ col 20 := hc (18, 20) (by simp)
  have e55 : col 18 ≠ col 25 := hc (18, 25) (by simp)
  have e56 : col 19 ≠ col 32 := hc (19, 32) (by simp)
  have e57 : col 20 ≠ col 26 := hc (20, 26) (by simp)
  have e58 : col 20 ≠ col 28 := hc (20, 28) (by simp)
  have e59 : col 21 ≠ col 29 := hc (21, 29) (by simp)
  have e60 : col 22 ≠ col 29 := hc (22, 29) (by simp)
  have e61 : col 23 ≠ col 31 := hc (23, 31) (by simp)
  have e62 : col 24 ≠ col 31 := hc (24, 31) (by simp)
  have e63 : col 25 ≠ col 28 := hc (25, 28) (by simp)
  have e64 : col 27 ≠ col 31 := hc (27, 31) (by simp)
  have e65 : col 28 ≠ col 30 := hc (28, 30) (by simp)
  have e66 : col 29 ≠ col 34 := hc (29, 34) (by simp)
  have e67 : col 30 ≠ col 32 := hc (30, 32) (by simp)
  have e68 : col 32 ≠ col 33 := hc (32, 33) (by simp)
  rcases t0 e7.symm h1 with h23 | h23
  · rcases t0 e6.symm h1 with h22 | h22
    · rcases t1 e39 h23 with h11 | h11
      · rcases t1 e47.symm h14 with h29 | h29
        · rcases t1 e24 h22 with h6 | h6
          · rcases t0 e21.symm h6 with h8 | h8
            · rcases t1 e46.symm h14 with h20 | h20
              · have h28 := f01 e58.symm e32.symm h20 h8
                have h26 := f01 e57.symm e31.symm h20 h8
                rcases t0 e2 h11 with h0 | h0
                · have h25 := f12 e3.symm e63 h0 h28
                  have h12 := f01 e41 e30.symm h25 h8
                  exact g3 e35 e1.symm e34 h29 h0 h12
                · have h3 := f02 e13 e0.symm h29 h0
                  have h27 := f01 e40.symm e12.symm h11 h3
                  have h31 := f12 e61.symm e64.symm h23 h27
                  have h9 := f02 e35 e1.symm h29 h0
                  have h16 := f02 e52 e51 h29 h27
                  have h7 := f01 e29 e28 h31 h16
                  have h10 := f02 e36 e26.symm h29 h7
                  rcases t2 e27.symm h7 with h13 | h13
                  · have h33 := f01 e45.symm e37.symm h13 h10
                    have h32 := f12 e33.symm e68 h8 h33
                    have h30 := f02 e67 e65.symm h32 h28
                    exact g3 e48 e49 e50 h29 h30 h33
                  · have h19 := f01 e23.symm e43.symm h6 h13
                    have h24 := f01 e62 e44.symm h31 h13
                    have h32 := f12 e33.symm e56.symm h8 h19
                    have h30 := f02 e67 e65.symm h32 h28
                    have h4 := f12 e15 e17 h22 h24
                    have h15 := f01 e48 e49 h29 h30
                    exact g3 e68.symm e37.symm e50.symm h32 h10 h15
              · have h28 := f12 e32.symm e58.symm h8 h20
                have h5 := f02 e19 e18 h29 h20
                have h30 := f01 e65.symm e20.symm h28 h5
                have h32 := f12 e33.symm e67.symm h8 h30
                have h15 := f02 e48 e49 h29 h30
                have h33 := f01 e68.symm e50.symm h32 h15
                have h10 := f02 e36 e37 h29 h33
                have h18 := f02 e5.symm e54 h1 h20
                have h25 := f01 e63 e55.symm h28 h18
                have h0 := f02 e2 e3 h11 h25
                have h12 := f12 e30.symm e41 h8 h25
                have h3 := f01 e13 e0.symm h29 h0
                have h27 := f02 e40.symm e12.symm h11 h3
                have h16 := f01 e52 e51 h29 h27
                have h7 := f12 e26 e28 h10 h16
                have h13 := f02 e27.symm e45 h7 h33
                have h19 := f01 e23.symm e43.symm h6 h13
                have h31 := f01 e29.symm e61.symm h7 h23
                have h24 := f12 e44.symm e62 h13 h31
                have h2 := f02 e11 e9 h24 h19
                have h4 := f01 e17 e15 h24 h22
                exact g3 e59 e10.symm e14.symm h29 h2 h4
            · rcases t1 e46.symm h14 with h20 | h20
              · have h28 := f02 e58.symm e32.symm h20 h8
                have h26 := f02 e57.symm e31.symm h20 h8
                rcases t0 e2 h11 with h0 | h0
                · have h3 := f01 e13 e0.symm h29 h0
                  have h27 := f02 e40.symm e12.symm h11 h3
                  have h9 := f01 e35 e1.symm h29 h0
                  have h16 := f01 e52 e51 h29 h27
                  rcases t2 e28 h16 with h7 | h7
                  · have h31 := f01 e29.symm e61.symm h7 h23
                    rcases t0 e27.symm h7 with h13 | h13
                    · have h19 := f01 e23.symm e43.symm h6 h13
                      have h24 := f12 e44.symm e62 h13 h31
                      have h2 := f02 e11 e9 h24 h19
                      have h4 := f01 e17 e15 h24 h22
                      exact g3 e59 e10.symm e14.symm h29 h2 h4
                    · have h19 := f02 e23.symm e43.symm h6 h13
                      have h32 := f12 e56.symm e33.symm h19 h8
                      have h30 := f01 e67 e65.symm h32 h28
                      have h33 := f02 e68.symm e45.symm h32 h13
                      exact g3 e48 e50 e49 h29 h33 h30
                  · have h10 := f01 e36 e26.symm h29 h7
                    rcases t1 e27.symm h7 with h13 | h13
                    · have h33 := f02 e45.symm e37.symm h13 h10
                      have h32 := f12 e68 e33.symm h33 h8
                      have h30 := f01 e67 e65.symm h32 h28
                      exact g3 e48 e50 e49 h29 h33 h30
                    · have h19 := f02 e23.symm e43.symm h6 h13
                      have h32 := f12 e56.symm e33.symm h19 h8
                      have h30 := f01 e67 e65.symm h32 h28
                      have h15 := f02 e48 e49 h29 h30
                      exact g3 e68.symm e50.symm e37.symm h32 h15 h10
                · have h25 := f12 e63 e3.symm h28 h0
                  have h12 := f02 e41 e30.symm h25 h8
                  exact g3 e35 e34 e1.symm h29 h12 h0
              · have h5 := f02 e19 e18 h29 h20
                have h18 := f02 e5.symm e54 h1 h20
                rcases t0 e2 h11 with h0 | h0
                · have h3 := f01 e13 e0.symm h29 h0
                  have h27 := f02 e40.symm e12.symm h11 h3
                  have h9 := f01 e35 e1.symm h29 h0
                  have h16 := f01 e52 e51 h29 h27
                  rcases t2 e28 h16 with h7 | h7
                  · have h31 := f01 e29.symm e61.symm h7 h23
                    rcases t0 e27.symm h7 with h13 | h13
                    · have h19 := f01 e23.symm e43.symm h6 h13
                      have h24 := f12 e44.symm e62 h13 h31
                      have h2 := f02 e11 e9 h24 h19
                      have h4 := f01 e17 e15 h24 h22
                      exact g3 e59 e10.symm e14.symm h29 h2 h4
                    · have h19 := f02 e23.symm e43.symm h6 h13
                      have h32 := f12 e56.symm e33.symm h19 h8
                      have h30 := f01 e67 e20.symm h32 h5
                      have h33 := f02 e68.symm e45.symm h32 h13
                      exact g3 e48 e50 e49 h29 h33 h30
                  · have h10 := f01 e36 e26.symm h29 h7
                    rcases t1 e27.symm h7 with h13 | h13
                    · have h33 := f02 e45.symm e37.symm h13 h10
                      have h32 := f12 e68 e33.symm h33 h8
                      have h30 := f01 e67 e20.symm h32 h5
                      exact g3 e48 e50 e49 h29 h33 h30
                    · have h19 := f02 e23.symm e43.symm h6 h13
                      have h32 := f12 e56.symm e33.symm h19 h8
                      have h30 := f01 e67 e20.symm h32 h5
                      have h15 := f02 e48 e49 h29 h30
                      exact g3 e68.symm e50.symm e37.symm h32 h15 h10
                · have h25 := f12 e55.symm e3.symm h18 h0
                  have h12 := f02 e41 e30.symm h25 h8
                  exact g3 e35 e34 e1.symm h29 h12 h0
          · have h17 := f02 e53 e22.symm h29 h6
            have h34 := f02 e66.symm e25.symm h29 h6
            rcases t2 e21.symm h6 with h8 | h8
            · have h12 := f01 e30.symm e42 h8 h34
              have h9 := f02 e35 e34 h29 h12
              have h0 := f01 e2 e1 h11 h9
              have h3 := f02 e13 e0.symm h29 h0
              have h27 := f01 e40.symm e12.symm h11 h3
              have h31 := f12 e61.symm e64.symm h23 h27
              have h16 := f02 e52 e51 h29 h27
              have h7 := f01 e29 e28 h31 h16
              have h10 := f02 e36 e26.symm h29 h7
              rcases t1 e46.symm h14 with h20 | h20
              · rcases t1 e8 h17 with h2 | h2
                · have h19 := f02 e9.symm e23.symm h2 h6
                  have h13 := f12 e43 e27.symm h19 h7
                  have h32 := f01 e33.symm e56.symm h8 h19
                  exact g3 e45.symm e37.symm e68.symm h13 h10 h32
                · have h24 := f02 e62 e11.symm h31 h2
                  have h13 := f12 e44 e27.symm h24 h7
                  have h33 := f01 e45.symm e37.symm h13 h10
                  have h32 := f02 e33.symm e68 h8 h33
                  exact g3 e43.symm e56 e9.symm h13 h32 h2
              · have h28 := f02 e32.symm e58.symm h8 h20
                have h5 := f02 e19 e18 h29 h20
                have h18 := f02 e5.symm e54 h1 h20
                have h25 := f12 e55.symm e3.symm h18 h0
                have h26 := f02 e31.symm e57.symm h8 h20
                rcases t1 e8 h17 with h2 | h2
                · have h19 := f02 e9.symm e23.symm h2 h6
                  have h13 := f12 e43 e27.symm h19 h7
                  have h32 := f01 e33.symm e56.symm h8 h19
                  exact g3 e45.symm e37.symm e68.symm h13 h10 h32
                · have h24 := f02 e62 e11.symm h31 h2
                  have h13 := f12 e44 e27.symm h24 h7
                  have h33 := f01 e45.symm e37.symm h13 h10
                  have h32 := f02 e33.symm e68 h8 h33
                  exact g3 e43.symm e56 e9.symm h13 h32 h2
            · rcases t1 e46.symm h14 with h20 | h20
              · have h28 := f01 e58.symm e32.symm h20 h8
                have h26 := f01 e57.symm e31.symm h20 h8
                rcases t0 e2 h11 with h0 | h0
                · have h25 := f12 e3.symm e63 h0 h28
                  have h3 := f01 e13 e0.symm h29 h0
                  have h27 := f02 e40.symm e12.symm h11 h3
                  have h9 := f01 e35 e1.symm h29 h0
                  exact g3 e41 e30.symm e34.symm h25 h8 h9
                · have h3 := f02 e13 e0.symm h29 h0
                  have h27 := f01 e40.symm e12.symm h11 h3
                  have h31 := f12 e61.symm e64.symm h23 h27
                  have h9 := f02 e35 e1.symm h29 h0
                  have h16 := f02 e52 e51 h29 h27
                  have h7 := f01 e29 e28 h31 h16
                  have h10 := f02 e36 e26.symm h29 h7
                  rcases t1 e8 h17 with h2 | h2
                  · have h19 := f02 e9.symm e23.symm h2 h6
                    have h13 := f12 e43 e27.symm h19 h7
                    have h33 := f01 e45.symm e37.symm h13 h10
                    have h15 := f02 e48 e50 h29 h33
                    have h30 := f12 e49.symm e65.symm h15 h28
                    exact g3 e67.symm e33.symm e68 h30 h8 h33
                  · have h24 := f02 e62 e11.symm h31 h2
                    have h13 := f12 e44 e27.symm h24 h7
                    have h33 := f01 e45.symm e37.symm h13 h10
                    have h32 := f12 e33.symm e68 h8 h33
                    have h30 := f02 e67 e65.symm h32 h28
                    exact g3 e48 e49 e50 h29 h30 h33
              · have h28 := f12 e32.symm e58.symm h8 h20
                have h5 := f02 e19 e18 h29 h20
                have h30 := f01 e65.symm e20.symm h28 h5
                have h32 := f12 e33.symm e67.symm h8 h30
                have h19 := f02 e56 e23.symm h32 h6
                have h15 := f02 e48 e49 h29 h30
                have h33 := f01 e68.symm e50.symm h32 h15
                have h13 := f12 e43 e45 h19 h33
                have h10 := f02 e36 e37 h29 h33
                have h7 := f01 e27 e26 h13 h10
                have h31 := f12 e61.symm e29.symm h23 h7
                have h16 := f02 e52 e28.symm h29 h7
                have h18 := f02 e5.symm e54 h1 h20
                have h25 := f01 e63 e55.symm h28 h18
                have h0 := f02 e2 e3 h11 h25
                have h3 := f01 e13 e0.symm h29 h0
                exact g3 e40.symm e51.symm e12.symm h11 h16 h3
        · rcases t1 e24 h22 with h6 | h6
          · have h17 := f02 e22.symm e53 h6 h29
            have h34 := f02 e25.symm e66.symm h6 h29
            rcases t0 e21.symm h6 with h8 | h8
            · rcases t1 e46.symm h14 with h20 | h20
              · have h28 := f01 e58.symm e32.symm h20 h8
                have h5 := f02 e18 e19 h20 h29
                have h30 := f12 e20.symm e65.symm h5 h28
                have h32 := f01 e67.symm e33.symm h30 h8
                have h19 := f02 e23.symm e56 h6 h32
                have h15 := f02 e49 e48 h30 h29
                have h33 := f12 e50.symm e68.symm h15 h32
                have h13 := f01 e45 e43 h33 h19
                have h10 := f02 e37 e36 h33 h29
                have h7 := f12 e26 e27 h10 h13
                have h31 := f01 e29.symm e61.symm h7 h23
                have h27 := f02 e40.symm e64 h11 h31
                exact g3 e28.symm e51 e52 h7 h27 h29
              · have h28 := f12 e32.symm e58.symm h8 h20
                have h18 := f02 e5.symm e54 h1 h20
                have h25 := f01 e63 e55.symm h28 h18
                have h0 := f02 e2 e3 h11 h25
                have h3 := f12 e0.symm e13 h0 h29
                have h9 := f12 e1.symm e35 h0 h29
                exact g3 e34.symm e30.symm e41 h9 h8 h25
            · have h12 := f12 e42 e30.symm h34 h8
              have h9 := f02 e34 e35 h12 h29
              have h0 := f01 e2 e1 h11 h9
              have h25 := f02 e41.symm e3.symm h12 h0
              have h28 := f12 e63.symm e32.symm h25 h8
              have h20 := f01 e58 e46.symm h28 h14
              exact g3 e5.symm e55 e54 h1 h25 h20
          · rcases t2 e21.symm h6 with h8 | h8
            · rcases t1 e46.symm h14 with h20 | h20
              · have h5 := f02 e18 e19 h20 h29
                rcases t0 e2 h11 with h0 | h0
                · have h3 := f12 e0.symm e13 h0 h29
                  have h9 := f12 e1.symm e35 h0 h29
                  rcases t2 e23.symm h6 with h19 | h19
                  · rcases t0 e9 h19 with h2 | h2
                    · have h21 := f12 e10.symm e59 h2 h29
                      have h4 := f01 e14 e15 h21 h22
                      have h24 := f12 e11.symm e17.symm h2 h4
                      have h31 := f01 e62.symm e61.symm h24 h23
                      have h27 := f02 e12.symm e64 h3 h31
                      have h16 := f12 e51 e52 h27 h29
                      have h7 := f02 e28 e29 h16 h31
                      have h10 := f12 e26.symm e36 h7 h29
                      have h13 := f01 e43 e27.symm h19 h7
                      have h33 := f02 e37.symm e45.symm h10 h13
                      have h15 := f12 e50 e48 h33 h29
                      have h30 := f01 e49.symm e20.symm h15 h5
                      exact g3 e33.symm e68 e67.symm h8 h33 h30
                    · rcases t0 e43 h19 with h13 | h13
                      · have h24 := f12 e44.symm e11.symm h13 h2
                        have h31 := f01 e62.symm e61.symm h24 h23
                        have h7 := f12 e27 e29 h13 h31
                        have h4 := f01 e17 e15 h24 h22
                        have h10 := f02 e26.symm e36 h7 h29
                        have h16 := f02 e28.symm e52 h7 h29
                        exact g3 e12.symm e51.symm e64 h3 h16 h31
                      · rcases t2 e27 h13 with h7 | h7
                        · have h31 := f01 e29.symm e61.symm h7 h23
                          have h10 := f02 e26.symm e36 h7 h29
                          have h33 := f12 e37.symm e45.symm h10 h13
                          have h15 := f02 e50 e48 h33 h29
                          have h16 := f02 e28.symm e52 h7 h29
                          exact g3 e12.symm e51.symm e64 h3 h16 h31
                        · have h10 := f12 e26.symm e36 h7 h29
                          have h33 := f02 e37.symm e45.symm h10 h13
                          have h15 := f12 e50 e48 h33 h29
                          have h30 := f01 e49.symm e20.symm h15 h5
                          exact g3 e33.symm e68 e67.symm h8 h33 h30
                  · have h32 := f01 e33.symm e56.symm h8 h19
                    have h30 := f12 e20.symm e67 h5 h32
                    have h15 := f02 e49 e48 h30 h29
                    have h33 := f12 e50.symm e68.symm h15 h32
                    have h13 := f01 e45 e43 h33 h19
                    have h10 := f02 e37 e36 h33 h29
                    have h7 := f12 e26 e27 h10 h13
                    have h31 := f01 e29.symm e61.symm h7 h23
                    have h16 := f02 e28.symm e52 h7 h29
                    exact g3 e12.symm e51.symm e64 h3 h16 h31
                · rcases t0 e30.symm h8 with h12 | h12
                  · have h25 := f12 e41.symm e3.symm h12 h0
                    have h9 := f12 e34 e1.symm h12 h0
                    have h34 := f12 e42.symm e25.symm h12 h6
                    rcases t2 e23.symm h6 with h19 | h19
                    · rcases t0 e9 h19 with h2 | h2
                      · have h21 := f12 e10.symm e59 h2 h29
                        have h4 := f01 e14 e15 h21 h22
                        have h24 := f12 e11.symm e17.symm h2 h4
                        have h31 := f01 e62.symm e61.symm h24 h23
                        have h27 := f02 e40.symm e64 h11 h31
                        have h16 := f12 e51 e52 h27 h29
                        have h7 := f02 e28 e29 h16 h31
                        have h10 := f12 e26.symm e36 h7 h29
                        have h13 := f01 e43 e27.symm h19 h7
                        have h33 := f02 e37.symm e45.symm h10 h13
                        have h15 := f12 e50 e48 h33 h29
                        have h30 := f01 e49.symm e20.symm h15 h5
                        exact g3 e33.symm e68 e67.symm h8 h33 h30
                      · rcases t0 e43 h19 with h13 | h13
                        · have h24 := f12 e44.symm e11.symm h13 h2
                          have h31 := f01 e62.symm e61.symm h24 h23
                          have h7 := f12 e27 e29 h13 h31
                          have h27 := f02 e40.symm e64 h11 h31
                          exact g3 e28.symm e51 e52 h7 h27 h29
                        · rcases t2 e27 h13 with h7 | h7
                          · have h31 := f01 e29.symm e61.symm h7 h23
                            have h27 := f02 e40.symm e64 h11 h31
                            exact g3 e28.symm e51 e52 h7 h27 h29
                          · have h10 := f12 e26.symm e36 h7 h29
                            have h33 := f02 e37.symm e45.symm h10 h13
                            have h15 := f12 e50 e48 h33 h29
                            have h30 := f01 e49.symm e20.symm h15 h5
                            exact g3 e33.symm e68 e67.symm h8 h33 h30
                    · have h32 := f01 e33.symm e56.symm h8 h19
                      have h30 := f12 e20.symm e67 h5 h32
                      have h15 := f02 e49 e48 h30 h29
                      have h33 := f12 e50.symm e68.symm h15 h32
                      have h13 := f01 e45 e43 h33 h19
                      have h10 := f02 e37 e36 h33 h29
                      have h7 := f12 e26 e27 h10 h13
                      have h31 := f01 e29.symm e61.symm h7 h23
                      have h27 := f02 e40.symm e64 h11 h31
                      exact g3 e28.symm e51 e52 h7 h27 h29
                  · rcases t2 e23.symm h6 with h19 | h19
                    · rcases t0 e9 h19 with h2 | h2
                      · have h21 := f12 e10.symm e59 h2 h29
                        have h4 := f01 e14 e15 h21 h22
                        have h24 := f12 e11.symm e17.symm h2 h4
                        have h31 := f01 e62.symm e61.symm h24 h23
                        have h27 := f02 e40.symm e64 h11 h31
                        have h16 := f12 e51 e52 h27 h29
                        have h7 := f02 e28 e29 h16 h31
                        have h10 := f12 e26.symm e36 h7 h29
                        have h13 := f01 e43 e27.symm h19 h7
                        have h33 := f02 e37.symm e45.symm h10 h13
                        have h15 := f12 e50 e48 h33 h29
                        have h30 := f01 e49.symm e20.symm h15 h5
                        exact g3 e33.symm e68 e67.symm h8 h33 h30
                      · rcases t0 e43 h19 with h13 | h13
                        · have h24 := f12 e44.symm e11.symm h13 h2
                          have h31 := f01 e62.symm e61.symm h24 h23
                          have h7 := f12 e27 e29 h13 h31
                          have h27 := f02 e40.symm e64 h11 h31
                          exact g3 e28.symm e51 e52 h7 h27 h29
                        · rcases t2 e27 h13 with h7 | h7
                          · have h31 := f01 e29.symm e61.symm h7 h23
                            have h27 := f02 e40.symm e64 h11 h31
                            exact g3 e28.symm e51 e52 h7 h27 h29
                          · have h10 := f12 e26.symm e36 h7 h29
                            have h33 := f02 e37.symm e45.symm h10 h13
                            have h15 := f12 e50 e48 h33 h29
                            have h30 := f01 e49.symm e20.symm h15 h5
                            exact g3 e33.symm e68 e67.symm h8 h33 h30
                    · have h32 := f01 e33.symm e56.symm h8 h19
                      have h30 := f12 e20.symm e67 h5 h32
                      have h15 := f02 e49 e48 h30 h29
                      have h33 := f12 e50.symm e68.symm h15 h32
                      have h13 := f01 e45 e43 h33 h19
                      have h10 := f02 e37 e36 h33 h29
                      have h7 := f12 e26 e27 h10 h13
                      have h31 := f01 e29.symm e61.symm h7 h23
                      have h27 := f02 e40.symm e64 h11 h31
                      exact g3 e28.symm e51 e52 h7 h27 h29
              · have h28 := f02 e32.symm e58.symm h8 h20
                have h18 := f02 e5.symm e54 h1 h20
                have h26 := f02 e31.symm e57.symm h8 h20
                rcases t0 e2 h11 with h0 | h0
                · have h3 := f12 e0.symm e13 h0 h29
                  have h9 := f12 e1.symm e35 h0 h29
                  rcases t2 e23.symm h6 with h19 | h19
                  · rcases t0 e9 h19 with h2 | h2
                    · have h21 := f12 e10.symm e59 h2 h29
                      have h4 := f01 e14 e15 h21 h22
                      have h24 := f12 e11.symm e17.symm h2 h4
                      have h31 := f01 e62.symm e61.symm h24 h23
                      have h27 := f02 e12.symm e64 h3 h31
                      have h16 := f12 e51 e52 h27 h29
                      have h7 := f02 e28 e29 h16 h31
                      have h10 := f12 e26.symm e36 h7 h29
                      have h13 := f01 e43 e27.symm h19 h7
                      have h33 := f02 e37.symm e45.symm h10 h13
                      have h15 := f12 e50 e48 h33 h29
                      have h30 := f01 e49.symm e65.symm h15 h28
                      exact g3 e33.symm e68 e67.symm h8 h33 h30
                    · rcases t0 e43 h19 with h13 | h13
                      · have h24 := f12 e44.symm e11.symm h13 h2
                        have h31 := f01 e62.symm e61.symm h24 h23
                        have h7 := f12 e27 e29 h13 h31
                        have h4 := f01 e17 e15 h24 h22
                        have h10 := f02 e26.symm e36 h7 h29
                        have h16 := f02 e28.symm e52 h7 h29
                        exact g3 e12.symm e51.symm e64 h3 h16 h31
                      · rcases t2 e27 h13 with h7 | h7
                        · have h31 := f01 e29.symm e61.symm h7 h23
                          have h10 := f02 e26.symm e36 h7 h29
                          have h33 := f12 e37.symm e45.symm h10 h13
                          have h15 := f02 e50 e48 h33 h29
                          have h16 := f02 e28.symm e52 h7 h29
                          exact g3 e12.symm e51.symm e64 h3 h16 h31
                        · have h10 := f12 e26.symm e36 h7 h29
                          have h33 := f02 e37.symm e45.symm h10 h13
                          have h15 := f12 e50 e48 h33 h29
                          have h30 := f01 e49.symm e65.symm h15 h28
                          exact g3 e33.symm e68 e67.symm h8 h33 h30
                  · have h32 := f01 e33.symm e56.symm h8 h19
                    have h30 := f12 e65.symm e67 h28 h32
                    have h15 := f02 e49 e48 h30 h29
                    have h33 := f12 e50.symm e68.symm h15 h32
                    have h13 := f01 e45 e43 h33 h19
                    have h10 := f02 e37 e36 h33 h29
                    have h7 := f12 e26 e27 h10 h13
                    have h31 := f01 e29.symm e61.symm h7 h23
                    have h16 := f02 e28.symm e52 h7 h29
                    exact g3 e12.symm e51.symm e64 h3 h16 h31
                · have h25 := f12 e55.symm e3.symm h18 h0
                  rcases t2 e23.symm h6 with h19 | h19
                  · rcases t0 e9 h19 with h2 | h2
                    · have h21 := f12 e10.symm e59 h2 h29
                      have h4 := f01 e14 e15 h21 h22
                      have h24 := f12 e11.symm e17.symm h2 h4
                      have h31 := f01 e62.symm e61.symm h24 h23
                      have h27 := f02 e40.symm e64 h11 h31
                      have h16 := f12 e51 e52 h27 h29
                      have h7 := f02 e28 e29 h16 h31
                      have h10 := f12 e26.symm e36 h7 h29
                      have h13 := f01 e43 e27.symm h19 h7
                      have h33 := f02 e37.symm e45.symm h10 h13
                      have h15 := f12 e50 e48 h33 h29
                      have h30 := f01 e49.symm e65.symm h15 h28
                      exact g3 e33.symm e68 e67.symm h8 h33 h30
                    · rcases t0 e43 h19 with h13 | h13
                      · have h24 := f12 e44.symm e11.symm h13 h2
                        have h31 := f01 e62.symm e61.symm h24 h23
                        have h7 := f12 e27 e29 h13 h31
                        have h27 := f02 e40.symm e64 h11 h31
                        exact g3 e28.symm e51 e52 h7 h27 h29
                      · rcases t2 e27 h13 with h7 | h7
                        · have h31 := f01 e29.symm e61.symm h7 h23
                          have h27 := f02 e40.symm e64 h11 h31
                          exact g3 e28.symm e51 e52 h7 h27 h29
                        · have h10 := f12 e26.symm e36 h7 h29
                          have h33 := f02 e37.symm e45.symm h10 h13
                          have h15 := f12 e50 e48 h33 h29
                          have h30 := f01 e49.symm e65.symm h15 h28
                          exact g3 e33.symm e68 e67.symm h8 h33 h30
                  · have h32 := f01 e33.symm e56.symm h8 h19
                    have h30 := f12 e65.symm e67 h28 h32
                    have h15 := f02 e49 e48 h30 h29
                    have h33 := f12 e50.symm e68.symm h15 h32
                    have h13 := f01 e45 e43 h33 h19
                    have h10 := f02 e37 e36 h33 h29
                    have h7 := f12 e26 e27 h10 h13
                    have h31 := f01 e29.symm e61.symm h7 h23
                    have h27 := f02 e40.symm e64 h11 h31
                    exact g3 e28.symm e51 e52 h7 h27 h29
            · rcases t1 e46.symm h14 with h20 | h20
              · have h28 := f01 e58.symm e32.symm h20 h8
                have h5 := f02 e18 e19 h20 h29
                have h30 := f12 e20.symm e65.symm h5 h28
                have h32 := f01 e67.symm e33.symm h30 h8
                have h15 := f02 e49 e48 h30 h29
                have h33 := f12 e50.symm e68.symm h15 h32
                have h10 := f02 e37 e36 h33 h29
                have h26 := f01 e57.symm e31.symm h20 h8
                rcases t0 e2 h11 with h0 | h0
                · have h25 := f12 e3.symm e63 h0 h28
                  have h12 := f01 e41 e30.symm h25 h8
                  have h3 := f12 e0.symm e13 h0 h29
                  have h9 := f12 e1.symm e34 h0 h12
                  rcases t1 e26 h10 with h7 | h7
                  · have h31 := f01 e29.symm e61.symm h7 h23
                    have h16 := f02 e28.symm e52 h7 h29
                    exact g3 e12.symm e51.symm e64 h3 h16 h31
                  · have h13 := f02 e45 e27.symm h33 h7
                    have h31 := f12 e61.symm e29.symm h23 h7
                    have h24 := f01 e62 e44.symm h31 h13
                    have h4 := f12 e15 e17 h22 h24
                    have h19 := f12 e43.symm e23.symm h13 h6
                    have h2 := f02 e9 e11 h19 h24
                    exact g3 e14.symm e10.symm e59 h4 h2 h29
                · rcases t1 e26 h10 with h7 | h7
                  · have h31 := f01 e29.symm e61.symm h7 h23
                    have h27 := f02 e40.symm e64 h11 h31
                    exact g3 e28.symm e51 e52 h7 h27 h29
                  · have h13 := f02 e45 e27.symm h33 h7
                    have h31 := f12 e61.symm e29.symm h23 h7
                    have h24 := f01 e62 e44.symm h31 h13
                    have h4 := f12 e15 e17 h22 h24
                    have h19 := f12 e43.symm e23.symm h13 h6
                    have h2 := f02 e9 e11 h19 h24
                    exact g3 e14.symm e10.symm e59 h4 h2 h29
              · have h28 := f12 e32.symm e58.symm h8 h20
                have h18 := f02 e5.symm e54 h1 h20
                have h25 := f01 e63 e55.symm h28 h18
                have h0 := f02 e2 e3 h11 h25
                have h12 := f12 e30.symm e41 h8 h25
                exact g3 e34 e1.symm e35 h12 h0 h29
      · have h18 := f02 e5.symm e38.symm h1 h11
        rcases t1 e47.symm h14 with h29 | h29
        · rcases t1 e24 h22 with h6 | h6
          · rcases t0 e21.symm h6 with h8 | h8
            · rcases t2 e2 h11 with h0 | h0
              · have h25 := f01 e3.symm e55.symm h0 h18
                have h12 := f12 e30.symm e41 h8 h25
                have h28 := f12 e32.symm e63.symm h8 h25
                have h20 := f01 e58 e46.symm h28 h14
                have h5 := f02 e19 e18 h29 h20
                have h30 := f01 e65.symm e20.symm h28 h5
                have h32 := f12 e33.symm e67.symm h8 h30
                have h15 := f02 e48 e49 h29 h30
                have h33 := f01 e68.symm e50.symm h32 h15
                have h10 := f02 e36 e37 h29 h33
                have h26 := f12 e31.symm e57.symm h8 h20
                rcases t1 e26 h10 with h7 | h7
                · have h13 := f02 e27.symm e45 h7 h33
                  have h31 := f01 e29.symm e61.symm h7 h23
                  have h24 := f12 e44.symm e62 h13 h31
                  have h4 := f01 e17 e15 h24 h22
                  have h19 := f01 e23.symm e43.symm h6 h13
                  have h2 := f02 e11 e9 h24 h19
                  exact g3 e59 e10.symm e14.symm h29 h2 h4
                · have h31 := f12 e61.symm e29.symm h23 h7
                  have h27 := f02 e64 e40.symm h31 h11
                  exact g3 e52 e51 e28.symm h29 h27 h7
              · have h3 := f01 e13 e0.symm h29 h0
                have h9 := f01 e35 e1.symm h29 h0
                have h12 := f12 e30.symm e34.symm h8 h9
                have h25 := f01 e41.symm e3.symm h12 h0
                have h28 := f12 e32.symm e63.symm h8 h25
                have h20 := f01 e58 e46.symm h28 h14
                have h5 := f02 e19 e18 h29 h20
                have h30 := f01 e65.symm e20.symm h28 h5
                have h32 := f12 e33.symm e67.symm h8 h30
                have h15 := f02 e48 e49 h29 h30
                have h33 := f01 e68.symm e50.symm h32 h15
                have h10 := f02 e36 e37 h29 h33
                have h26 := f12 e31.symm e57.symm h8 h20
                rcases t1 e26 h10 with h7 | h7
                · have h13 := f02 e27.symm e45 h7 h33
                  have h31 := f01 e29.symm e61.symm h7 h23
                  have h24 := f12 e44.symm e62 h13 h31
                  have h4 := f01 e17 e15 h24 h22
                  have h19 := f01 e23.symm e43.symm h6 h13
                  have h2 := f02 e11 e9 h24 h19
                  exact g3 e59 e10.symm e14.symm h29 h2 h4
                · have h31 := f12 e61.symm e29.symm h23 h7
                  have h16 := f02 e52 e28.symm h29 h7
                  exact g3 e64 e51.symm e12.symm h31 h16 h3
            · rcases t2 e2 h11 with h0 | h0
              · have h25 := f01 e3.symm e55.symm h0 h18
                rcases t0 e23.symm h6 with h19 | h19
                · have h32 := f12 e56.symm e33.symm h19 h8
                  rcases t1 e9 h19 with h2 | h2
                  · rcases t1 e43 h19 with h13 | h13
                    · rcases t0 e27 h13 with h7 | h7
                      · have h10 := f01 e36 e26.symm h29 h7
                        have h16 := f01 e52 e28.symm h29 h7
                        have h33 := f02 e45.symm e37.symm h13 h10
                        have h15 := f01 e48 e50 h29 h33
                        have h30 := f02 e67 e49.symm h32 h15
                        have h5 := f01 e19 e20 h29 h30
                        have h20 := f12 e46.symm e18.symm h14 h5
                        exact g3 e58.symm e65 e32.symm h20 h30 h8
                      · have h31 := f12 e61.symm e29.symm h23 h7
                        have h27 := f02 e64 e40.symm h31 h11
                        exact g3 e52 e51 e28.symm h29 h27 h7
                    · have h24 := f02 e11.symm e44.symm h2 h13
                      have h33 := f02 e68.symm e45.symm h32 h13
                      have h10 := f01 e36 e37 h29 h33
                      have h15 := f01 e48 e50 h29 h33
                      have h30 := f02 e67 e49.symm h32 h15
                      have h5 := f01 e19 e20 h29 h30
                      have h20 := f12 e46.symm e18.symm h14 h5
                      exact g3 e58.symm e65 e32.symm h20 h30 h8
                  · have h21 := f02 e59 e10.symm h29 h2
                    have h17 := f02 e22.symm e8.symm h6 h2
                    rcases t1 e43 h19 with h13 | h13
                    · have h24 := f02 e44.symm e11.symm h13 h2
                      rcases t0 e27 h13 with h7 | h7
                      · have h10 := f01 e36 e26.symm h29 h7
                        have h16 := f01 e52 e28.symm h29 h7
                        have h33 := f02 e45.symm e37.symm h13 h10
                        have h15 := f01 e48 e50 h29 h33
                        have h30 := f02 e67 e49.symm h32 h15
                        have h5 := f01 e19 e20 h29 h30
                        have h20 := f12 e46.symm e18.symm h14 h5
                        exact g3 e58.symm e65 e32.symm h20 h30 h8
                      · have h10 := f02 e36 e26.symm h29 h7
                        have h16 := f02 e52 e28.symm h29 h7
                        have h27 := f12 e51.symm e40.symm h16 h11
                        exact g3 e64.symm e61.symm e29.symm h27 h23 h7
                    · have h33 := f02 e68.symm e45.symm h32 h13
                      have h10 := f01 e36 e37 h29 h33
                      have h15 := f01 e48 e50 h29 h33
                      have h30 := f02 e67 e49.symm h32 h15
                      have h5 := f01 e19 e20 h29 h30
                      have h20 := f12 e46.symm e18.symm h14 h5
                      exact g3 e58.symm e65 e32.symm h20 h30 h8
                · rcases t2 e9 h19 with h2 | h2
                  · rcases t2 e43 h19 with h13 | h13
                    · rcases t0 e27 h13 with h7 | h7
                      · have h10 := f01 e36 e26.symm h29 h7
                        have h33 := f02 e45.symm e37.symm h13 h10
                        have h15 := f01 e48 e50 h29 h33
                        have h16 := f01 e52 e28.symm h29 h7
                        have h32 := f12 e68 e33.symm h33 h8
                        have h30 := f02 e67 e49.symm h32 h15
                        have h5 := f01 e19 e20 h29 h30
                        have h20 := f12 e46.symm e18.symm h14 h5
                        exact g3 e58.symm e65 e32.symm h20 h30 h8
                      · have h31 := f12 e61.symm e29.symm h23 h7
                        have h27 := f02 e64 e40.symm h31 h11
                        exact g3 e52 e51 e28.symm h29 h27 h7
                    · have h24 := f01 e11.symm e44.symm h2 h13
                      have h31 := f12 e61.symm e62.symm h23 h24
                      have h7 := f01 e29 e27 h31 h13
                      have h27 := f02 e64 e40.symm h31 h11
                      exact g3 e52 e51 e28.symm h29 h27 h7
                  · have h21 := f01 e59 e10.symm h29 h2
                    have h4 := f12 e15 e14 h22 h21
                    have h24 := f01 e17.symm e11.symm h4 h2
                    have h31 := f12 e61.symm e62.symm h23 h24
                    have h27 := f02 e64 e40.symm h31 h11
                    have h16 := f01 e52 e51 h29 h27
                    have h7 := f02 e29 e28 h31 h16
                    have h10 := f01 e36 e26.symm h29 h7
                    have h13 := f12 e27.symm e43 h7 h19
                    have h33 := f02 e45.symm e37.symm h13 h10
                    have h15 := f01 e48 e50 h29 h33
                    have h32 := f12 e68 e33.symm h33 h8
                    have h30 := f02 e67 e49.symm h32 h15
                    have h5 := f01 e19 e20 h29 h30
                    have h20 := f12 e46.symm e18.symm h14 h5
                    exact g3 e58.symm e65 e32.symm h20 h30 h8
              · have h3 := f01 e13 e0.symm h29 h0
                have h9 := f01 e35 e1.symm h29 h0
                rcases t0 e23.symm h6 with h19 | h19
                · have h32 := f12 e56.symm e33.symm h19 h8
                  rcases t1 e9 h19 with h2 | h2
                  · rcases t1 e43 h19 with h13 | h13
                    · rcases t0 e27 h13 with h7 | h7
                      · have h10 := f01 e36 e26.symm h29 h7
                        have h16 := f01 e52 e28.symm h29 h7
                        have h33 := f02 e45.symm e37.symm h13 h10
                        have h15 := f01 e48 e50 h29 h33
                        have h30 := f02 e67 e49.symm h32 h15
                        have h28 := f12 e65 e32.symm h30 h8
                        have h20 := f01 e58 e46.symm h28 h14
                        exact g3 e19 e20 e18 h29 h30 h20
                      · have h31 := f12 e61.symm e29.symm h23 h7
                        have h10 := f02 e36 e26.symm h29 h7
                        have h16 := f02 e52 e28.symm h29 h7
                        exact g3 e64 e51.symm e12.symm h31 h16 h3
                    · have h24 := f02 e11.symm e44.symm h2 h13
                      have h33 := f02 e68.symm e45.symm h32 h13
                      have h10 := f01 e36 e37 h29 h33
                      have h15 := f01 e48 e50 h29 h33
                      have h30 := f02 e67 e49.symm h32 h15
                      have h28 := f12 e65 e32.symm h30 h8
                      have h20 := f01 e58 e46.symm h28 h14
                      exact g3 e19 e20 e18 h29 h30 h20
                  · have h21 := f02 e59 e10.symm h29 h2
                    have h17 := f02 e22.symm e8.symm h6 h2
                    rcases t1 e43 h19 with h13 | h13
                    · have h24 := f02 e44.symm e11.symm h13 h2
                      rcases t0 e27 h13 with h7 | h7
                      · have h10 := f01 e36 e26.symm h29 h7
                        have h16 := f01 e52 e28.symm h29 h7
                        have h33 := f02 e45.symm e37.symm h13 h10
                        have h15 := f01 e48 e50 h29 h33
                        have h30 := f02 e67 e49.symm h32 h15
                        have h28 := f12 e65 e32.symm h30 h8
                        have h20 := f01 e58 e46.symm h28 h14
                        exact g3 e19 e20 e18 h29 h30 h20
                      · have h10 := f02 e36 e26.symm h29 h7
                        have h16 := f02 e52 e28.symm h29 h7
                        have h27 := f12 e51.symm e12.symm h16 h3
                        exact g3 e64.symm e61.symm e29.symm h27 h23 h7
                    · have h33 := f02 e68.symm e45.symm h32 h13
                      have h10 := f01 e36 e37 h29 h33
                      have h15 := f01 e48 e50 h29 h33
                      have h30 := f02 e67 e49.symm h32 h15
                      have h28 := f12 e65 e32.symm h30 h8
                      have h20 := f01 e58 e46.symm h28 h14
                      exact g3 e19 e20 e18 h29 h30 h20
                · rcases t2 e9 h19 with h2 | h2
                  · rcases t2 e43 h19 with h13 | h13
                    · rcases t0 e27 h13 with h7 | h7
                      · have h10 := f01 e36 e26.symm h29 h7
                        have h33 := f02 e45.symm e37.symm h13 h10
                        have h15 := f01 e48 e50 h29 h33
                        have h16 := f01 e52 e28.symm h29 h7
                        have h32 := f12 e68 e33.symm h33 h8
                        have h30 := f02 e67 e49.symm h32 h15
                        have h28 := f12 e65 e32.symm h30 h8
                        have h20 := f01 e58 e46.symm h28 h14
                        exact g3 e19 e20 e18 h29 h30 h20
                      · have h31 := f12 e61.symm e29.symm h23 h7
                        have h10 := f02 e36 e26.symm h29 h7
                        have h33 := f01 e45.symm e37.symm h13 h10
                        have h15 := f02 e48 e50 h29 h33
                        have h16 := f02 e52 e28.symm h29 h7
                        exact g3 e64 e51.symm e12.symm h31 h16 h3
                    · have h24 := f01 e11.symm e44.symm h2 h13
                      have h31 := f12 e61.symm e62.symm h23 h24
                      have h7 := f01 e29 e27 h31 h13
                      have h4 := f12 e15 e17 h22 h24
                      have h10 := f02 e36 e26.symm h29 h7
                      have h16 := f02 e52 e28.symm h29 h7
                      exact g3 e64 e51.symm e12.symm h31 h16 h3
                  · have h21 := f01 e59 e10.symm h29 h2
                    have h4 := f12 e15 e14 h22 h21
                    have h24 := f01 e17.symm e11.symm h4 h2
                    have h31 := f12 e61.symm e62.symm h23 h24
                    have h27 := f02 e64 e12.symm h31 h3
                    have h16 := f01 e52 e51 h29 h27
                    have h7 := f02 e29 e28 h31 h16
                    have h10 := f01 e36 e26.symm h29 h7
                    have h13 := f12 e27.symm e43 h7 h19
                    have h33 := f02 e45.symm e37.symm h13 h10
                    have h15 := f01 e48 e50 h29 h33
                    have h32 := f12 e68 e33.symm h33 h8
                    have h30 := f02 e67 e49.symm h32 h15
                    have h28 := f12 e65 e32.symm h30 h8
                    have h20 := f01 e58 e46.symm h28 h14
                    exact g3 e19 e20 e18 h29 h30 h20
          · have h17 := f02 e53 e22.symm h29 h6
            have h34 := f02 e66.symm e25.symm h29 h6
            rcases t2 e21.symm h6 with h8 | h8
            · have h12 := f01 e30.symm e42 h8 h34
              have h25 := f12 e55.symm e41.symm h18 h12
              have h0 := f02 e3 e2 h25 h11
              exact g3 e35 e1.symm e34 h29 h0 h12
            · rcases t2 e2 h11 with h0 | h0
              · have h25 := f01 e3.symm e55.symm h0 h18
                have h28 := f12 e32.symm e63.symm h8 h25
                have h20 := f01 e58 e46.symm h28 h14
                have h5 := f02 e19 e18 h29 h20
                have h30 := f01 e65.symm e20.symm h28 h5
                have h32 := f12 e33.symm e67.symm h8 h30
                have h19 := f02 e56 e23.symm h32 h6
                have h12 := f12 e30.symm e41 h8 h25
                have h15 := f02 e48 e49 h29 h30
                have h33 := f01 e68.symm e50.symm h32 h15
                have h13 := f12 e43 e45 h19 h33
                have h10 := f02 e36 e37 h29 h33
                have h7 := f01 e27 e26 h13 h10
                have h31 := f12 e61.symm e29.symm h23 h7
                have h27 := f02 e64 e40.symm h31 h11
                exact g3 e52 e51 e28.symm h29 h27 h7
              · have h3 := f01 e13 e0.symm h29 h0
                have h9 := f01 e35 e1.symm h29 h0
                have h12 := f12 e30.symm e34.symm h8 h9
                have h25 := f01 e41.symm e3.symm h12 h0
                have h28 := f12 e32.symm e63.symm h8 h25
                have h20 := f01 e58 e46.symm h28 h14
                have h5 := f02 e19 e18 h29 h20
                have h30 := f01 e65.symm e20.symm h28 h5
                have h32 := f12 e33.symm e67.symm h8 h30
                have h19 := f02 e56 e23.symm h32 h6
                have h15 := f02 e48 e49 h29 h30
                have h33 := f01 e68.symm e50.symm h32 h15
                have h13 := f12 e43 e45 h19 h33
                have h10 := f02 e36 e37 h29 h33
                have h7 := f01 e27 e26 h13 h10
                have h31 := f12 e61.symm e29.symm h23 h7
                have h16 := f02 e52 e28.symm h29 h7
                exact g3 e64 e51.symm e12.symm h31 h16 h3
        · rcases t1 e24 h22 with h6 | h6
          · have h17 := f02 e22.symm e53 h6 h29
            have h34 := f02 e25.symm e66.symm h6 h29
            rcases t0 e21.symm h6 with h8 | h8
            · rcases t2 e2 h11 with h0 | h0
              · have h25 := f01 e3.symm e55.symm h0 h18
                have h28 := f12 e32.symm e63.symm h8 h25
                have h20 := f01 e58 e46.symm h28 h14
                have h3 := f02 e0.symm e13 h0 h29
                have h27 := f12 e12.symm e40.symm h3 h11
                have h31 := f01 e64.symm e61.symm h27 h23
                have h9 := f02 e1.symm e35 h0 h29
                have h16 := f02 e51 e52 h27 h29
                have h7 := f12 e28 e29 h16 h31
                have h10 := f02 e26.symm e36 h7 h29
                have h12 := f12 e30.symm e41 h8 h25
                have h26 := f12 e31.symm e57.symm h8 h20
                rcases t1 e8 h17 with h2 | h2
                · have h24 := f02 e11.symm e62 h2 h31
                  have h13 := f01 e27.symm e44 h7 h24
                  have h33 := f12 e37.symm e45.symm h10 h13
                  have h32 := f01 e68 e33.symm h33 h8
                  have h30 := f02 e65.symm e67 h28 h32
                  exact g3 e50 e49 e48 h33 h30 h29
                · have h19 := f02 e23.symm e9.symm h6 h2
                  have h13 := f01 e27.symm e43 h7 h19
                  have h33 := f12 e37.symm e45.symm h10 h13
                  have h15 := f02 e50 e48 h33 h29
                  have h30 := f01 e65.symm e49.symm h28 h15
                  exact g3 e68 e33.symm e67.symm h33 h8 h30
              · have h3 := f12 e0.symm e13 h0 h29
                have h27 := f02 e12.symm e40.symm h3 h11
                have h9 := f12 e1.symm e35 h0 h29
                have h12 := f01 e34.symm e30.symm h9 h8
                have h16 := f12 e51 e52 h27 h29
                have h25 := f12 e3.symm e41.symm h0 h12
                have h28 := f01 e63.symm e32.symm h25 h8
                have h20 := f12 e46.symm e58 h14 h28
                have h5 := f02 e18 e19 h20 h29
                have h30 := f12 e20.symm e65.symm h5 h28
                have h32 := f01 e67.symm e33.symm h30 h8
                have h19 := f02 e23.symm e56 h6 h32
                have h15 := f02 e49 e48 h30 h29
                have h33 := f12 e50.symm e68.symm h15 h32
                have h13 := f01 e45 e43 h33 h19
                have h7 := f02 e28 e27 h16 h13
                exact g3 e37 e26.symm e36 h33 h7 h29
            · have h12 := f12 e42 e30.symm h34 h8
              have h25 := f01 e41.symm e55.symm h12 h18
              have h9 := f02 e34 e35 h12 h29
              have h0 := f12 e1 e2 h9 h11
              have h3 := f02 e0.symm e13 h0 h29
              have h27 := f12 e12.symm e40.symm h3 h11
              have h31 := f01 e64.symm e61.symm h27 h23
              have h16 := f02 e51 e52 h27 h29
              have h7 := f12 e28 e29 h16 h31
              have h10 := f02 e26.symm e36 h7 h29
              rcases t1 e8 h17 with h2 | h2
              · have h24 := f02 e11.symm e62 h2 h31
                have h13 := f01 e27.symm e44 h7 h24
                have h33 := f12 e37.symm e45.symm h10 h13
                have h32 := f02 e68 e33.symm h33 h8
                exact g3 e9.symm e56 e43.symm h2 h32 h13
              · have h19 := f02 e23.symm e9.symm h6 h2
                have h13 := f01 e27.symm e43 h7 h19
                have h32 := f12 e56.symm e33.symm h19 h8
                exact g3 e68.symm e37.symm e45.symm h32 h10 h13
          · rcases t2 e21.symm h6 with h8 | h8
            · rcases t2 e2 h11 with h0 | h0
              · have h25 := f01 e3.symm e55.symm h0 h18
                have h12 := f02 e30.symm e41 h8 h25
                exact g3 e1.symm e34 e35 h0 h12 h29
              · have h3 := f12 e0.symm e13 h0 h29
                have h27 := f02 e12.symm e40.symm h3 h11
                have h9 := f12 e1.symm e35 h0 h29
                have h16 := f12 e51 e52 h27 h29
                rcases t0 e28 h16 with h7 | h7
                · have h10 := f12 e26.symm e36 h7 h29
                  rcases t1 e27.symm h7 with h13 | h13
                  · have h19 := f02 e43.symm e23.symm h13 h6
                    have h32 := f01 e33.symm e56.symm h8 h19
                    have h33 := f02 e37.symm e68.symm h10 h32
                    have h15 := f12 e50 e48 h33 h29
                    have h30 := f02 e49.symm e67 h15 h32
                    have h28 := f01 e32.symm e65 h8 h30
                    have h20 := f12 e46.symm e58 h14 h28
                    exact g3 e18 e20 e19 h20 h30 h29
                  · have h33 := f02 e37.symm e45.symm h10 h13
                    have h32 := f01 e33.symm e68 h8 h33
                    have h15 := f12 e50 e48 h33 h29
                    have h30 := f02 e49.symm e67 h15 h32
                    have h28 := f01 e32.symm e65 h8 h30
                    have h20 := f12 e46.symm e58 h14 h28
                    exact g3 e18 e20 e19 h20 h30 h29
                · have h31 := f12 e61.symm e29.symm h23 h7
                  rcases t2 e27.symm h7 with h13 | h13
                  · have h19 := f02 e43.symm e23.symm h13 h6
                    have h32 := f01 e33.symm e56.symm h8 h19
                    have h33 := f02 e45.symm e68.symm h13 h32
                    have h15 := f12 e50 e48 h33 h29
                    have h30 := f02 e49.symm e67 h15 h32
                    have h28 := f01 e32.symm e65 h8 h30
                    have h20 := f12 e46.symm e58 h14 h28
                    exact g3 e18 e20 e19 h20 h30 h29
                  · have h19 := f12 e43.symm e23.symm h13 h6
                    have h24 := f01 e62 e44.symm h31 h13
                    have h2 := f02 e9 e11 h19 h24
                    have h4 := f12 e15 e17 h22 h24
                    exact g3 e14.symm e10.symm e59 h4 h2 h29
            · rcases t2 e2 h11 with h0 | h0
              · have h25 := f01 e3.symm e55.symm h0 h18
                have h12 := f12 e30.symm e41 h8 h25
                have h28 := f12 e32.symm e63.symm h8 h25
                have h20 := f01 e58 e46.symm h28 h14
                have h3 := f02 e0.symm e13 h0 h29
                have h27 := f12 e12.symm e40.symm h3 h11
                have h31 := f01 e64.symm e61.symm h27 h23
                have h16 := f02 e51 e52 h27 h29
                have h7 := f12 e28 e29 h16 h31
                have h10 := f02 e26.symm e36 h7 h29
                have h9 := f02 e1.symm e35 h0 h29
                have h26 := f12 e31.symm e57.symm h8 h20
                have h34 := f02 e42.symm e25.symm h12 h6
                rcases t0 e27.symm h7 with h13 | h13
                · have h19 := f12 e43.symm e23.symm h13 h6
                  have h24 := f12 e44.symm e62 h13 h31
                  have h32 := f01 e56.symm e33.symm h19 h8
                  have h30 := f02 e65.symm e67 h28 h32
                  have h4 := f01 e17 e15 h24 h22
                  have h15 := f12 e49 e48 h30 h29
                  exact g3 e50.symm e37.symm e68.symm h15 h10 h32
                · have h33 := f12 e37.symm e45.symm h10 h13
                  have h32 := f01 e68 e33.symm h33 h8
                  have h30 := f02 e65.symm e67 h28 h32
                  exact g3 e50 e49 e48 h33 h30 h29
              · have h3 := f12 e0.symm e13 h0 h29
                have h27 := f02 e12.symm e40.symm h3 h11
                have h9 := f12 e1.symm e35 h0 h29
                have h12 := f01 e34.symm e30.symm h9 h8
                have h16 := f12 e51 e52 h27 h29
                have h25 := f12 e3.symm e41.symm h0 h12
                have h28 := f01 e63.symm e32.symm h25 h8
                have h20 := f12 e46.symm e58 h14 h28
                have h5 := f02 e18 e19 h20 h29
                have h30 := f12 e20.symm e65.symm h5 h28
                have h32 := f01 e67.symm e33.symm h30 h8
                have h15 := f02 e49 e48 h30 h29
                have h33 := f12 e50.symm e68.symm h15 h32
                have h10 := f02 e37 e36 h33 h29
                have h7 := f01 e28 e26 h16 h10
                have h13 := f02 e45 e27.symm h33 h7
                have h19 := f12 e43.symm e23.symm h13 h6
                have h31 := f12 e61.symm e29.symm h23 h7
                have h24 := f01 e62 e44.symm h31 h13
                have h2 := f02 e9 e11 h19 h24
                have h4 := f12 e15 e17 h22 h24
                exact g3 e14.symm e10.symm e59 h4 h2 h29
    · have h29 := f12 e47.symm e60.symm h14 h22
      have h4 := f12 e16 e15 h23 h22
      rcases t1 e61.symm h23 with h31 | h31
      · rcases t2 e24 h22 with h6 | h6
        · rcases t0 e21.symm h6 with h8 | h8
          · rcases t1 e46.symm h14 with h20 | h20
            · have h28 := f01 e58.symm e32.symm h20 h8
              have h26 := f01 e57.symm e31.symm h20 h8
              rcases t0 e29 h31 with h7 | h7
              · have h10 := f01 e36 e26.symm h29 h7
                have h16 := f01 e52 e28.symm h29 h7
                have h27 := f02 e64 e51.symm h31 h16
                have h3 := f01 e13 e12 h29 h27
                rcases t2 e0 h3 with h0 | h0
                · have h25 := f02 e3.symm e63 h0 h28
                  have h11 := f01 e2.symm e39 h0 h23
                  exact g3 e5.symm e55 e38.symm h1 h25 h11
                · have h25 := f12 e3.symm e63 h0 h28
                  have h12 := f01 e41 e30.symm h25 h8
                  exact g3 e35 e1.symm e34 h29 h0 h12
              · have h10 := f02 e36 e26.symm h29 h7
                have h16 := f02 e52 e28.symm h29 h7
                have h27 := f01 e64 e51.symm h31 h16
                have h11 := f12 e39 e40 h23 h27
                have h3 := f02 e13 e12 h29 h27
                have h0 := f01 e2 e0 h11 h3
                have h9 := f02 e35 e1.symm h29 h0
                rcases t2 e27.symm h7 with h13 | h13
                · have h33 := f01 e45.symm e37.symm h13 h10
                  have h32 := f12 e33.symm e68 h8 h33
                  have h30 := f02 e67 e65.symm h32 h28
                  exact g3 e48 e49 e50 h29 h30 h33
                · have h19 := f01 e23.symm e43.symm h6 h13
                  have h32 := f12 e33.symm e56.symm h8 h19
                  have h30 := f02 e67 e65.symm h32 h28
                  have h15 := f01 e48 e49 h29 h30
                  exact g3 e68.symm e37.symm e50.symm h32 h10 h15
            · have h18 := f02 e5.symm e54 h1 h20
              have h28 := f12 e32.symm e58.symm h8 h20
              have h25 := f01 e63 e55.symm h28 h18
              have h12 := f12 e30.symm e41 h8 h25
              have h5 := f02 e19 e18 h29 h20
              have h30 := f01 e65.symm e20.symm h28 h5
              have h32 := f12 e33.symm e67.symm h8 h30
              have h15 := f02 e48 e49 h29 h30
              have h33 := f01 e68.symm e50.symm h32 h15
              have h10 := f02 e36 e37 h29 h33
              have h7 := f01 e29 e26 h31 h10
              have h16 := f02 e52 e28.symm h29 h7
              have h27 := f01 e64 e51.symm h31 h16
              have h3 := f02 e13 e12 h29 h27
              have h0 := f12 e0 e3 h3 h25
              exact g3 e2.symm e38 e40 h0 h18 h27
          · rcases t1 e46.symm h14 with h20 | h20
            · have h28 := f02 e58.symm e32.symm h20 h8
              have h26 := f02 e57.symm e31.symm h20 h8
              rcases t0 e29 h31 with h7 | h7
              · have h10 := f01 e36 e26.symm h29 h7
                have h16 := f01 e52 e28.symm h29 h7
                have h27 := f02 e64 e51.symm h31 h16
                have h3 := f01 e13 e12 h29 h27
                rcases t2 e0 h3 with h0 | h0
                · have h25 := f01 e3.symm e63 h0 h28
                  have h11 := f01 e2.symm e39 h0 h23
                  have h18 := f02 e5.symm e38.symm h1 h11
                  rcases t1 e27.symm h7 with h13 | h13
                  · have h33 := f02 e45.symm e37.symm h13 h10
                    have h32 := f12 e68 e33.symm h33 h8
                    have h30 := f01 e67 e65.symm h32 h28
                    exact g3 e48 e50 e49 h29 h33 h30
                  · have h19 := f02 e23.symm e43.symm h6 h13
                    have h32 := f12 e56.symm e33.symm h19 h8
                    have h30 := f01 e67 e65.symm h32 h28
                    have h15 := f02 e48 e49 h29 h30
                    exact g3 e68.symm e50.symm e37.symm h32 h15 h10
                · have h9 := f01 e35 e1.symm h29 h0
                  rcases t1 e27.symm h7 with h13 | h13
                  · have h33 := f02 e45.symm e37.symm h13 h10
                    have h32 := f12 e68 e33.symm h33 h8
                    have h30 := f01 e67 e65.symm h32 h28
                    exact g3 e48 e50 e49 h29 h33 h30
                  · have h19 := f02 e23.symm e43.symm h6 h13
                    have h32 := f12 e56.symm e33.symm h19 h8
                    have h30 := f01 e67 e65.symm h32 h28
                    have h15 := f02 e48 e49 h29 h30
                    exact g3 e68.symm e50.symm e37.symm h32 h15 h10
              · have h10 := f02 e36 e26.symm h29 h7
                have h16 := f02 e52 e28.symm h29 h7
                have h27 := f01 e64 e51.symm h31 h16
                have h11 := f12 e39 e40 h23 h27
                have h3 := f02 e13 e12 h29 h27
                have h0 := f01 e2 e0 h11 h3
                have h25 := f12 e63 e3.symm h28 h0
                have h12 := f02 e41 e30.symm h25 h8
                exact g3 e35 e34 e1.symm h29 h12 h0
            · have h18 := f02 e5.symm e54 h1 h20
              have h5 := f02 e19 e18 h29 h20
              rcases t0 e29 h31 with h7 | h7
              · have h10 := f01 e36 e26.symm h29 h7
                have h16 := f01 e52 e28.symm h29 h7
                have h27 := f02 e64 e51.symm h31 h16
                have h3 := f01 e13 e12 h29 h27
                rcases t2 e0 h3 with h0 | h0
                · have h25 := f01 e3.symm e55.symm h0 h18
                  have h11 := f01 e2.symm e38 h0 h18
                  rcases t1 e27.symm h7 with h13 | h13
                  · have h33 := f02 e45.symm e37.symm h13 h10
                    have h32 := f12 e68 e33.symm h33 h8
                    have h30 := f01 e67 e20.symm h32 h5
                    exact g3 e48 e50 e49 h29 h33 h30
                  · have h19 := f02 e23.symm e43.symm h6 h13
                    have h32 := f12 e56.symm e33.symm h19 h8
                    have h30 := f01 e67 e20.symm h32 h5
                    have h15 := f02 e48 e49 h29 h30
                    exact g3 e68.symm e50.symm e37.symm h32 h15 h10
                · have h9 := f01 e35 e1.symm h29 h0
                  rcases t1 e27.symm h7 with h13 | h13
                  · have h33 := f02 e45.symm e37.symm h13 h10
                    have h32 := f12 e68 e33.symm h33 h8
                    have h30 := f01 e67 e20.symm h32 h5
                    exact g3 e48 e50 e49 h29 h33 h30
                  · have h19 := f02 e23.symm e43.symm h6 h13
                    have h32 := f12 e56.symm e33.symm h19 h8
                    have h30 := f01 e67 e20.symm h32 h5
                    have h15 := f02 e48 e49 h29 h30
                    exact g3 e68.symm e50.symm e37.symm h32 h15 h10
              · have h10 := f02 e36 e26.symm h29 h7
                have h16 := f02 e52 e28.symm h29 h7
                have h27 := f01 e64 e51.symm h31 h16
                have h3 := f02 e13 e12 h29 h27
                have h11 := f12 e38 e40 h18 h27
                have h0 := f01 e2 e0 h11 h3
                have h25 := f12 e55.symm e3.symm h18 h0
                have h12 := f02 e41 e30.symm h25 h8
                exact g3 e35 e34 e1.symm h29 h12 h0
        · have h17 := f01 e53 e22.symm h29 h6
          have h34 := f01 e66.symm e25.symm h29 h6
          rcases t1 e21.symm h6 with h8 | h8
          · have h12 := f02 e30.symm e42 h8 h34
            have h9 := f01 e35 e34 h29 h12
            rcases t1 e46.symm h14 with h20 | h20
            · rcases t2 e1 h9 with h0 | h0
              · have h11 := f01 e2.symm e39 h0 h23
                have h25 := f01 e3.symm e41.symm h0 h12
                have h27 := f02 e64 e40.symm h31 h11
                have h16 := f01 e52 e51 h29 h27
                have h7 := f02 e29 e28 h31 h16
                have h10 := f01 e36 e26.symm h29 h7
                have h28 := f02 e32.symm e63.symm h8 h25
                have h3 := f01 e0.symm e12 h0 h27
                have h18 := f02 e5.symm e38.symm h1 h11
                rcases t2 e8 h17 with h2 | h2
                · have h19 := f01 e9.symm e23.symm h2 h6
                  have h13 := f12 e27.symm e43 h7 h19
                  have h32 := f02 e33.symm e56.symm h8 h19
                  exact g3 e45.symm e68.symm e37.symm h13 h32 h10
                · have h24 := f01 e17.symm e11.symm h4 h2
                  have h13 := f12 e27.symm e44 h7 h24
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f01 e33.symm e68 h8 h33
                  exact g3 e43.symm e9.symm e56 h13 h2 h32
              · have h3 := f01 e13 e0.symm h29 h0
                have h27 := f02 e64 e12.symm h31 h3
                have h16 := f01 e52 e51 h29 h27
                have h7 := f02 e29 e28 h31 h16
                have h10 := f01 e36 e26.symm h29 h7
                rcases t2 e8 h17 with h2 | h2
                · have h19 := f01 e9.symm e23.symm h2 h6
                  have h13 := f12 e27.symm e43 h7 h19
                  have h32 := f02 e33.symm e56.symm h8 h19
                  exact g3 e45.symm e68.symm e37.symm h13 h32 h10
                · have h24 := f01 e17.symm e11.symm h4 h2
                  have h13 := f12 e27.symm e44 h7 h24
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f01 e33.symm e68 h8 h33
                  exact g3 e43.symm e9.symm e56 h13 h2 h32
            · have h18 := f02 e5.symm e54 h1 h20
              have h28 := f02 e32.symm e58.symm h8 h20
              have h5 := f02 e19 e18 h29 h20
              have h26 := f02 e31.symm e57.symm h8 h20
              rcases t2 e1 h9 with h0 | h0
              · have h11 := f01 e2.symm e38 h0 h18
                have h27 := f02 e64 e40.symm h31 h11
                have h16 := f01 e52 e51 h29 h27
                have h7 := f02 e29 e28 h31 h16
                have h10 := f01 e36 e26.symm h29 h7
                have h3 := f01 e0.symm e12 h0 h27
                have h25 := f01 e3.symm e41.symm h0 h12
                rcases t2 e8 h17 with h2 | h2
                · have h19 := f01 e9.symm e23.symm h2 h6
                  have h13 := f12 e27.symm e43 h7 h19
                  have h32 := f02 e33.symm e56.symm h8 h19
                  exact g3 e45.symm e68.symm e37.symm h13 h32 h10
                · have h24 := f01 e17.symm e11.symm h4 h2
                  have h13 := f12 e27.symm e44 h7 h24
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f01 e33.symm e68 h8 h33
                  exact g3 e43.symm e9.symm e56 h13 h2 h32
              · have h3 := f01 e13 e0.symm h29 h0
                have h27 := f02 e64 e12.symm h31 h3
                have h16 := f01 e52 e51 h29 h27
                have h7 := f02 e29 e28 h31 h16
                have h10 := f01 e36 e26.symm h29 h7
                rcases t2 e8 h17 with h2 | h2
                · have h19 := f01 e9.symm e23.symm h2 h6
                  have h13 := f12 e27.symm e43 h7 h19
                  have h32 := f02 e33.symm e56.symm h8 h19
                  exact g3 e45.symm e68.symm e37.symm h13 h32 h10
                · have h24 := f01 e17.symm e11.symm h4 h2
                  have h13 := f12 e27.symm e44 h7 h24
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f01 e33.symm e68 h8 h33
                  exact g3 e43.symm e9.symm e56 h13 h2 h32
          · rcases t1 e46.symm h14 with h20 | h20
            · have h28 := f02 e58.symm e32.symm h20 h8
              have h26 := f02 e57.symm e31.symm h20 h8
              rcases t2 e8 h17 with h2 | h2
              · have h19 := f01 e9.symm e23.symm h2 h6
                rcases t0 e29 h31 with h7 | h7
                · have h13 := f12 e27.symm e43 h7 h19
                  have h10 := f01 e36 e26.symm h29 h7
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h15 := f01 e48 e50 h29 h33
                  have h30 := f12 e65.symm e49.symm h28 h15
                  exact g3 e67.symm e68 e33.symm h30 h33 h8
                · have h10 := f02 e36 e26.symm h29 h7
                  have h16 := f02 e52 e28.symm h29 h7
                  have h27 := f01 e64 e51.symm h31 h16
                  have h11 := f12 e39 e40 h23 h27
                  have h3 := f02 e13 e12 h29 h27
                  have h0 := f01 e2 e0 h11 h3
                  have h25 := f12 e63 e3.symm h28 h0
                  have h9 := f02 e35 e1.symm h29 h0
                  exact g3 e41 e34.symm e30.symm h25 h9 h8
              · have h24 := f01 e17.symm e11.symm h4 h2
                have h21 := f01 e14.symm e10.symm h4 h2
                rcases t0 e29 h31 with h7 | h7
                · have h13 := f12 e27.symm e44 h7 h24
                  have h10 := f01 e36 e26.symm h29 h7
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f12 e68 e33.symm h33 h8
                  have h30 := f01 e67 e65.symm h32 h28
                  exact g3 e48 e50 e49 h29 h33 h30
                · have h10 := f02 e36 e26.symm h29 h7
                  have h16 := f02 e52 e28.symm h29 h7
                  have h27 := f01 e64 e51.symm h31 h16
                  have h11 := f12 e39 e40 h23 h27
                  have h3 := f02 e13 e12 h29 h27
                  have h0 := f01 e2 e0 h11 h3
                  have h25 := f12 e63 e3.symm h28 h0
                  have h9 := f02 e35 e1.symm h29 h0
                  exact g3 e41 e34.symm e30.symm h25 h9 h8
            · have h18 := f02 e5.symm e54 h1 h20
              have h5 := f02 e19 e18 h29 h20
              rcases t2 e8 h17 with h2 | h2
              · have h19 := f01 e9.symm e23.symm h2 h6
                rcases t0 e29 h31 with h7 | h7
                · have h13 := f12 e27.symm e43 h7 h19
                  have h10 := f01 e36 e26.symm h29 h7
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h15 := f01 e48 e50 h29 h33
                  have h30 := f12 e20.symm e49.symm h5 h15
                  exact g3 e67.symm e68 e33.symm h30 h33 h8
                · have h10 := f02 e36 e26.symm h29 h7
                  have h16 := f02 e52 e28.symm h29 h7
                  have h27 := f01 e64 e51.symm h31 h16
                  have h3 := f02 e13 e12 h29 h27
                  have h11 := f12 e38 e40 h18 h27
                  have h0 := f01 e2 e0 h11 h3
                  have h25 := f12 e55.symm e3.symm h18 h0
                  have h9 := f02 e35 e1.symm h29 h0
                  exact g3 e41 e34.symm e30.symm h25 h9 h8
              · have h24 := f01 e17.symm e11.symm h4 h2
                have h21 := f01 e14.symm e10.symm h4 h2
                rcases t0 e29 h31 with h7 | h7
                · have h13 := f12 e27.symm e44 h7 h24
                  have h10 := f01 e36 e26.symm h29 h7
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f12 e68 e33.symm h33 h8
                  have h30 := f01 e67 e20.symm h32 h5
                  exact g3 e48 e50 e49 h29 h33 h30
                · have h10 := f02 e36 e26.symm h29 h7
                  have h16 := f02 e52 e28.symm h29 h7
                  have h27 := f01 e64 e51.symm h31 h16
                  have h3 := f02 e13 e12 h29 h27
                  have h11 := f12 e38 e40 h18 h27
                  have h0 := f01 e2 e0 h11 h3
                  have h25 := f12 e55.symm e3.symm h18 h0
                  have h9 := f02 e35 e1.symm h29 h0
                  exact g3 e41 e34.symm e30.symm h25 h9 h8
      · have h24 := f02 e17.symm e62 h4 h31
        rcases t2 e24 h22 with h6 | h6
        · rcases t0 e21.symm h6 with h8 | h8
          · rcases t1 e46.symm h14 with h20 | h20
            · have h28 := f01 e58.symm e32.symm h20 h8
              have h26 := f01 e57.symm e31.symm h20 h8
              rcases t1 e11 h24 with h2 | h2
              · rcases t2 e29 h31 with h7 | h7
                · have h13 := f01 e27.symm e44 h7 h24
                  have h19 := f02 e9.symm e43.symm h2 h13
                  rcases t1 e39 h23 with h11 | h11
                  · have h27 := f02 e40.symm e64 h11 h31
                    have h3 := f01 e13 e12 h29 h27
                    have h0 := f02 e2 e0 h11 h3
                    have h25 := f12 e3.symm e63 h0 h28
                    have h12 := f01 e41 e30.symm h25 h8
                    exact g3 e35 e1.symm e34 h29 h0 h12
                  · have h18 := f02 e5.symm e38.symm h1 h11
                    have h25 := f12 e55.symm e63 h18 h28
                    have h0 := f02 e3 e2 h25 h11
                    have h12 := f01 e41 e30.symm h25 h8
                    exact g3 e35 e1.symm e34 h29 h0 h12
                · have h10 := f01 e36 e26.symm h29 h7
                  have h16 := f01 e52 e28.symm h29 h7
                  rcases t1 e39 h23 with h11 | h11
                  · have h27 := f02 e40.symm e51.symm h11 h16
                    have h3 := f01 e13 e12 h29 h27
                    have h0 := f02 e2 e0 h11 h3
                    have h25 := f12 e3.symm e63 h0 h28
                    have h12 := f01 e41 e30.symm h25 h8
                    exact g3 e35 e1.symm e34 h29 h0 h12
                  · have h18 := f02 e5.symm e38.symm h1 h11
                    have h25 := f12 e55.symm e63 h18 h28
                    have h0 := f02 e3 e2 h25 h11
                    have h12 := f01 e41 e30.symm h25 h8
                    exact g3 e35 e1.symm e34 h29 h0 h12
              · have h19 := f02 e23.symm e9.symm h6 h2
                have h17 := f02 e22.symm e8.symm h6 h2
                have h21 := f02 e14.symm e10.symm h4 h2
                rcases t2 e29 h31 with h7 | h7
                · have h13 := f01 e27.symm e43 h7 h19
                  rcases t1 e39 h23 with h11 | h11
                  · have h27 := f02 e40.symm e64 h11 h31
                    have h3 := f01 e13 e12 h29 h27
                    have h0 := f02 e2 e0 h11 h3
                    have h25 := f12 e3.symm e63 h0 h28
                    have h12 := f01 e41 e30.symm h25 h8
                    exact g3 e35 e1.symm e34 h29 h0 h12
                  · have h18 := f02 e5.symm e38.symm h1 h11
                    have h25 := f12 e55.symm e63 h18 h28
                    have h0 := f02 e3 e2 h25 h11
                    have h12 := f01 e41 e30.symm h25 h8
                    exact g3 e35 e1.symm e34 h29 h0 h12
                · have h10 := f01 e36 e26.symm h29 h7
                  have h16 := f01 e52 e28.symm h29 h7
                  rcases t1 e39 h23 with h11 | h11
                  · have h27 := f02 e40.symm e51.symm h11 h16
                    have h3 := f01 e13 e12 h29 h27
                    have h0 := f02 e2 e0 h11 h3
                    have h25 := f12 e3.symm e63 h0 h28
                    have h12 := f01 e41 e30.symm h25 h8
                    exact g3 e35 e1.symm e34 h29 h0 h12
                  · have h18 := f02 e5.symm e38.symm h1 h11
                    have h25 := f12 e55.symm e63 h18 h28
                    have h0 := f02 e3 e2 h25 h11
                    have h12 := f01 e41 e30.symm h25 h8
                    exact g3 e35 e1.symm e34 h29 h0 h12
            · have h18 := f02 e5.symm e54 h1 h20
              have h28 := f12 e32.symm e58.symm h8 h20
              have h25 := f01 e63 e55.symm h28 h18
              have h12 := f12 e30.symm e41 h8 h25
              have h5 := f02 e19 e18 h29 h20
              have h30 := f01 e65.symm e20.symm h28 h5
              have h32 := f12 e33.symm e67.symm h8 h30
              have h15 := f02 e48 e49 h29 h30
              have h33 := f01 e68.symm e50.symm h32 h15
              have h13 := f12 e44 e45 h24 h33
              have h7 := f02 e27 e29 h13 h31
              exact g3 e36 e26.symm e37 h29 h7 h33
          · rcases t1 e46.symm h14 with h20 | h20
            · have h28 := f02 e58.symm e32.symm h20 h8
              have h26 := f02 e57.symm e31.symm h20 h8
              rcases t1 e11 h24 with h2 | h2
              · rcases t2 e29 h31 with h7 | h7
                · have h13 := f01 e27.symm e44 h7 h24
                  have h19 := f02 e9.symm e43.symm h2 h13
                  have h32 := f12 e56.symm e33.symm h19 h8
                  have h30 := f01 e67 e65.symm h32 h28
                  have h33 := f02 e68.symm e45.symm h32 h13
                  exact g3 e48 e50 e49 h29 h33 h30
                · have h10 := f01 e36 e26.symm h29 h7
                  have h16 := f01 e52 e28.symm h29 h7
                  rcases t1 e39 h23 with h11 | h11
                  · have h27 := f02 e40.symm e51.symm h11 h16
                    have h3 := f01 e13 e12 h29 h27
                    have h0 := f02 e2 e0 h11 h3
                    have h9 := f01 e35 e1.symm h29 h0
                    rcases t1 e65.symm h28 with h30 | h30
                    · have h32 := f02 e67.symm e33.symm h30 h8
                      have h33 := f12 e68.symm e37.symm h32 h10
                      have h13 := f01 e45 e27.symm h33 h7
                      exact g3 e9.symm e56 e43.symm h2 h32 h13
                    · have h15 := f02 e48 e49 h29 h30
                      have h33 := f12 e50.symm e37.symm h15 h10
                      have h13 := f01 e45 e27.symm h33 h7
                      have h19 := f02 e9.symm e43.symm h2 h13
                      exact g3 e68 e56.symm e33.symm h33 h19 h8
                  · have h18 := f02 e5.symm e38.symm h1 h11
                    rcases t2 e2 h11 with h0 | h0
                    · have h25 := f01 e3.symm e55.symm h0 h18
                      rcases t1 e65.symm h28 with h30 | h30
                      · have h32 := f02 e67.symm e33.symm h30 h8
                        have h33 := f12 e68.symm e37.symm h32 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        exact g3 e9.symm e56 e43.symm h2 h32 h13
                      · have h15 := f02 e48 e49 h29 h30
                        have h33 := f12 e50.symm e37.symm h15 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        have h19 := f02 e9.symm e43.symm h2 h13
                        exact g3 e68 e56.symm e33.symm h33 h19 h8
                    · have h3 := f01 e13 e0.symm h29 h0
                      have h9 := f01 e35 e1.symm h29 h0
                      rcases t1 e65.symm h28 with h30 | h30
                      · have h32 := f02 e67.symm e33.symm h30 h8
                        have h33 := f12 e68.symm e37.symm h32 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        exact g3 e9.symm e56 e43.symm h2 h32 h13
                      · have h15 := f02 e48 e49 h29 h30
                        have h33 := f12 e50.symm e37.symm h15 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        have h19 := f02 e9.symm e43.symm h2 h13
                        exact g3 e68 e56.symm e33.symm h33 h19 h8
              · have h19 := f02 e23.symm e9.symm h6 h2
                have h32 := f12 e56.symm e33.symm h19 h8
                have h30 := f01 e67 e65.symm h32 h28
                have h15 := f02 e48 e49 h29 h30
                have h33 := f01 e68.symm e50.symm h32 h15
                have h10 := f02 e36 e37 h29 h33
                have h7 := f12 e26 e29 h10 h31
                exact g3 e27.symm e43 e45 h7 h19 h33
            · have h18 := f02 e5.symm e54 h1 h20
              have h5 := f02 e19 e18 h29 h20
              rcases t1 e11 h24 with h2 | h2
              · rcases t2 e29 h31 with h7 | h7
                · have h13 := f01 e27.symm e44 h7 h24
                  have h19 := f02 e9.symm e43.symm h2 h13
                  have h32 := f12 e56.symm e33.symm h19 h8
                  have h30 := f01 e67 e20.symm h32 h5
                  have h33 := f02 e68.symm e45.symm h32 h13
                  exact g3 e48 e50 e49 h29 h33 h30
                · have h10 := f01 e36 e26.symm h29 h7
                  have h16 := f01 e52 e28.symm h29 h7
                  rcases t2 e30.symm h8 with h12 | h12
                  · have h25 := f01 e41.symm e55.symm h12 h18
                    rcases t2 e3 h25 with h0 | h0
                    · have h11 := f01 e2.symm e38 h0 h18
                      rcases t1 e20.symm h5 with h30 | h30
                      · have h32 := f02 e67.symm e33.symm h30 h8
                        have h33 := f12 e68.symm e37.symm h32 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        exact g3 e9.symm e56 e43.symm h2 h32 h13
                      · have h15 := f02 e48 e49 h29 h30
                        have h33 := f12 e50.symm e37.symm h15 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        have h19 := f02 e9.symm e43.symm h2 h13
                        exact g3 e68 e56.symm e33.symm h33 h19 h8
                    · have h3 := f01 e13 e0.symm h29 h0
                      have h9 := f01 e34 e1.symm h12 h0
                      rcases t1 e20.symm h5 with h30 | h30
                      · have h32 := f02 e67.symm e33.symm h30 h8
                        have h33 := f12 e68.symm e37.symm h32 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        exact g3 e9.symm e56 e43.symm h2 h32 h13
                      · have h15 := f02 e48 e49 h29 h30
                        have h33 := f12 e50.symm e37.symm h15 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        have h19 := f02 e9.symm e43.symm h2 h13
                        exact g3 e68 e56.symm e33.symm h33 h19 h8
                  · have h9 := f01 e35 e34 h29 h12
                    have h34 := f01 e25.symm e42.symm h6 h12
                    rcases t2 e1 h9 with h0 | h0
                    · have h11 := f01 e2.symm e38 h0 h18
                      have h25 := f01 e3.symm e41.symm h0 h12
                      rcases t1 e20.symm h5 with h30 | h30
                      · have h32 := f02 e67.symm e33.symm h30 h8
                        have h33 := f12 e68.symm e37.symm h32 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        exact g3 e9.symm e56 e43.symm h2 h32 h13
                      · have h15 := f02 e48 e49 h29 h30
                        have h33 := f12 e50.symm e37.symm h15 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        have h19 := f02 e9.symm e43.symm h2 h13
                        exact g3 e68 e56.symm e33.symm h33 h19 h8
                    · have h3 := f01 e13 e0.symm h29 h0
                      rcases t1 e20.symm h5 with h30 | h30
                      · have h32 := f02 e67.symm e33.symm h30 h8
                        have h33 := f12 e68.symm e37.symm h32 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        exact g3 e9.symm e56 e43.symm h2 h32 h13
                      · have h15 := f02 e48 e49 h29 h30
                        have h33 := f12 e50.symm e37.symm h15 h10
                        have h13 := f01 e45 e27.symm h33 h7
                        have h19 := f02 e9.symm e43.symm h2 h13
                        exact g3 e68 e56.symm e33.symm h33 h19 h8
              · have h19 := f02 e23.symm e9.symm h6 h2
                have h32 := f12 e56.symm e33.symm h19 h8
                have h30 := f01 e67 e20.symm h32 h5
                have h15 := f02 e48 e49 h29 h30
                have h33 := f01 e68.symm e50.symm h32 h15
                have h10 := f02 e36 e37 h29 h33
                have h7 := f12 e26 e29 h10 h31
                exact g3 e27.symm e43 e45 h7 h19 h33
        · have h17 := f01 e53 e22.symm h29 h6
          have h2 := f12 e11 e8 h24 h17
          have h19 := f01 e9.symm e23.symm h2 h6
          have h13 := f12 e44 e43 h24 h19
          have h7 := f02 e27 e29 h13 h31
          have h10 := f01 e36 e26.symm h29 h7
          have h33 := f02 e45.symm e37.symm h13 h10
          have h32 := f12 e68 e56.symm h33 h19
          have h8 := f01 e33 e21.symm h32 h6
          have h15 := f01 e48 e50 h29 h33
          have h30 := f02 e67 e49.symm h32 h15
          have h28 := f12 e65 e32.symm h30 h8
          have h20 := f01 e58 e46.symm h28 h14
          exact g3 e19 e20 e18 h29 h30 h20
  · rcases t0 e6.symm h1 with h22 | h22
    · have h4 := f12 e15 e16 h22 h23
      rcases t1 e46.symm h14 with h20 | h20
      · rcases t1 e47.symm h14 with h29 | h29
        · rcases t1 e24 h22 with h6 | h6
          · rcases t0 e21.symm h6 with h8 | h8
            · have h28 := f01 e58.symm e32.symm h20 h8
              have h26 := f01 e57.symm e31.symm h20 h8
              rcases t2 e39 h23 with h11 | h11
              · rcases t0 e2 h11 with h0 | h0
                · have h25 := f12 e3.symm e63 h0 h28
                  have h12 := f01 e41 e30.symm h25 h8
                  exact g3 e35 e1.symm e34 h29 h0 h12
                · have h3 := f02 e13 e0.symm h29 h0
                  have h27 := f01 e40.symm e12.symm h11 h3
                  have h9 := f02 e35 e1.symm h29 h0
                  have h16 := f02 e52 e51 h29 h27
                  rcases t1 e28 h16 with h7 | h7
                  · have h31 := f02 e29.symm e61.symm h7 h23
                    have h24 := f01 e17.symm e62 h4 h31
                    have h13 := f02 e27.symm e44 h7 h24
                    have h19 := f01 e23.symm e43.symm h6 h13
                    have h32 := f12 e33.symm e56.symm h8 h19
                    have h30 := f02 e67 e65.symm h32 h28
                    have h33 := f01 e68.symm e45.symm h32 h13
                    exact g3 e48 e49 e50 h29 h30 h33
                  · have h10 := f02 e36 e26.symm h29 h7
                    rcases t2 e27.symm h7 with h13 | h13
                    · have h33 := f01 e45.symm e37.symm h13 h10
                      have h32 := f12 e33.symm e68 h8 h33
                      have h30 := f02 e67 e65.symm h32 h28
                      exact g3 e48 e49 e50 h29 h30 h33
                    · have h19 := f01 e23.symm e43.symm h6 h13
                      have h24 := f01 e17.symm e44.symm h4 h13
                      have h32 := f12 e33.symm e56.symm h8 h19
                      have h30 := f02 e67 e65.symm h32 h28
                      have h15 := f01 e48 e49 h29 h30
                      exact g3 e68.symm e37.symm e50.symm h32 h10 h15
              · have h18 := f01 e5.symm e38.symm h1 h11
                rcases t1 e2 h11 with h0 | h0
                · have h25 := f02 e3.symm e55.symm h0 h18
                  rcases t0 e23.symm h6 with h19 | h19
                  · rcases t1 e9 h19 with h2 | h2
                    · rcases t1 e43 h19 with h13 | h13
                      · rcases t0 e27 h13 with h7 | h7
                        · have h31 := f12 e29.symm e61.symm h7 h23
                          have h27 := f01 e64 e40.symm h31 h11
                          exact g3 e52 e28.symm e51 h29 h7 h27
                        · have h10 := f02 e36 e26.symm h29 h7
                          have h33 := f01 e45.symm e37.symm h13 h10
                          have h15 := f02 e48 e50 h29 h33
                          have h30 := f12 e49.symm e65.symm h15 h28
                          exact g3 e67.symm e33.symm e68 h30 h8 h33
                      · have h24 := f02 e11.symm e44.symm h2 h13
                        have h31 := f12 e62.symm e61.symm h24 h23
                        have h7 := f02 e29 e27 h31 h13
                        have h27 := f01 e64 e40.symm h31 h11
                        exact g3 e52 e28.symm e51 h29 h7 h27
                    · have h24 := f02 e17.symm e11.symm h4 h2
                      have h31 := f12 e62.symm e61.symm h24 h23
                      have h27 := f01 e64 e40.symm h31 h11
                      have h16 := f02 e52 e51 h29 h27
                      have h7 := f01 e29 e28 h31 h16
                      have h10 := f02 e36 e26.symm h29 h7
                      have h13 := f12 e43 e27.symm h19 h7
                      have h33 := f01 e45.symm e37.symm h13 h10
                      have h15 := f02 e48 e50 h29 h33
                      have h30 := f12 e49.symm e65.symm h15 h28
                      exact g3 e67.symm e33.symm e68 h30 h8 h33
                  · have h32 := f12 e33.symm e56.symm h8 h19
                    have h30 := f02 e67 e65.symm h32 h28
                    have h15 := f01 e48 e49 h29 h30
                    have h33 := f02 e68.symm e50.symm h32 h15
                    have h13 := f12 e45 e43 h33 h19
                    have h10 := f01 e36 e37 h29 h33
                    have h7 := f02 e27 e26 h13 h10
                    have h31 := f12 e29.symm e61.symm h7 h23
                    have h27 := f01 e64 e40.symm h31 h11
                    exact g3 e52 e28.symm e51 h29 h7 h27
                · have h3 := f02 e13 e0.symm h29 h0
                  have h9 := f02 e35 e1.symm h29 h0
                  rcases t0 e23.symm h6 with h19 | h19
                  · rcases t1 e9 h19 with h2 | h2
                    · rcases t1 e43 h19 with h13 | h13
                      · rcases t0 e27 h13 with h7 | h7
                        · have h31 := f12 e29.symm e61.symm h7 h23
                          have h10 := f01 e36 e26.symm h29 h7
                          have h33 := f02 e45.symm e37.symm h13 h10
                          have h15 := f01 e48 e50 h29 h33
                          have h16 := f01 e52 e28.symm h29 h7
                          exact g3 e64 e12.symm e51.symm h31 h3 h16
                        · have h10 := f02 e36 e26.symm h29 h7
                          have h33 := f01 e45.symm e37.symm h13 h10
                          have h15 := f02 e48 e50 h29 h33
                          have h30 := f12 e49.symm e65.symm h15 h28
                          exact g3 e67.symm e33.symm e68 h30 h8 h33
                      · have h24 := f02 e11.symm e44.symm h2 h13
                        have h31 := f12 e62.symm e61.symm h24 h23
                        have h7 := f02 e29 e27 h31 h13
                        have h10 := f01 e36 e26.symm h29 h7
                        have h16 := f01 e52 e28.symm h29 h7
                        exact g3 e64 e12.symm e51.symm h31 h3 h16
                    · have h24 := f02 e17.symm e11.symm h4 h2
                      have h31 := f12 e62.symm e61.symm h24 h23
                      have h27 := f01 e64 e12.symm h31 h3
                      have h16 := f02 e52 e51 h29 h27
                      have h7 := f01 e29 e28 h31 h16
                      have h10 := f02 e36 e26.symm h29 h7
                      have h13 := f12 e43 e27.symm h19 h7
                      have h33 := f01 e45.symm e37.symm h13 h10
                      have h15 := f02 e48 e50 h29 h33
                      have h30 := f12 e49.symm e65.symm h15 h28
                      exact g3 e67.symm e33.symm e68 h30 h8 h33
                  · have h32 := f12 e33.symm e56.symm h8 h19
                    have h30 := f02 e67 e65.symm h32 h28
                    have h15 := f01 e48 e49 h29 h30
                    have h33 := f02 e68.symm e50.symm h32 h15
                    have h13 := f12 e45 e43 h33 h19
                    have h10 := f01 e36 e37 h29 h33
                    have h7 := f02 e27 e26 h13 h10
                    have h31 := f12 e29.symm e61.symm h7 h23
                    have h16 := f01 e52 e28.symm h29 h7
                    exact g3 e64 e12.symm e51.symm h31 h3 h16
            · have h28 := f02 e58.symm e32.symm h20 h8
              have h26 := f02 e57.symm e31.symm h20 h8
              rcases t2 e39 h23 with h11 | h11
              · rcases t0 e2 h11 with h0 | h0
                · have h3 := f01 e13 e0.symm h29 h0
                  have h27 := f02 e40.symm e12.symm h11 h3
                  have h31 := f12 e64.symm e61.symm h27 h23
                  have h9 := f01 e35 e1.symm h29 h0
                  have h16 := f01 e52 e51 h29 h27
                  have h7 := f02 e29 e28 h31 h16
                  have h10 := f01 e36 e26.symm h29 h7
                  rcases t1 e27.symm h7 with h13 | h13
                  · have h33 := f02 e45.symm e37.symm h13 h10
                    have h32 := f12 e68 e33.symm h33 h8
                    have h30 := f01 e67 e65.symm h32 h28
                    exact g3 e48 e50 e49 h29 h33 h30
                  · have h19 := f02 e23.symm e43.symm h6 h13
                    have h32 := f12 e56.symm e33.symm h19 h8
                    have h30 := f01 e67 e65.symm h32 h28
                    have h15 := f02 e48 e49 h29 h30
                    exact g3 e68.symm e50.symm e37.symm h32 h15 h10
                · have h25 := f12 e63 e3.symm h28 h0
                  have h12 := f02 e41 e30.symm h25 h8
                  exact g3 e35 e34 e1.symm h29 h12 h0
              · have h18 := f01 e5.symm e38.symm h1 h11
                have h25 := f12 e63 e55.symm h28 h18
                have h0 := f01 e3 e2 h25 h11
                have h12 := f02 e41 e30.symm h25 h8
                exact g3 e35 e34 e1.symm h29 h12 h0
          · have h17 := f02 e53 e22.symm h29 h6
            have h34 := f02 e66.symm e25.symm h29 h6
            rcases t2 e21.symm h6 with h8 | h8
            · have h12 := f01 e30.symm e42 h8 h34
              have h9 := f02 e35 e34 h29 h12
              rcases t1 e1 h9 with h0 | h0
              · have h11 := f02 e2.symm e39 h0 h23
                have h25 := f02 e3.symm e41.symm h0 h12
                have h28 := f01 e32.symm e63.symm h8 h25
                have h18 := f01 e5.symm e38.symm h1 h11
                rcases t1 e8 h17 with h2 | h2
                · have h19 := f02 e9.symm e23.symm h2 h6
                  have h32 := f01 e33.symm e56.symm h8 h19
                  rcases t1 e43 h19 with h13 | h13
                  · have h33 := f02 e45.symm e68.symm h13 h32
                    have h10 := f01 e36 e37 h29 h33
                    have h7 := f02 e27 e26 h13 h10
                    have h31 := f12 e29.symm e61.symm h7 h23
                    have h27 := f01 e64 e40.symm h31 h11
                    exact g3 e52 e28.symm e51 h29 h7 h27
                  · have h24 := f02 e11.symm e44.symm h2 h13
                    have h31 := f12 e62.symm e61.symm h24 h23
                    have h7 := f02 e29 e27 h31 h13
                    have h27 := f01 e64 e40.symm h31 h11
                    exact g3 e52 e28.symm e51 h29 h7 h27
                · have h24 := f02 e17.symm e11.symm h4 h2
                  have h31 := f12 e62.symm e61.symm h24 h23
                  have h27 := f01 e64 e40.symm h31 h11
                  have h16 := f02 e52 e51 h29 h27
                  have h7 := f01 e29 e28 h31 h16
                  have h13 := f12 e44 e27.symm h24 h7
                  have h10 := f02 e36 e26.symm h29 h7
                  have h33 := f01 e45.symm e37.symm h13 h10
                  have h32 := f02 e33.symm e68 h8 h33
                  exact g3 e43.symm e56 e9.symm h13 h32 h2
              · have h3 := f02 e13 e0.symm h29 h0
                rcases t1 e8 h17 with h2 | h2
                · have h19 := f02 e9.symm e23.symm h2 h6
                  have h32 := f01 e33.symm e56.symm h8 h19
                  rcases t1 e43 h19 with h13 | h13
                  · have h33 := f02 e45.symm e68.symm h13 h32
                    have h10 := f01 e36 e37 h29 h33
                    have h7 := f02 e27 e26 h13 h10
                    have h31 := f12 e29.symm e61.symm h7 h23
                    have h27 := f01 e64 e12.symm h31 h3
                    exact g3 e52 e28.symm e51 h29 h7 h27
                  · have h24 := f02 e11.symm e44.symm h2 h13
                    have h31 := f12 e62.symm e61.symm h24 h23
                    have h7 := f02 e29 e27 h31 h13
                    have h27 := f01 e64 e12.symm h31 h3
                    exact g3 e52 e28.symm e51 h29 h7 h27
                · have h24 := f02 e17.symm e11.symm h4 h2
                  have h31 := f12 e62.symm e61.symm h24 h23
                  have h27 := f01 e64 e12.symm h31 h3
                  have h16 := f02 e52 e51 h29 h27
                  have h7 := f01 e29 e28 h31 h16
                  have h13 := f12 e44 e27.symm h24 h7
                  have h10 := f02 e36 e26.symm h29 h7
                  have h33 := f01 e45.symm e37.symm h13 h10
                  have h32 := f02 e33.symm e68 h8 h33
                  exact g3 e43.symm e56 e9.symm h13 h32 h2
            · have h28 := f01 e58.symm e32.symm h20 h8
              have h26 := f01 e57.symm e31.symm h20 h8
              rcases t1 e8 h17 with h2 | h2
              · have h19 := f02 e9.symm e23.symm h2 h6
                rcases t2 e39 h23 with h11 | h11
                · rcases t0 e2 h11 with h0 | h0
                  · have h25 := f12 e3.symm e63 h0 h28
                    have h3 := f01 e13 e0.symm h29 h0
                    have h27 := f02 e40.symm e12.symm h11 h3
                    have h31 := f12 e64.symm e61.symm h27 h23
                    have h9 := f01 e35 e1.symm h29 h0
                    exact g3 e41 e30.symm e34.symm h25 h8 h9
                  · have h3 := f02 e13 e0.symm h29 h0
                    have h27 := f01 e40.symm e12.symm h11 h3
                    have h9 := f02 e35 e1.symm h29 h0
                    have h16 := f02 e52 e51 h29 h27
                    rcases t1 e28 h16 with h7 | h7
                    · have h13 := f01 e27.symm e43 h7 h19
                      have h24 := f02 e11.symm e44.symm h2 h13
                      exact g3 e29.symm e62.symm e61.symm h7 h24 h23
                    · have h13 := f12 e43 e27.symm h19 h7
                      have h10 := f02 e36 e26.symm h29 h7
                      have h33 := f01 e45.symm e37.symm h13 h10
                      have h15 := f02 e48 e50 h29 h33
                      have h30 := f12 e49.symm e65.symm h15 h28
                      exact g3 e67.symm e33.symm e68 h30 h8 h33
                · have h18 := f01 e5.symm e38.symm h1 h11
                  rcases t1 e2 h11 with h0 | h0
                  · have h25 := f02 e3.symm e55.symm h0 h18
                    rcases t1 e43 h19 with h13 | h13
                    · rcases t0 e27 h13 with h7 | h7
                      · have h31 := f12 e29.symm e61.symm h7 h23
                        have h27 := f01 e64 e40.symm h31 h11
                        exact g3 e52 e28.symm e51 h29 h7 h27
                      · have h10 := f02 e36 e26.symm h29 h7
                        have h33 := f01 e45.symm e37.symm h13 h10
                        have h15 := f02 e48 e50 h29 h33
                        have h30 := f12 e49.symm e65.symm h15 h28
                        exact g3 e67.symm e33.symm e68 h30 h8 h33
                    · have h24 := f02 e11.symm e44.symm h2 h13
                      have h31 := f12 e62.symm e61.symm h24 h23
                      have h7 := f02 e29 e27 h31 h13
                      have h27 := f01 e64 e40.symm h31 h11
                      exact g3 e52 e28.symm e51 h29 h7 h27
                  · have h3 := f02 e13 e0.symm h29 h0
                    have h9 := f02 e35 e1.symm h29 h0
                    rcases t1 e43 h19 with h13 | h13
                    · rcases t0 e27 h13 with h7 | h7
                      · have h31 := f12 e29.symm e61.symm h7 h23
                        have h10 := f01 e36 e26.symm h29 h7
                        have h33 := f02 e45.symm e37.symm h13 h10
                        have h15 := f01 e48 e50 h29 h33
                        have h16 := f01 e52 e28.symm h29 h7
                        exact g3 e64 e12.symm e51.symm h31 h3 h16
                      · have h10 := f02 e36 e26.symm h29 h7
                        have h33 := f01 e45.symm e37.symm h13 h10
                        have h15 := f02 e48 e50 h29 h33
                        have h30 := f12 e49.symm e65.symm h15 h28
                        exact g3 e67.symm e33.symm e68 h30 h8 h33
                    · have h24 := f02 e11.symm e44.symm h2 h13
                      have h31 := f12 e62.symm e61.symm h24 h23
                      have h7 := f02 e29 e27 h31 h13
                      have h10 := f01 e36 e26.symm h29 h7
                      have h16 := f01 e52 e28.symm h29 h7
                      exact g3 e64 e12.symm e51.symm h31 h3 h16
              · have h24 := f02 e17.symm e11.symm h4 h2
                have h31 := f12 e62.symm e61.symm h24 h23
                have h21 := f02 e14.symm e10.symm h4 h2
                rcases t0 e29 h31 with h7 | h7
                · have h10 := f01 e36 e26.symm h29 h7
                  have h16 := f01 e52 e28.symm h29 h7
                  have h27 := f02 e64 e51.symm h31 h16
                  have h11 := f12 e40 e39 h27 h23
                  have h3 := f01 e13 e12 h29 h27
                  have h0 := f02 e2 e0 h11 h3
                  have h25 := f12 e3.symm e63 h0 h28
                  have h9 := f01 e35 e1.symm h29 h0
                  exact g3 e41 e30.symm e34.symm h25 h8 h9
                · have h13 := f12 e44 e27.symm h24 h7
                  have h10 := f02 e36 e26.symm h29 h7
                  have h33 := f01 e45.symm e37.symm h13 h10
                  have h32 := f12 e33.symm e68 h8 h33
                  have h30 := f02 e67 e65.symm h32 h28
                  exact g3 e48 e49 e50 h29 h30 h33
        · have h5 := f02 e18 e19 h20 h29
          have h21 := f02 e14.symm e59 h4 h29
          rcases t1 e24 h22 with h6 | h6
          · have h17 := f02 e22.symm e53 h6 h29
            have h34 := f02 e25.symm e66.symm h6 h29
            rcases t0 e21.symm h6 with h8 | h8
            · have h28 := f01 e58.symm e32.symm h20 h8
              have h30 := f12 e20.symm e65.symm h5 h28
              have h32 := f01 e67.symm e33.symm h30 h8
              have h19 := f02 e23.symm e56 h6 h32
              have h15 := f02 e49 e48 h30 h29
              have h33 := f12 e50.symm e68.symm h15 h32
              have h13 := f01 e45 e43 h33 h19
              have h24 := f02 e17.symm e44.symm h4 h13
              have h31 := f12 e62.symm e61.symm h24 h23
              have h7 := f02 e29 e27 h31 h13
              exact g3 e37 e26.symm e36 h33 h7 h29
            · have h12 := f12 e42 e30.symm h34 h8
              have h28 := f02 e58.symm e32.symm h20 h8
              have h25 := f01 e41.symm e63 h12 h28
              have h9 := f02 e34 e35 h12 h29
              have h0 := f12 e1 e3 h9 h25
              have h11 := f02 e2.symm e39 h0 h23
              exact g3 e5.symm e38.symm e55 h1 h11 h25
          · rcases t2 e21.symm h6 with h8 | h8
            · rcases t1 e10 h21 with h2 | h2
              · have h19 := f02 e9.symm e23.symm h2 h6
                have h32 := f01 e33.symm e56.symm h8 h19
                have h30 := f12 e20.symm e67 h5 h32
                have h15 := f02 e49 e48 h30 h29
                have h33 := f12 e50.symm e68.symm h15 h32
                have h13 := f01 e45 e43 h33 h19
                have h10 := f02 e37 e36 h33 h29
                have h7 := f12 e26 e27 h10 h13
                have h31 := f02 e29.symm e61.symm h7 h23
                exact g3 e11.symm e62 e44.symm h2 h31 h13
              · have h24 := f02 e17.symm e11.symm h4 h2
                have h31 := f12 e62.symm e61.symm h24 h23
                rcases t0 e29 h31 with h7 | h7
                · have h10 := f12 e26.symm e36 h7 h29
                  have h16 := f12 e28.symm e52 h7 h29
                  rcases t2 e39 h23 with h11 | h11
                  · rcases t0 e2 h11 with h0 | h0
                    · have h3 := f12 e0.symm e13 h0 h29
                      have h9 := f12 e1.symm e35 h0 h29
                      rcases t1 e3.symm h0 with h25 | h25
                      · rcases t1 e20.symm h5 with h30 | h30
                        · have h15 := f02 e49 e48 h30 h29
                          have h33 := f01 e37.symm e50.symm h10 h15
                          have h13 := f12 e27.symm e45 h7 h33
                          have h19 := f02 e43.symm e9.symm h13 h2
                          exact g3 e33.symm e56.symm e68 h8 h19 h33
                        · have h32 := f02 e33.symm e67.symm h8 h30
                          have h33 := f01 e37.symm e68.symm h10 h32
                          have h13 := f12 e27.symm e45 h7 h33
                          exact g3 e43.symm e56 e9.symm h13 h32 h2
                      · have h12 := f02 e30.symm e41 h8 h25
                        have h28 := f02 e32.symm e63.symm h8 h25
                        have h18 := f02 e5.symm e55 h1 h25
                        have h34 := f12 e42.symm e25.symm h12 h6
                        rcases t0 e33.symm h8 with h32 | h32
                        · have h33 := f01 e37.symm e68.symm h10 h32
                          have h13 := f12 e27.symm e45 h7 h33
                          exact g3 e43.symm e56 e9.symm h13 h32 h2
                        · have h33 := f02 e37.symm e68.symm h10 h32
                          have h15 := f12 e50 e48 h33 h29
                          exact g3 e49.symm e20.symm e67 h15 h5 h32
                    · rcases t0 e30.symm h8 with h12 | h12
                      · have h25 := f12 e41.symm e3.symm h12 h0
                        have h9 := f12 e34 e1.symm h12 h0
                        have h34 := f12 e42.symm e25.symm h12 h6
                        rcases t1 e20.symm h5 with h30 | h30
                        · have h15 := f02 e49 e48 h30 h29
                          have h33 := f01 e37.symm e50.symm h10 h15
                          have h13 := f12 e27.symm e45 h7 h33
                          have h19 := f02 e43.symm e9.symm h13 h2
                          exact g3 e33.symm e56.symm e68 h8 h19 h33
                        · have h32 := f02 e33.symm e67.symm h8 h30
                          have h33 := f01 e37.symm e68.symm h10 h32
                          have h13 := f12 e27.symm e45 h7 h33
                          exact g3 e43.symm e56 e9.symm h13 h32 h2
                      · rcases t1 e20.symm h5 with h30 | h30
                        · have h15 := f02 e49 e48 h30 h29
                          have h33 := f01 e37.symm e50.symm h10 h15
                          have h13 := f12 e27.symm e45 h7 h33
                          have h19 := f02 e43.symm e9.symm h13 h2
                          exact g3 e33.symm e56.symm e68 h8 h19 h33
                        · have h32 := f02 e33.symm e67.symm h8 h30
                          have h33 := f01 e37.symm e68.symm h10 h32
                          have h13 := f12 e27.symm e45 h7 h33
                          exact g3 e43.symm e56 e9.symm h13 h32 h2
                  · have h18 := f01 e5.symm e38.symm h1 h11
                    have h27 := f01 e51.symm e40.symm h16 h11
                    rcases t1 e2 h11 with h0 | h0
                    · have h25 := f02 e3.symm e55.symm h0 h18
                      have h12 := f01 e30.symm e41 h8 h25
                      have h28 := f01 e32.symm e63.symm h8 h25
                      have h30 := f12 e20.symm e65.symm h5 h28
                      have h15 := f02 e49 e48 h30 h29
                      have h33 := f01 e37.symm e50.symm h10 h15
                      have h13 := f12 e27.symm e45 h7 h33
                      have h19 := f02 e43.symm e9.symm h13 h2
                      exact g3 e33.symm e56.symm e68 h8 h19 h33
                    · rcases t0 e30.symm h8 with h12 | h12
                      · have h25 := f12 e41.symm e3.symm h12 h0
                        have h9 := f12 e34 e1.symm h12 h0
                        have h34 := f12 e42.symm e25.symm h12 h6
                        rcases t1 e20.symm h5 with h30 | h30
                        · have h15 := f02 e49 e48 h30 h29
                          have h33 := f01 e37.symm e50.symm h10 h15
                          have h13 := f12 e27.symm e45 h7 h33
                          have h19 := f02 e43.symm e9.symm h13 h2
                          exact g3 e33.symm e56.symm e68 h8 h19 h33
                        · have h32 := f02 e33.symm e67.symm h8 h30
                          have h33 := f01 e37.symm e68.symm h10 h32
                          have h13 := f12 e27.symm e45 h7 h33
                          exact g3 e43.symm e56 e9.symm h13 h32 h2
                      · rcases t1 e20.symm h5 with h30 | h30
                        · have h15 := f02 e49 e48 h30 h29
                          have h33 := f01 e37.symm e50.symm h10 h15
                          have h13 := f12 e27.symm e45 h7 h33
                          have h19 := f02 e43.symm e9.symm h13 h2
                          exact g3 e33.symm e56.symm e68 h8 h19 h33
                        · have h32 := f02 e33.symm e67.symm h8 h30
                          have h33 := f01 e37.symm e68.symm h10 h32
                          have h13 := f12 e27.symm e45 h7 h33
                          exact g3 e43.symm e56 e9.symm h13 h32 h2
                · have h13 := f12 e44 e27.symm h24 h7
                  have h19 := f02 e43.symm e9.symm h13 h2
                  have h32 := f01 e33.symm e56.symm h8 h19
                  have h30 := f12 e20.symm e67 h5 h32
                  have h33 := f02 e45.symm e68.symm h13 h32
                  exact g3 e49 e50 e48 h30 h33 h29
            · have h28 := f01 e58.symm e32.symm h20 h8
              have h30 := f12 e20.symm e65.symm h5 h28
              have h32 := f01 e67.symm e33.symm h30 h8
              have h15 := f02 e49 e48 h30 h29
              have h33 := f12 e50.symm e68.symm h15 h32
              have h10 := f02 e37 e36 h33 h29
              have h26 := f01 e57.symm e31.symm h20 h8
              rcases t1 e10 h21 with h2 | h2
              · have h19 := f02 e9.symm e23.symm h2 h6
                have h13 := f01 e45 e43 h33 h19
                have h7 := f12 e26 e27 h10 h13
                have h31 := f02 e29.symm e61.symm h7 h23
                exact g3 e11.symm e62 e44.symm h2 h31 h13
              · have h24 := f02 e17.symm e11.symm h4 h2
                have h13 := f01 e45 e44 h33 h24
                have h7 := f12 e26 e27 h10 h13
                exact g3 e29.symm e62.symm e61.symm h7 h24 h23
      · have h18 := f02 e5.symm e54 h1 h20
        have h11 := f12 e38 e39 h18 h23
        rcases t1 e47.symm h14 with h29 | h29
        · have h5 := f02 e19 e18 h29 h20
          rcases t1 e24 h22 with h6 | h6
          · rcases t0 e21.symm h6 with h8 | h8
            · have h28 := f12 e32.symm e58.symm h8 h20
              have h25 := f01 e63 e55.symm h28 h18
              have h0 := f02 e2 e3 h11 h25
              have h12 := f12 e30.symm e41 h8 h25
              have h30 := f01 e65.symm e20.symm h28 h5
              have h32 := f12 e33.symm e67.symm h8 h30
              have h3 := f01 e13 e0.symm h29 h0
              have h27 := f02 e40.symm e12.symm h11 h3
              have h31 := f12 e64.symm e61.symm h27 h23
              have h15 := f02 e48 e49 h29 h30
              have h33 := f01 e68.symm e50.symm h32 h15
              have h10 := f02 e36 e37 h29 h33
              have h7 := f01 e29 e26 h31 h10
              exact g3 e52 e51 e28.symm h29 h27 h7
            · rcases t0 e2 h11 with h0 | h0
              · have h3 := f01 e13 e0.symm h29 h0
                have h27 := f02 e40.symm e12.symm h11 h3
                have h31 := f12 e64.symm e61.symm h27 h23
                have h9 := f01 e35 e1.symm h29 h0
                have h16 := f01 e52 e51 h29 h27
                have h7 := f02 e29 e28 h31 h16
                have h10 := f01 e36 e26.symm h29 h7
                rcases t1 e27.symm h7 with h13 | h13
                · have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f12 e68 e33.symm h33 h8
                  have h30 := f01 e67 e20.symm h32 h5
                  exact g3 e48 e50 e49 h29 h33 h30
                · have h19 := f02 e23.symm e43.symm h6 h13
                  have h32 := f12 e56.symm e33.symm h19 h8
                  have h30 := f01 e67 e20.symm h32 h5
                  have h15 := f02 e48 e49 h29 h30
                  exact g3 e68.symm e50.symm e37.symm h32 h15 h10
              · have h25 := f12 e55.symm e3.symm h18 h0
                have h12 := f02 e41 e30.symm h25 h8
                exact g3 e35 e34 e1.symm h29 h12 h0
          · have h17 := f02 e53 e22.symm h29 h6
            have h34 := f02 e66.symm e25.symm h29 h6
            rcases t2 e21.symm h6 with h8 | h8
            · have h12 := f01 e30.symm e42 h8 h34
              have h25 := f12 e55.symm e41.symm h18 h12
              have h9 := f02 e35 e34 h29 h12
              have h0 := f01 e2 e1 h11 h9
              have h3 := f02 e13 e0.symm h29 h0
              have h27 := f01 e40.symm e12.symm h11 h3
              have h16 := f02 e52 e51 h29 h27
              have h28 := f02 e32.symm e58.symm h8 h20
              have h26 := f02 e31.symm e57.symm h8 h20
              rcases t1 e8 h17 with h2 | h2
              · have h19 := f02 e9.symm e23.symm h2 h6
                have h32 := f01 e33.symm e56.symm h8 h19
                have h30 := f12 e20.symm e67 h5 h32
                rcases t1 e28 h16 with h7 | h7
                · have h13 := f01 e27.symm e43 h7 h19
                  have h24 := f02 e11.symm e44.symm h2 h13
                  exact g3 e29.symm e62.symm e61.symm h7 h24 h23
                · have h13 := f12 e43 e27.symm h19 h7
                  have h33 := f02 e45.symm e68.symm h13 h32
                  exact g3 e36 e37 e26.symm h29 h33 h7
              · have h24 := f02 e17.symm e11.symm h4 h2
                have h31 := f12 e62.symm e61.symm h24 h23
                have h7 := f01 e29 e28 h31 h16
                have h13 := f12 e44 e27.symm h24 h7
                have h10 := f02 e36 e26.symm h29 h7
                have h33 := f01 e45.symm e37.symm h13 h10
                have h32 := f02 e33.symm e68 h8 h33
                exact g3 e43.symm e56 e9.symm h13 h32 h2
            · have h28 := f12 e32.symm e58.symm h8 h20
              have h25 := f01 e63 e55.symm h28 h18
              have h0 := f02 e2 e3 h11 h25
              have h30 := f01 e65.symm e20.symm h28 h5
              have h32 := f12 e33.symm e67.symm h8 h30
              have h19 := f02 e56 e23.symm h32 h6
              have h3 := f01 e13 e0.symm h29 h0
              have h27 := f02 e40.symm e12.symm h11 h3
              have h31 := f12 e64.symm e61.symm h27 h23
              have h9 := f01 e35 e1.symm h29 h0
              have h15 := f02 e48 e49 h29 h30
              have h33 := f01 e68.symm e50.symm h32 h15
              have h13 := f12 e43 e45 h19 h33
              have h10 := f02 e36 e37 h29 h33
              have h7 := f01 e27 e26 h13 h10
              exact g3 e52 e51 e28.symm h29 h27 h7
        · have h21 := f02 e14.symm e59 h4 h29
          rcases t1 e24 h22 with h6 | h6
          · have h17 := f02 e22.symm e53 h6 h29
            have h34 := f02 e25.symm e66.symm h6 h29
            rcases t0 e21.symm h6 with h8 | h8
            · have h28 := f12 e32.symm e58.symm h8 h20
              have h25 := f01 e63 e55.symm h28 h18
              have h0 := f02 e2 e3 h11 h25
              have h3 := f12 e0.symm e13 h0 h29
              have h9 := f12 e1.symm e35 h0 h29
              exact g3 e34.symm e30.symm e41 h9 h8 h25
            · have h12 := f12 e42 e30.symm h34 h8
              have h25 := f01 e41.symm e55.symm h12 h18
              have h0 := f02 e2 e3 h11 h25
              exact g3 e34 e1.symm e35 h12 h0 h29
          · rcases t2 e21.symm h6 with h8 | h8
            · have h28 := f02 e32.symm e58.symm h8 h20
              have h26 := f02 e31.symm e57.symm h8 h20
              rcases t0 e2 h11 with h0 | h0
              · have h3 := f12 e0.symm e13 h0 h29
                have h9 := f12 e1.symm e35 h0 h29
                rcases t1 e10 h21 with h2 | h2
                · have h19 := f02 e9.symm e23.symm h2 h6
                  have h32 := f01 e33.symm e56.symm h8 h19
                  have h30 := f12 e65.symm e67 h28 h32
                  have h15 := f02 e49 e48 h30 h29
                  have h33 := f12 e50.symm e68.symm h15 h32
                  have h13 := f01 e45 e43 h33 h19
                  have h10 := f02 e37 e36 h33 h29
                  have h7 := f12 e26 e27 h10 h13
                  have h31 := f02 e29.symm e61.symm h7 h23
                  exact g3 e11.symm e62 e44.symm h2 h31 h13
                · have h24 := f02 e17.symm e11.symm h4 h2
                  have h31 := f12 e62.symm e61.symm h24 h23
                  rcases t0 e29 h31 with h7 | h7
                  · have h10 := f12 e26.symm e36 h7 h29
                    have h16 := f12 e28.symm e52 h7 h29
                    rcases t1 e65.symm h28 with h30 | h30
                    · have h15 := f02 e49 e48 h30 h29
                      have h33 := f01 e37.symm e50.symm h10 h15
                      have h13 := f12 e27.symm e45 h7 h33
                      have h19 := f02 e43.symm e9.symm h13 h2
                      exact g3 e33.symm e56.symm e68 h8 h19 h33
                    · have h32 := f02 e33.symm e67.symm h8 h30
                      have h33 := f01 e37.symm e68.symm h10 h32
                      have h13 := f12 e27.symm e45 h7 h33
                      exact g3 e43.symm e56 e9.symm h13 h32 h2
                  · have h13 := f12 e44 e27.symm h24 h7
                    have h19 := f02 e43.symm e9.symm h13 h2
                    have h32 := f01 e33.symm e56.symm h8 h19
                    have h30 := f12 e65.symm e67 h28 h32
                    have h33 := f02 e45.symm e68.symm h13 h32
                    exact g3 e49 e50 e48 h30 h33 h29
              · have h25 := f12 e55.symm e3.symm h18 h0
                rcases t1 e10 h21 with h2 | h2
                · have h19 := f02 e9.symm e23.symm h2 h6
                  have h32 := f01 e33.symm e56.symm h8 h19
                  have h30 := f12 e65.symm e67 h28 h32
                  have h15 := f02 e49 e48 h30 h29
                  have h33 := f12 e50.symm e68.symm h15 h32
                  have h13 := f01 e45 e43 h33 h19
                  have h10 := f02 e37 e36 h33 h29
                  have h7 := f12 e26 e27 h10 h13
                  have h31 := f02 e29.symm e61.symm h7 h23
                  exact g3 e11.symm e62 e44.symm h2 h31 h13
                · have h24 := f02 e17.symm e11.symm h4 h2
                  have h31 := f12 e62.symm e61.symm h24 h23
                  rcases t0 e29 h31 with h7 | h7
                  · have h10 := f12 e26.symm e36 h7 h29
                    have h16 := f12 e28.symm e52 h7 h29
                    rcases t1 e65.symm h28 with h30 | h30
                    · have h15 := f02 e49 e48 h30 h29
                      have h33 := f01 e37.symm e50.symm h10 h15
                      have h13 := f12 e27.symm e45 h7 h33
                      have h19 := f02 e43.symm e9.symm h13 h2
                      exact g3 e33.symm e56.symm e68 h8 h19 h33
                    · have h32 := f02 e33.symm e67.symm h8 h30
                      have h33 := f01 e37.symm e68.symm h10 h32
                      have h13 := f12 e27.symm e45 h7 h33
                      exact g3 e43.symm e56 e9.symm h13 h32 h2
                  · have h13 := f12 e44 e27.symm h24 h7
                    have h19 := f02 e43.symm e9.symm h13 h2
                    have h32 := f01 e33.symm e56.symm h8 h19
                    have h30 := f12 e65.symm e67 h28 h32
                    have h33 := f02 e45.symm e68.symm h13 h32
                    exact g3 e49 e50 e48 h30 h33 h29
            · have h28 := f12 e32.symm e58.symm h8 h20
              have h25 := f01 e63 e55.symm h28 h18
              have h0 := f02 e2 e3 h11 h25
              have h12 := f12 e30.symm e41 h8 h25
              exact g3 e34 e1.symm e35 h12 h0 h29
    · have h29 := f12 e47.symm e60.symm h14 h22
      rcases t2 e39 h23 with h11 | h11
      · rcases t2 e24 h22 with h6 | h6
        · rcases t0 e21.symm h6 with h8 | h8
          · rcases t1 e46.symm h14 with h20 | h20
            · have h28 := f01 e58.symm e32.symm h20 h8
              have h26 := f01 e57.symm e31.symm h20 h8
              rcases t0 e2 h11 with h0 | h0
              · have h25 := f12 e3.symm e63 h0 h28
                have h12 := f01 e41 e30.symm h25 h8
                exact g3 e35 e1.symm e34 h29 h0 h12
              · have h3 := f02 e13 e0.symm h29 h0
                have h27 := f01 e40.symm e12.symm h11 h3
                have h9 := f02 e35 e1.symm h29 h0
                have h16 := f02 e52 e51 h29 h27
                rcases t1 e28 h16 with h7 | h7
                · have h31 := f02 e29.symm e61.symm h7 h23
                  rcases t0 e27.symm h7 with h13 | h13
                  · have h19 := f01 e23.symm e43.symm h6 h13
                    have h32 := f12 e33.symm e56.symm h8 h19
                    have h30 := f02 e67 e65.symm h32 h28
                    have h33 := f01 e68.symm e45.symm h32 h13
                    exact g3 e48 e49 e50 h29 h30 h33
                  · have h19 := f02 e23.symm e43.symm h6 h13
                    have h24 := f12 e62 e44.symm h31 h13
                    have h2 := f01 e11 e9 h24 h19
                    have h4 := f02 e17 e15 h24 h22
                    exact g3 e59 e14.symm e10.symm h29 h4 h2
                · have h10 := f02 e36 e26.symm h29 h7
                  rcases t2 e27.symm h7 with h13 | h13
                  · have h33 := f01 e45.symm e37.symm h13 h10
                    have h32 := f12 e33.symm e68 h8 h33
                    have h30 := f02 e67 e65.symm h32 h28
                    exact g3 e48 e49 e50 h29 h30 h33
                  · have h19 := f01 e23.symm e43.symm h6 h13
                    have h32 := f12 e33.symm e56.symm h8 h19
                    have h30 := f02 e67 e65.symm h32 h28
                    have h15 := f01 e48 e49 h29 h30
                    exact g3 e68.symm e37.symm e50.symm h32 h10 h15
            · have h28 := f12 e32.symm e58.symm h8 h20
              have h5 := f02 e19 e18 h29 h20
              have h30 := f01 e65.symm e20.symm h28 h5
              have h32 := f12 e33.symm e67.symm h8 h30
              have h15 := f02 e48 e49 h29 h30
              have h33 := f01 e68.symm e50.symm h32 h15
              have h10 := f02 e36 e37 h29 h33
              have h18 := f02 e5.symm e54 h1 h20
              have h25 := f01 e63 e55.symm h28 h18
              have h0 := f02 e2 e3 h11 h25
              have h12 := f12 e30.symm e41 h8 h25
              have h3 := f01 e13 e0.symm h29 h0
              have h27 := f02 e40.symm e12.symm h11 h3
              have h31 := f12 e64.symm e61.symm h27 h23
              have h7 := f01 e29 e26 h31 h10
              exact g3 e52 e51 e28.symm h29 h27 h7
          · rcases t1 e46.symm h14 with h20 | h20
            · have h28 := f02 e58.symm e32.symm h20 h8
              have h26 := f02 e57.symm e31.symm h20 h8
              rcases t0 e2 h11 with h0 | h0
              · have h3 := f01 e13 e0.symm h29 h0
                have h27 := f02 e40.symm e12.symm h11 h3
                have h31 := f12 e64.symm e61.symm h27 h23
                have h9 := f01 e35 e1.symm h29 h0
                have h16 := f01 e52 e51 h29 h27
                have h7 := f02 e29 e28 h31 h16
                have h10 := f01 e36 e26.symm h29 h7
                rcases t1 e27.symm h7 with h13 | h13
                · have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f12 e68 e33.symm h33 h8
                  have h30 := f01 e67 e65.symm h32 h28
                  exact g3 e48 e50 e49 h29 h33 h30
                · have h19 := f02 e23.symm e43.symm h6 h13
                  have h24 := f02 e62 e44.symm h31 h13
                  have h32 := f12 e56.symm e33.symm h19 h8
                  have h30 := f01 e67 e65.symm h32 h28
                  have h4 := f12 e17 e15 h24 h22
                  have h15 := f02 e48 e49 h29 h30
                  exact g3 e68.symm e50.symm e37.symm h32 h15 h10
              · have h25 := f12 e63 e3.symm h28 h0
                have h12 := f02 e41 e30.symm h25 h8
                exact g3 e35 e34 e1.symm h29 h12 h0
            · have h5 := f02 e19 e18 h29 h20
              have h18 := f02 e5.symm e54 h1 h20
              rcases t0 e2 h11 with h0 | h0
              · have h3 := f01 e13 e0.symm h29 h0
                have h27 := f02 e40.symm e12.symm h11 h3
                have h31 := f12 e64.symm e61.symm h27 h23
                have h9 := f01 e35 e1.symm h29 h0
                have h16 := f01 e52 e51 h29 h27
                have h7 := f02 e29 e28 h31 h16
                have h10 := f01 e36 e26.symm h29 h7
                rcases t1 e27.symm h7 with h13 | h13
                · have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f12 e68 e33.symm h33 h8
                  have h30 := f01 e67 e20.symm h32 h5
                  exact g3 e48 e50 e49 h29 h33 h30
                · have h19 := f02 e23.symm e43.symm h6 h13
                  have h24 := f02 e62 e44.symm h31 h13
                  have h32 := f12 e56.symm e33.symm h19 h8
                  have h30 := f01 e67 e20.symm h32 h5
                  have h4 := f12 e17 e15 h24 h22
                  have h15 := f02 e48 e49 h29 h30
                  exact g3 e68.symm e50.symm e37.symm h32 h15 h10
              · have h25 := f12 e55.symm e3.symm h18 h0
                have h12 := f02 e41 e30.symm h25 h8
                exact g3 e35 e34 e1.symm h29 h12 h0
        · have h17 := f01 e53 e22.symm h29 h6
          have h34 := f01 e66.symm e25.symm h29 h6
          rcases t1 e21.symm h6 with h8 | h8
          · have h12 := f02 e30.symm e42 h8 h34
            have h9 := f01 e35 e34 h29 h12
            have h0 := f02 e2 e1 h11 h9
            have h3 := f01 e13 e0.symm h29 h0
            have h27 := f02 e40.symm e12.symm h11 h3
            have h31 := f12 e64.symm e61.symm h27 h23
            have h16 := f01 e52 e51 h29 h27
            have h7 := f02 e29 e28 h31 h16
            have h10 := f01 e36 e26.symm h29 h7
            rcases t1 e46.symm h14 with h20 | h20
            · rcases t2 e8 h17 with h2 | h2
              · have h19 := f01 e9.symm e23.symm h2 h6
                have h13 := f12 e27.symm e43 h7 h19
                have h32 := f02 e33.symm e56.symm h8 h19
                exact g3 e45.symm e68.symm e37.symm h13 h32 h10
              · have h24 := f01 e62 e11.symm h31 h2
                have h13 := f12 e27.symm e44 h7 h24
                have h33 := f02 e45.symm e37.symm h13 h10
                have h32 := f01 e33.symm e68 h8 h33
                exact g3 e43.symm e9.symm e56 h13 h2 h32
            · have h28 := f02 e32.symm e58.symm h8 h20
              have h5 := f02 e19 e18 h29 h20
              have h18 := f02 e5.symm e54 h1 h20
              have h26 := f02 e31.symm e57.symm h8 h20
              rcases t2 e8 h17 with h2 | h2
              · have h19 := f01 e9.symm e23.symm h2 h6
                have h13 := f12 e27.symm e43 h7 h19
                have h32 := f02 e33.symm e56.symm h8 h19
                exact g3 e45.symm e68.symm e37.symm h13 h32 h10
              · have h24 := f01 e62 e11.symm h31 h2
                have h13 := f12 e27.symm e44 h7 h24
                have h33 := f02 e45.symm e37.symm h13 h10
                have h32 := f01 e33.symm e68 h8 h33
                exact g3 e43.symm e9.symm e56 h13 h2 h32
          · rcases t1 e46.symm h14 with h20 | h20
            · have h28 := f02 e58.symm e32.symm h20 h8
              have h26 := f02 e57.symm e31.symm h20 h8
              rcases t0 e2 h11 with h0 | h0
              · have h3 := f01 e13 e0.symm h29 h0
                have h27 := f02 e40.symm e12.symm h11 h3
                have h31 := f12 e64.symm e61.symm h27 h23
                have h9 := f01 e35 e1.symm h29 h0
                have h16 := f01 e52 e51 h29 h27
                have h7 := f02 e29 e28 h31 h16
                have h10 := f01 e36 e26.symm h29 h7
                rcases t2 e8 h17 with h2 | h2
                · have h19 := f01 e9.symm e23.symm h2 h6
                  have h13 := f12 e27.symm e43 h7 h19
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h15 := f01 e48 e50 h29 h33
                  have h30 := f12 e65.symm e49.symm h28 h15
                  exact g3 e67.symm e68 e33.symm h30 h33 h8
                · have h24 := f01 e62 e11.symm h31 h2
                  have h13 := f12 e27.symm e44 h7 h24
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f12 e68 e33.symm h33 h8
                  have h30 := f01 e67 e65.symm h32 h28
                  exact g3 e48 e50 e49 h29 h33 h30
              · have h25 := f12 e63 e3.symm h28 h0
                have h3 := f02 e13 e0.symm h29 h0
                have h27 := f01 e40.symm e12.symm h11 h3
                have h9 := f02 e35 e1.symm h29 h0
                exact g3 e41 e34.symm e30.symm h25 h9 h8
            · have h5 := f02 e19 e18 h29 h20
              have h18 := f02 e5.symm e54 h1 h20
              rcases t0 e2 h11 with h0 | h0
              · have h3 := f01 e13 e0.symm h29 h0
                have h27 := f02 e40.symm e12.symm h11 h3
                have h31 := f12 e64.symm e61.symm h27 h23
                have h9 := f01 e35 e1.symm h29 h0
                have h16 := f01 e52 e51 h29 h27
                have h7 := f02 e29 e28 h31 h16
                have h10 := f01 e36 e26.symm h29 h7
                rcases t2 e8 h17 with h2 | h2
                · have h19 := f01 e9.symm e23.symm h2 h6
                  have h13 := f12 e27.symm e43 h7 h19
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h15 := f01 e48 e50 h29 h33
                  have h30 := f12 e20.symm e49.symm h5 h15
                  exact g3 e67.symm e68 e33.symm h30 h33 h8
                · have h24 := f01 e62 e11.symm h31 h2
                  have h13 := f12 e27.symm e44 h7 h24
                  have h33 := f02 e45.symm e37.symm h13 h10
                  have h32 := f12 e68 e33.symm h33 h8
                  have h30 := f01 e67 e20.symm h32 h5
                  exact g3 e48 e50 e49 h29 h33 h30
              · have h25 := f12 e55.symm e3.symm h18 h0
                have h3 := f02 e13 e0.symm h29 h0
                have h27 := f01 e40.symm e12.symm h11 h3
                have h9 := f02 e35 e1.symm h29 h0
                exact g3 e41 e34.symm e30.symm h25 h9 h8
      · have h18 := f01 e5.symm e38.symm h1 h11
        have h20 := f12 e46.symm e54.symm h14 h18
        rcases t2 e24 h22 with h6 | h6
        · rcases t0 e21.symm h6 with h8 | h8
          · have h28 := f01 e58.symm e32.symm h20 h8
            have h26 := f01 e57.symm e31.symm h20 h8
            rcases t1 e2 h11 with h0 | h0
            · have h25 := f02 e3.symm e55.symm h0 h18
              rcases t0 e23.symm h6 with h19 | h19
              · rcases t1 e9 h19 with h2 | h2
                · rcases t1 e43 h19 with h13 | h13
                  · rcases t0 e27 h13 with h7 | h7
                    · have h31 := f12 e29.symm e61.symm h7 h23
                      have h27 := f01 e64 e40.symm h31 h11
                      exact g3 e52 e28.symm e51 h29 h7 h27
                    · have h10 := f02 e36 e26.symm h29 h7
                      have h33 := f01 e45.symm e37.symm h13 h10
                      have h15 := f02 e48 e50 h29 h33
                      have h30 := f12 e49.symm e65.symm h15 h28
                      exact g3 e67.symm e33.symm e68 h30 h8 h33
                  · have h24 := f02 e11.symm e44.symm h2 h13
                    have h31 := f12 e62.symm e61.symm h24 h23
                    have h7 := f02 e29 e27 h31 h13
                    have h27 := f01 e64 e40.symm h31 h11
                    exact g3 e52 e28.symm e51 h29 h7 h27
                · have h21 := f02 e59 e10.symm h29 h2
                  have h4 := f12 e14 e15 h21 h22
                  have h24 := f02 e17.symm e11.symm h4 h2
                  have h31 := f12 e62.symm e61.symm h24 h23
                  have h27 := f01 e64 e40.symm h31 h11
                  have h16 := f02 e52 e51 h29 h27
                  have h7 := f01 e29 e28 h31 h16
                  have h10 := f02 e36 e26.symm h29 h7
                  have h13 := f12 e43 e27.symm h19 h7
                  have h33 := f01 e45.symm e37.symm h13 h10
                  have h15 := f02 e48 e50 h29 h33
                  have h30 := f12 e49.symm e65.symm h15 h28
                  exact g3 e67.symm e33.symm e68 h30 h8 h33
              · have h32 := f12 e33.symm e56.symm h8 h19
                have h30 := f02 e67 e65.symm h32 h28
                have h15 := f01 e48 e49 h29 h30
                have h33 := f02 e68.symm e50.symm h32 h15
                have h13 := f12 e45 e43 h33 h19
                have h10 := f01 e36 e37 h29 h33
                have h7 := f02 e27 e26 h13 h10
                have h31 := f12 e29.symm e61.symm h7 h23
                have h27 := f01 e64 e40.symm h31 h11
                exact g3 e52 e28.symm e51 h29 h7 h27
            · have h3 := f02 e13 e0.symm h29 h0
              have h9 := f02 e35 e1.symm h29 h0
              rcases t0 e23.symm h6 with h19 | h19
              · rcases t1 e9 h19 with h2 | h2
                · rcases t1 e43 h19 with h13 | h13
                  · rcases t0 e27 h13 with h7 | h7
                    · have h31 := f12 e29.symm e61.symm h7 h23
                      have h10 := f01 e36 e26.symm h29 h7
                      have h33 := f02 e45.symm e37.symm h13 h10
                      have h15 := f01 e48 e50 h29 h33
                      have h16 := f01 e52 e28.symm h29 h7
                      exact g3 e64 e12.symm e51.symm h31 h3 h16
                    · have h10 := f02 e36 e26.symm h29 h7
                      have h33 := f01 e45.symm e37.symm h13 h10
                      have h15 := f02 e48 e50 h29 h33
                      have h30 := f12 e49.symm e65.symm h15 h28
                      exact g3 e67.symm e33.symm e68 h30 h8 h33
                  · have h24 := f02 e11.symm e44.symm h2 h13
                    have h31 := f12 e62.symm e61.symm h24 h23
                    have h7 := f02 e29 e27 h31 h13
                    have h4 := f12 e17 e15 h24 h22
                    have h10 := f01 e36 e26.symm h29 h7
                    have h16 := f01 e52 e28.symm h29 h7
                    exact g3 e64 e12.symm e51.symm h31 h3 h16
                · have h21 := f02 e59 e10.symm h29 h2
                  have h4 := f12 e14 e15 h21 h22
                  have h24 := f02 e17.symm e11.symm h4 h2
                  have h31 := f12 e62.symm e61.symm h24 h23
                  have h27 := f01 e64 e12.symm h31 h3
                  have h16 := f02 e52 e51 h29 h27
                  have h7 := f01 e29 e28 h31 h16
                  have h10 := f02 e36 e26.symm h29 h7
                  have h13 := f12 e43 e27.symm h19 h7
                  have h33 := f01 e45.symm e37.symm h13 h10
                  have h15 := f02 e48 e50 h29 h33
                  have h30 := f12 e49.symm e65.symm h15 h28
                  exact g3 e67.symm e33.symm e68 h30 h8 h33
              · have h32 := f12 e33.symm e56.symm h8 h19
                have h30 := f02 e67 e65.symm h32 h28
                have h15 := f01 e48 e49 h29 h30
                have h33 := f02 e68.symm e50.symm h32 h15
                have h13 := f12 e45 e43 h33 h19
                have h10 := f01 e36 e37 h29 h33
                have h7 := f02 e27 e26 h13 h10
                have h31 := f12 e29.symm e61.symm h7 h23
                have h16 := f01 e52 e28.symm h29 h7
                exact g3 e64 e12.symm e51.symm h31 h3 h16
          · have h28 := f02 e58.symm e32.symm h20 h8
            have h25 := f12 e63 e55.symm h28 h18
            have h0 := f01 e3 e2 h25 h11
            have h12 := f02 e41 e30.symm h25 h8
            exact g3 e35 e34 e1.symm h29 h12 h0
        · have h17 := f01 e53 e22.symm h29 h6
          have h34 := f01 e66.symm e25.symm h29 h6
          rcases t1 e21.symm h6 with h8 | h8
          · have h12 := f02 e30.symm e42 h8 h34
            have h25 := f12 e41.symm e55.symm h12 h18
            have h0 := f01 e3 e2 h25 h11
            exact g3 e35 e34 e1.symm h29 h12 h0
          · have h28 := f02 e58.symm e32.symm h20 h8
            have h25 := f12 e63 e55.symm h28 h18
            have h0 := f01 e3 e2 h25 h11
            have h3 := f02 e13 e0.symm h29 h0
            have h9 := f02 e35 e1.symm h29 h0
            exact g3 e41 e34.symm e30.symm h25 h9 h8

end PEqualNP.Outside.L_lib_27424_aux

open PEqualNP.Outside.L_lib_27424_aux in
theorem PEqualNP.Outside.L_lib_27424 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 9), (0, 11), (0, 25), (1, 14), (1, 18), (1, 22), (1, 23), (2, 17), (2, 19), (2, 21), (2, 24), (3, 27), (3, 29), (4, 21), (4, 22), (4, 23), (4, 24), (5, 20), (5, 29), (5, 30), (6, 8), (6, 17), (6, 19), (6, 22), (6, 34), (7, 10), (7, 13), (7, 16), (7, 31), (8, 12), (8, 26), (8, 28), (8, 32), (9, 12), (9, 29), (10, 29), (10, 33), (11, 18), (11, 23), (11, 27), (12, 25), (12, 34), (13, 19), (13, 24), (13, 33), (14, 20), (14, 29), (15, 29), (15, 30), (15, 33), (16, 27), (16, 29), (17, 29), (18, 20), (18, 25), (19, 32), (20, 26), (20, 28), (21, 29), (22, 29), (23, 31), (24, 31), (25, 28), (27, 31), (28, 30), (29, 34), (30, 32), (32, 33)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, hc⟩
  subst hE
  have hne : col 1 ≠ col 14 := hc (1, 14) (by simp)
  exact core (fun n => sg (col 1) (col 14) (col n))
    (fun e he h => hc e he (sg_inj _ _ hne _ _ h))
    (sg_x _ _) (sg_y _ _ hne)

