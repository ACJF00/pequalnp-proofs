import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27459_aux

theorem f3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

theorem force01 {x a b : Fin 3} (ha : a = 0) (hb : b = 1) (h1 : x ≠ a) (h2 : x ≠ b) : x = 2 := by
  subst ha hb; revert x; decide

theorem force02 {x a b : Fin 3} (ha : a = 0) (hb : b = 2) (h1 : x ≠ a) (h2 : x ≠ b) : x = 1 := by
  subst ha hb; revert x; decide

theorem force10 {x a b : Fin 3} (ha : a = 1) (hb : b = 0) (h1 : x ≠ a) (h2 : x ≠ b) : x = 2 := by
  subst ha hb; revert x; decide

theorem force12 {x a b : Fin 3} (ha : a = 1) (hb : b = 2) (h1 : x ≠ a) (h2 : x ≠ b) : x = 0 := by
  subst ha hb; revert x; decide

theorem force20 {x a b : Fin 3} (ha : a = 2) (hb : b = 0) (h1 : x ≠ a) (h2 : x ≠ b) : x = 1 := by
  subst ha hb; revert x; decide

theorem force21 {x a b : Fin 3} (ha : a = 2) (hb : b = 1) (h1 : x ≠ a) (h2 : x ≠ b) : x = 0 := by
  subst ha hb; revert x; decide

def sf (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sp : ∀ x y : Fin 3, x ≠ y →
    sf x y x = 0 ∧ sf x y y = 1 ∧ ∀ a b, sf x y a = sf x y b → a = b := by
  unfold sf; decide

theorem main (col : ℕ → Fin 3) (h13 : col 13 = 0) (h14 : col 14 = 1)
    (e0 : col 0 ≠ col 19)
    (e1 : col 0 ≠ col 24)
    (e2 : col 0 ≠ col 28)
    (e3 : col 0 ≠ col 36)
    (e4 : col 1 ≠ col 15)
    (e5 : col 1 ≠ col 17)
    (e6 : col 1 ≠ col 21)
    (e7 : col 1 ≠ col 34)
    (e8 : col 2 ≠ col 10)
    (e9 : col 2 ≠ col 17)
    (e10 : col 2 ≠ col 34)
    (e11 : col 2 ≠ col 35)
    (e12 : col 3 ≠ col 4)
    (e13 : col 3 ≠ col 9)
    (e14 : col 3 ≠ col 19)
    (e15 : col 4 ≠ col 6)
    (e16 : col 4 ≠ col 16)
    (e17 : col 4 ≠ col 22)
    (e18 : col 4 ≠ col 23)
    (e19 : col 4 ≠ col 27)
    (e20 : col 4 ≠ col 28)
    (e21 : col 4 ≠ col 32)
    (e22 : col 4 ≠ col 35)
    (e23 : col 4 ≠ col 36)
    (e24 : col 4 ≠ col 37)
    (e25 : col 5 ≠ col 10)
    (e26 : col 5 ≠ col 12)
    (e27 : col 5 ≠ col 18)
    (e28 : col 5 ≠ col 25)
    (e29 : col 5 ≠ col 35)
    (e30 : col 6 ≠ col 31)
    (e31 : col 6 ≠ col 33)
    (e32 : col 7 ≠ col 10)
    (e33 : col 7 ≠ col 17)
    (e34 : col 7 ≠ col 18)
    (e35 : col 7 ≠ col 30)
    (e36 : col 8 ≠ col 14)
    (e37 : col 8 ≠ col 17)
    (e38 : col 8 ≠ col 21)
    (e39 : col 8 ≠ col 30)
    (e40 : col 9 ≠ col 13)
    (e41 : col 9 ≠ col 20)
    (e42 : col 9 ≠ col 22)
    (e43 : col 11 ≠ col 13)
    (e44 : col 11 ≠ col 22)
    (e45 : col 11 ≠ col 23)
    (e46 : col 11 ≠ col 31)
    (e47 : col 12 ≠ col 14)
    (e48 : col 12 ≠ col 21)
    (e49 : col 13 ≠ col 14)
    (e50 : col 13 ≠ col 16)
    (e51 : col 14 ≠ col 34)
    (e52 : col 15 ≠ col 18)
    (e53 : col 15 ≠ col 25)
    (e54 : col 15 ≠ col 30)
    (e55 : col 16 ≠ col 20)
    (e56 : col 19 ≠ col 20)
    (e57 : col 19 ≠ col 27)
    (e58 : col 20 ≠ col 28)
    (e59 : col 21 ≠ col 25)
    (e60 : col 23 ≠ col 26)
    (e61 : col 24 ≠ col 27)
    (e62 : col 24 ≠ col 29)
    (e63 : col 24 ≠ col 32)
    (e64 : col 26 ≠ col 31)
    (e65 : col 26 ≠ col 33)
    (e66 : col 26 ≠ col 37)
    (e67 : col 29 ≠ col 33)
    (e68 : col 29 ≠ col 36)
    (e69 : col 29 ≠ col 37)
    (e70 : col 30 ≠ col 34)
    (e71 : col 31 ≠ col 35)
    (e72 : col 32 ≠ col 33)
    : False := by
  rcases f3 (col 8) with h8 | h8 | h8
  · -- col 8 = 0
    rcases f3 (col 12) with h12 | h12 | h12
    · -- col 12 = 0
      rcases f3 (col 30) with h30 | h30 | h30
      · exact (Ne.symm e39) (h30.trans h8.symm)
      · -- col 30 = 1
        rcases f3 (col 7) with h7 | h7 | h7
        · -- col 7 = 0
          rcases f3 (col 5) with h5 | h5 | h5
          · exact e26 (h5.trans h12.symm)
          · -- col 5 = 1
            have h10 : col 10 = 2 := force01 h7 h5 (Ne.symm e32) (Ne.symm e25)
            have h18 : col 18 = 2 := force01 h7 h5 (Ne.symm e34) (Ne.symm e27)
            have h15 : col 15 = 0 := force12 h30 h18 e54 e52
            have h25 : col 25 = 2 := force01 h15 h5 (Ne.symm e53) (Ne.symm e28)
            have h21 : col 21 = 1 := force02 h8 h25 (Ne.symm e38) e59
            have h1 : col 1 = 2 := force01 h15 h21 e4 e6
            have h17 : col 17 = 1 := force02 h7 h1 (Ne.symm e33) (Ne.symm e5)
            have h34 : col 34 = 0 := force12 h14 h1 (Ne.symm e51) (Ne.symm e7)
            have h2 : col 2 = 2 := force01 h34 h17 e10 e9
            exact e8 (h2.trans h10.symm)
          · -- col 5 = 2
            have h10 : col 10 = 1 := force02 h7 h5 (Ne.symm e32) (Ne.symm e25)
            have h18 : col 18 = 1 := force02 h7 h5 (Ne.symm e34) (Ne.symm e27)
            rcases f3 (col 2) with h2 | h2 | h2
            · -- col 2 = 0
              have h34 : col 34 = 2 := force01 h2 h14 (Ne.symm e10) (Ne.symm e51)
              have h35 : col 35 = 1 := force02 h2 h5 (Ne.symm e11) (Ne.symm e29)
              rcases f3 (col 15) with h15 | h15 | h15
              · -- col 15 = 0
                have h1 : col 1 = 1 := force02 h15 h34 e4 e7
                have h17 : col 17 = 2 := force01 h2 h1 (Ne.symm e9) (Ne.symm e5)
                have h21 : col 21 = 2 := force01 h8 h1 (Ne.symm e38) (Ne.symm e6)
                have h25 : col 25 = 1 := force02 h15 h5 (Ne.symm e53) (Ne.symm e28)
                rcases f3 (col 4) with h4 | h4 | h4
                · -- col 4 = 0
                  rcases f3 (col 3) with h3 | h3 | h3
                  · exact e12 (h3.trans h4.symm)
                  · -- col 3 = 1
                    have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                    have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                    have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                    have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                    have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                    have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                    have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                    rcases f3 (col 19) with h19 | h19 | h19
                    · -- col 19 = 0
                      have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                      have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                      have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                      have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                      have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                      have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                      have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                      have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                      have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                      have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                      exact (Ne.symm e63) (h32.trans h24.symm)
                    · exact (Ne.symm e14) (h19.trans h3.symm)
                    · -- col 19 = 2
                      have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                      rcases f3 (col 0) with h0 | h0 | h0
                      · -- col 0 = 0
                        have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                        have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                        have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                        have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                        exact (Ne.symm e65) (h33.trans h26.symm)
                      · -- col 0 = 1
                        have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                        have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                        have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                        have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                        have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                        have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                        have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                        exact (Ne.symm e63) (h32.trans h24.symm)
                      · exact e0 (h0.trans h19.symm)
                  · -- col 3 = 2
                    have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                    have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                    have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                    have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                    rcases f3 (col 27) with h27 | h27 | h27
                    · exact (Ne.symm e19) (h27.trans h4.symm)
                    · -- col 27 = 1
                      have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                      have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                      have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                      have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                      have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                      have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                      have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                      have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                      have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                      have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                      have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                      have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                      exact e30 (h6.trans h31.symm)
                    · -- col 27 = 2
                      rcases f3 (col 26) with h26 | h26 | h26
                      · -- col 26 = 0
                        have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                        have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                        have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                        have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                        have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                        have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                        have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                        have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                        have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                        have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                        have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                        exact (Ne.symm e58) (h28.trans h20.symm)
                      · -- col 26 = 1
                        have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                        rcases f3 (col 24) with h24 | h24 | h24
                        · -- col 24 = 0
                          have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                          have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                          have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                          have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                          have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                          have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                          exact (Ne.symm e58) (h28.trans h20.symm)
                        · -- col 24 = 1
                          have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                          have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                          have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                          exact (Ne.symm e72) (h33.trans h32.symm)
                        · exact e61 (h24.trans h27.symm)
                      · exact (Ne.symm e60) (h26.trans h23.symm)
                · exact e22 (h4.trans h35.symm)
                · -- col 4 = 2
                  have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
                  rcases f3 (col 6) with h6 | h6 | h6
                  · -- col 6 = 0
                    have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                    have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                    have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                    have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                    have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                    have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                    have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                    have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                    have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                    rcases f3 (col 0) with h0 | h0 | h0
                    · exact e3 (h0.trans h36.symm)
                    · -- col 0 = 1
                      have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                      have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                      have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                      have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                      have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                      have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                      exact e12 (h3.trans h4.symm)
                    · -- col 0 = 2
                      have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                      have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                      have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                      have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                      have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                      have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                      exact e41 (h9.trans h20.symm)
                  · -- col 6 = 1
                    rcases f3 (col 28) with h28 | h28 | h28
                    · -- col 28 = 0
                      have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                      have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                      have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                      have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                      have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                      have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                      have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                      have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                      have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                      have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                      have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                    · -- col 28 = 1
                      rcases f3 (col 3) with h3 | h3 | h3
                      · -- col 3 = 0
                        rcases f3 (col 0) with h0 | h0 | h0
                        · -- col 0 = 0
                          have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                          rcases f3 (col 24) with h24 | h24 | h24
                          · exact (Ne.symm e1) (h24.trans h0.symm)
                          · -- col 24 = 1
                            have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                            have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                            have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                            have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                          · -- col 24 = 2
                            have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                            have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                        · exact e2 (h0.trans h28.symm)
                        · -- col 0 = 2
                          have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                          have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                          have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                          have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                          have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                          have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                          have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 3 = 1
                        have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                        have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                        have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                        have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                        have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                        rcases f3 (col 24) with h24 | h24 | h24
                        · exact (Ne.symm e1) (h24.trans h0.symm)
                        · -- col 24 = 1
                          have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                          have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                          have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                          have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                        · -- col 24 = 2
                          have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                          have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                      · exact e12 (h3.trans h4.symm)
                    · exact (Ne.symm e20) (h28.trans h4.symm)
                  · exact (Ne.symm e15) (h6.trans h4.symm)
              · exact e52 (h15.trans h18.symm)
              · -- col 15 = 2
                rcases f3 (col 1) with h1 | h1 | h1
                · -- col 1 = 0
                  rcases f3 (col 4) with h4 | h4 | h4
                  · -- col 4 = 0
                    rcases f3 (col 3) with h3 | h3 | h3
                    · exact e12 (h3.trans h4.symm)
                    · -- col 3 = 1
                      have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                      have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                      have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                      have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                      have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                      have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                      have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                      rcases f3 (col 19) with h19 | h19 | h19
                      · -- col 19 = 0
                        have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                        have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                        have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                        have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                        have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                        have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                        have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                        have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                        have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                        have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                        exact (Ne.symm e63) (h32.trans h24.symm)
                      · exact (Ne.symm e14) (h19.trans h3.symm)
                      · -- col 19 = 2
                        have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                        rcases f3 (col 0) with h0 | h0 | h0
                        · -- col 0 = 0
                          have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                          have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                          have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                          have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                          exact (Ne.symm e65) (h33.trans h26.symm)
                        · -- col 0 = 1
                          have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                          have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                          have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                          have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                          have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                          have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                          have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                          exact (Ne.symm e63) (h32.trans h24.symm)
                        · exact e0 (h0.trans h19.symm)
                    · -- col 3 = 2
                      have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                      have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                      have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                      have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                      rcases f3 (col 27) with h27 | h27 | h27
                      · exact (Ne.symm e19) (h27.trans h4.symm)
                      · -- col 27 = 1
                        have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                        have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                        have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                        have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                        have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                        have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                        have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                        have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                        have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                        have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                        have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                        have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                        exact e30 (h6.trans h31.symm)
                      · -- col 27 = 2
                        rcases f3 (col 26) with h26 | h26 | h26
                        · -- col 26 = 0
                          have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                          have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                          have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                          have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                          have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                          have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                          have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                          have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                          have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                          have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                          have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                          have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                          exact (Ne.symm e58) (h28.trans h20.symm)
                        · -- col 26 = 1
                          have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                          rcases f3 (col 24) with h24 | h24 | h24
                          · -- col 24 = 0
                            have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                            have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                            have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                            have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                            have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                            have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                            exact (Ne.symm e58) (h28.trans h20.symm)
                          · -- col 24 = 1
                            have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                            have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                            have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                            exact (Ne.symm e72) (h33.trans h32.symm)
                          · exact e61 (h24.trans h27.symm)
                        · exact (Ne.symm e60) (h26.trans h23.symm)
                  · exact e22 (h4.trans h35.symm)
                  · -- col 4 = 2
                    have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
                    rcases f3 (col 6) with h6 | h6 | h6
                    · -- col 6 = 0
                      have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                      have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                      have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                      have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                      have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                      have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                      rcases f3 (col 0) with h0 | h0 | h0
                      · exact e3 (h0.trans h36.symm)
                      · -- col 0 = 1
                        have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                        have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                        have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                        have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                        have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                        exact e12 (h3.trans h4.symm)
                      · -- col 0 = 2
                        have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                        have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                        have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                        have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                        have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                        exact e41 (h9.trans h20.symm)
                    · -- col 6 = 1
                      rcases f3 (col 28) with h28 | h28 | h28
                      · -- col 28 = 0
                        have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                        have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                        have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                        have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                        have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                        have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                        have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 28 = 1
                        rcases f3 (col 3) with h3 | h3 | h3
                        · -- col 3 = 0
                          rcases f3 (col 0) with h0 | h0 | h0
                          · -- col 0 = 0
                            have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                            rcases f3 (col 24) with h24 | h24 | h24
                            · exact (Ne.symm e1) (h24.trans h0.symm)
                            · -- col 24 = 1
                              have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                              have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                              have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                              have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                              have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                              have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                              have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                              have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                              have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                              have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                              exact (Ne.symm e18) (h23.trans h4.symm)
                            · -- col 24 = 2
                              have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                              have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                              have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                              have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                              have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                              have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                              have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                              have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                              exact (Ne.symm e18) (h23.trans h4.symm)
                          · exact e2 (h0.trans h28.symm)
                          · -- col 0 = 2
                            have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                            have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                            have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                            have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                            have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                            have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                            have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                        · -- col 3 = 1
                          have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                          have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                          have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                          have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                          have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                          rcases f3 (col 24) with h24 | h24 | h24
                          · exact (Ne.symm e1) (h24.trans h0.symm)
                          · -- col 24 = 1
                            have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                            have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                            have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                            have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                          · -- col 24 = 2
                            have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                            have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                        · exact e12 (h3.trans h4.symm)
                      · exact (Ne.symm e20) (h28.trans h4.symm)
                    · exact (Ne.symm e15) (h6.trans h4.symm)
                · -- col 1 = 1
                  have h17 : col 17 = 2 := force01 h2 h1 (Ne.symm e9) (Ne.symm e5)
                  have h21 : col 21 = 2 := force01 h8 h1 (Ne.symm e38) (Ne.symm e6)
                  rcases f3 (col 4) with h4 | h4 | h4
                  · -- col 4 = 0
                    rcases f3 (col 3) with h3 | h3 | h3
                    · exact e12 (h3.trans h4.symm)
                    · -- col 3 = 1
                      have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                      have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                      have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                      have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                      have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                      have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                      have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                      rcases f3 (col 19) with h19 | h19 | h19
                      · -- col 19 = 0
                        have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                        have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                        have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                        have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                        have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                        have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                        have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                        have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                        have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                        have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                        exact (Ne.symm e63) (h32.trans h24.symm)
                      · exact (Ne.symm e14) (h19.trans h3.symm)
                      · -- col 19 = 2
                        have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                        rcases f3 (col 0) with h0 | h0 | h0
                        · -- col 0 = 0
                          have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                          have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                          have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                          have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                          exact (Ne.symm e65) (h33.trans h26.symm)
                        · -- col 0 = 1
                          have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                          have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                          have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                          have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                          have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                          have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                          have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                          exact (Ne.symm e63) (h32.trans h24.symm)
                        · exact e0 (h0.trans h19.symm)
                    · -- col 3 = 2
                      have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                      have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                      have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                      have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                      rcases f3 (col 27) with h27 | h27 | h27
                      · exact (Ne.symm e19) (h27.trans h4.symm)
                      · -- col 27 = 1
                        have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                        have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                        have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                        have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                        have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                        have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                        have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                        have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                        have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                        have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                        have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                        have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                        exact e30 (h6.trans h31.symm)
                      · -- col 27 = 2
                        rcases f3 (col 26) with h26 | h26 | h26
                        · -- col 26 = 0
                          have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                          have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                          have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                          have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                          have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                          have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                          have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                          have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                          have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                          have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                          have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                          have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                          exact (Ne.symm e58) (h28.trans h20.symm)
                        · -- col 26 = 1
                          have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                          rcases f3 (col 24) with h24 | h24 | h24
                          · -- col 24 = 0
                            have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                            have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                            have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                            have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                            have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                            have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                            exact (Ne.symm e58) (h28.trans h20.symm)
                          · -- col 24 = 1
                            have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                            have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                            have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                            exact (Ne.symm e72) (h33.trans h32.symm)
                          · exact e61 (h24.trans h27.symm)
                        · exact (Ne.symm e60) (h26.trans h23.symm)
                  · exact e22 (h4.trans h35.symm)
                  · -- col 4 = 2
                    have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
                    rcases f3 (col 6) with h6 | h6 | h6
                    · -- col 6 = 0
                      have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                      have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                      have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                      have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                      have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                      have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                      rcases f3 (col 0) with h0 | h0 | h0
                      · exact e3 (h0.trans h36.symm)
                      · -- col 0 = 1
                        have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                        have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                        have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                        have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                        have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                        exact e12 (h3.trans h4.symm)
                      · -- col 0 = 2
                        have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                        have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                        have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                        have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                        have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                        exact e41 (h9.trans h20.symm)
                    · -- col 6 = 1
                      rcases f3 (col 28) with h28 | h28 | h28
                      · -- col 28 = 0
                        have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                        have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                        have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                        have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                        have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                        have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                        have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 28 = 1
                        rcases f3 (col 3) with h3 | h3 | h3
                        · -- col 3 = 0
                          rcases f3 (col 0) with h0 | h0 | h0
                          · -- col 0 = 0
                            have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                            rcases f3 (col 24) with h24 | h24 | h24
                            · exact (Ne.symm e1) (h24.trans h0.symm)
                            · -- col 24 = 1
                              have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                              have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                              have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                              have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                              have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                              have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                              have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                              have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                              have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                              have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                              exact (Ne.symm e18) (h23.trans h4.symm)
                            · -- col 24 = 2
                              have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                              have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                              have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                              have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                              have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                              have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                              have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                              have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                              exact (Ne.symm e18) (h23.trans h4.symm)
                          · exact e2 (h0.trans h28.symm)
                          · -- col 0 = 2
                            have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                            have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                            have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                            have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                            have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                            have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                            have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                        · -- col 3 = 1
                          have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                          have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                          have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                          have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                          have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                          rcases f3 (col 24) with h24 | h24 | h24
                          · exact (Ne.symm e1) (h24.trans h0.symm)
                          · -- col 24 = 1
                            have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                            have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                            have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                            have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                          · -- col 24 = 2
                            have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                            have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                        · exact e12 (h3.trans h4.symm)
                      · exact (Ne.symm e20) (h28.trans h4.symm)
                    · exact (Ne.symm e15) (h6.trans h4.symm)
                · exact e4 (h1.trans h15.symm)
            · exact e8 (h2.trans h10.symm)
            · -- col 2 = 2
              have h17 : col 17 = 1 := force02 h7 h2 (Ne.symm e33) (Ne.symm e9)
              have h34 : col 34 = 0 := force12 h14 h2 (Ne.symm e51) (Ne.symm e10)
              have h1 : col 1 = 2 := force01 h34 h17 e7 e5
              have h15 : col 15 = 0 := force12 h18 h1 e52 (Ne.symm e4)
              have h21 : col 21 = 1 := force02 h8 h1 (Ne.symm e38) (Ne.symm e6)
              have h25 : col 25 = 2 := force01 h15 h21 (Ne.symm e53) (Ne.symm e59)
              exact (Ne.symm e28) (h25.trans h5.symm)
        · exact e35 (h7.trans h30.symm)
        · -- col 7 = 2
          have h17 : col 17 = 1 := force02 h8 h7 (Ne.symm e37) (Ne.symm e33)
          rcases f3 (col 1) with h1 | h1 | h1
          · -- col 1 = 0
            have h15 : col 15 = 2 := force01 h1 h30 (Ne.symm e4) e54
            have h34 : col 34 = 2 := force01 h1 h14 (Ne.symm e7) (Ne.symm e51)
            have h2 : col 2 = 0 := force12 h17 h34 e9 e10
            have h10 : col 10 = 1 := force02 h2 h7 (Ne.symm e8) (Ne.symm e32)
            have h5 : col 5 = 2 := force01 h12 h10 e26 e25
            have h35 : col 35 = 1 := force02 h2 h5 (Ne.symm e11) (Ne.symm e29)
            rcases f3 (col 4) with h4 | h4 | h4
            · -- col 4 = 0
              rcases f3 (col 3) with h3 | h3 | h3
              · exact e12 (h3.trans h4.symm)
              · -- col 3 = 1
                have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                rcases f3 (col 19) with h19 | h19 | h19
                · -- col 19 = 0
                  have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                  have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                  have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                  have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                  have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                  have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                  have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                  have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                  have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                  have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                  have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                  exact (Ne.symm e63) (h32.trans h24.symm)
                · exact (Ne.symm e14) (h19.trans h3.symm)
                · -- col 19 = 2
                  have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                  rcases f3 (col 0) with h0 | h0 | h0
                  · -- col 0 = 0
                    have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                    have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                    have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                    have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                    exact (Ne.symm e65) (h33.trans h26.symm)
                  · -- col 0 = 1
                    have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                    have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                    have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                    have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                    exact (Ne.symm e63) (h32.trans h24.symm)
                  · exact e0 (h0.trans h19.symm)
              · -- col 3 = 2
                have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                rcases f3 (col 27) with h27 | h27 | h27
                · exact (Ne.symm e19) (h27.trans h4.symm)
                · -- col 27 = 1
                  have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                  have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                  have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                  have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                  have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                  have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                  have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                  have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                  have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                  have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                  have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                  have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                  have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                  exact e30 (h6.trans h31.symm)
                · -- col 27 = 2
                  rcases f3 (col 26) with h26 | h26 | h26
                  · -- col 26 = 0
                    have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                    have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                    have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                    have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                    have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                    have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                    have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                    have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                    have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                    have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                    have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                    exact (Ne.symm e58) (h28.trans h20.symm)
                  · -- col 26 = 1
                    have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                    rcases f3 (col 24) with h24 | h24 | h24
                    · -- col 24 = 0
                      have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                      have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                      have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                      have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                      have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      exact (Ne.symm e58) (h28.trans h20.symm)
                    · -- col 24 = 1
                      have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                      have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                      have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                      exact (Ne.symm e72) (h33.trans h32.symm)
                    · exact e61 (h24.trans h27.symm)
                  · exact (Ne.symm e60) (h26.trans h23.symm)
            · exact e22 (h4.trans h35.symm)
            · -- col 4 = 2
              have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
              rcases f3 (col 6) with h6 | h6 | h6
              · -- col 6 = 0
                have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                rcases f3 (col 0) with h0 | h0 | h0
                · exact e3 (h0.trans h36.symm)
                · -- col 0 = 1
                  have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                  have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                  have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                  have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                  have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                  have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                  exact e12 (h3.trans h4.symm)
                · -- col 0 = 2
                  have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                  have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                  have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                  have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                  have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                  have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                  have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                  exact e41 (h9.trans h20.symm)
              · -- col 6 = 1
                rcases f3 (col 28) with h28 | h28 | h28
                · -- col 28 = 0
                  have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                  have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                  have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                  have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                  have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                  have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                  have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                  have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                  have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                  have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                  have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                  have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                  have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                  have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                  have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                  have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                  have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                  exact (Ne.symm e18) (h23.trans h4.symm)
                · -- col 28 = 1
                  rcases f3 (col 3) with h3 | h3 | h3
                  · -- col 3 = 0
                    rcases f3 (col 0) with h0 | h0 | h0
                    · -- col 0 = 0
                      have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · exact (Ne.symm e1) (h24.trans h0.symm)
                      · -- col 24 = 1
                        have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 24 = 2
                        have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                        have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · exact e2 (h0.trans h28.symm)
                    · -- col 0 = 2
                      have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                      have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                      have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                      have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                      have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                      have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                  · -- col 3 = 1
                    have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                    have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                    have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                    have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                    have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                    rcases f3 (col 24) with h24 | h24 | h24
                    · exact (Ne.symm e1) (h24.trans h0.symm)
                    · -- col 24 = 1
                      have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                      have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                      have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                    · -- col 24 = 2
                      have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                      have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                  · exact e12 (h3.trans h4.symm)
                · exact (Ne.symm e20) (h28.trans h4.symm)
              · exact (Ne.symm e15) (h6.trans h4.symm)
          · exact e5 (h1.trans h17.symm)
          · -- col 1 = 2
            have h15 : col 15 = 0 := force12 h30 h1 e54 (Ne.symm e4)
            have h18 : col 18 = 1 := force02 h15 h7 (Ne.symm e52) (Ne.symm e34)
            have h21 : col 21 = 1 := force02 h8 h1 (Ne.symm e38) (Ne.symm e6)
            have h25 : col 25 = 2 := force01 h15 h21 (Ne.symm e53) (Ne.symm e59)
            have h34 : col 34 = 0 := force12 h14 h1 (Ne.symm e51) (Ne.symm e7)
            have h2 : col 2 = 2 := force01 h34 h17 e10 e9
            have h5 : col 5 = 2 := force01 h12 h18 e26 e27
            exact e28 (h5.trans h25.symm)
      · -- col 30 = 2
        have h34 : col 34 = 0 := force12 h14 h30 (Ne.symm e51) (Ne.symm e70)
        rcases f3 (col 1) with h1 | h1 | h1
        · exact e7 (h1.trans h34.symm)
        · -- col 1 = 1
          have h15 : col 15 = 0 := force12 h1 h30 (Ne.symm e4) e54
          have h17 : col 17 = 2 := force01 h8 h1 (Ne.symm e37) (Ne.symm e5)
          have h21 : col 21 = 2 := force01 h8 h1 (Ne.symm e38) (Ne.symm e6)
          have h25 : col 25 = 1 := force02 h15 h21 (Ne.symm e53) (Ne.symm e59)
          have h2 : col 2 = 1 := force02 h34 h17 e10 e9
          have h5 : col 5 = 2 := force01 h12 h25 e26 e28
          have h10 : col 10 = 0 := force12 h2 h5 (Ne.symm e8) (Ne.symm e25)
          have h18 : col 18 = 1 := force02 h15 h5 (Ne.symm e52) (Ne.symm e27)
          have h35 : col 35 = 0 := force12 h2 h5 (Ne.symm e11) (Ne.symm e29)
          have h7 : col 7 = 2 := force01 h10 h18 e32 e34
          exact e33 (h7.trans h17.symm)
        · -- col 1 = 2
          have h17 : col 17 = 1 := force02 h8 h1 (Ne.symm e37) (Ne.symm e5)
          have h21 : col 21 = 1 := force02 h8 h1 (Ne.symm e38) (Ne.symm e6)
          have h2 : col 2 = 2 := force01 h34 h17 e10 e9
          have h7 : col 7 = 0 := force12 h17 h30 e33 e35
          have h10 : col 10 = 1 := force02 h7 h2 (Ne.symm e32) (Ne.symm e8)
          have h5 : col 5 = 2 := force01 h12 h10 e26 e25
          have h18 : col 18 = 1 := force02 h7 h5 (Ne.symm e34) (Ne.symm e27)
          have h25 : col 25 = 0 := force12 h21 h5 (Ne.symm e59) (Ne.symm e28)
          have h15 : col 15 = 2 := force01 h25 h18 e53 e52
          exact (Ne.symm e4) (h15.trans h1.symm)
    · exact e47 (h12.trans h14.symm)
    · -- col 12 = 2
      have h21 : col 21 = 1 := force02 h8 h12 (Ne.symm e38) (Ne.symm e48)
      rcases f3 (col 1) with h1 | h1 | h1
      · -- col 1 = 0
        have h34 : col 34 = 2 := force01 h1 h14 (Ne.symm e7) (Ne.symm e51)
        have h30 : col 30 = 1 := force02 h8 h34 (Ne.symm e39) e70
        have h15 : col 15 = 2 := force01 h1 h30 (Ne.symm e4) e54
        have h25 : col 25 = 0 := force12 h21 h15 (Ne.symm e59) (Ne.symm e53)
        have h5 : col 5 = 1 := force02 h25 h12 e28 e26
        have h18 : col 18 = 0 := force12 h5 h15 (Ne.symm e27) (Ne.symm e52)
        have h7 : col 7 = 2 := force01 h18 h30 e34 e35
        have h10 : col 10 = 0 := force12 h5 h7 (Ne.symm e25) (Ne.symm e32)
        have h17 : col 17 = 1 := force02 h1 h7 (Ne.symm e5) (Ne.symm e33)
        have h2 : col 2 = 2 := force01 h10 h17 e8 e9
        exact e10 (h2.trans h34.symm)
      · exact e6 (h1.trans h21.symm)
      · -- col 1 = 2
        have h17 : col 17 = 1 := force02 h8 h1 (Ne.symm e37) (Ne.symm e5)
        have h34 : col 34 = 0 := force12 h14 h1 (Ne.symm e51) (Ne.symm e7)
        have h2 : col 2 = 2 := force01 h34 h17 e10 e9
        rcases f3 (col 5) with h5 | h5 | h5
        · -- col 5 = 0
          have h10 : col 10 = 1 := force02 h5 h2 (Ne.symm e25) (Ne.symm e8)
          have h25 : col 25 = 2 := force01 h5 h21 (Ne.symm e28) (Ne.symm e59)
          have h35 : col 35 = 1 := force02 h5 h2 (Ne.symm e29) (Ne.symm e11)
          rcases f3 (col 7) with h7 | h7 | h7
          · -- col 7 = 0
            rcases f3 (col 15) with h15 | h15 | h15
            · -- col 15 = 0
              rcases f3 (col 4) with h4 | h4 | h4
              · -- col 4 = 0
                rcases f3 (col 3) with h3 | h3 | h3
                · exact e12 (h3.trans h4.symm)
                · -- col 3 = 1
                  have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                  have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                  have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                  have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                  have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                  have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                  have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                  rcases f3 (col 19) with h19 | h19 | h19
                  · -- col 19 = 0
                    have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                    have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                    have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                    have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                    have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                    have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                    have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                    exact (Ne.symm e63) (h32.trans h24.symm)
                  · exact (Ne.symm e14) (h19.trans h3.symm)
                  · -- col 19 = 2
                    have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                    rcases f3 (col 0) with h0 | h0 | h0
                    · -- col 0 = 0
                      have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                      have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                      have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                      have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                      exact (Ne.symm e65) (h33.trans h26.symm)
                    · -- col 0 = 1
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                      have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                      have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                      have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                      have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                      have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                      exact (Ne.symm e63) (h32.trans h24.symm)
                    · exact e0 (h0.trans h19.symm)
                · -- col 3 = 2
                  have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                  have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                  have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                  have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                  rcases f3 (col 27) with h27 | h27 | h27
                  · exact (Ne.symm e19) (h27.trans h4.symm)
                  · -- col 27 = 1
                    have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                    have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                    have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                    have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                    have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                    have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                    have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                    have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                    have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                    have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    exact e30 (h6.trans h31.symm)
                  · -- col 27 = 2
                    rcases f3 (col 26) with h26 | h26 | h26
                    · -- col 26 = 0
                      have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                      have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                      have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                      have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                      have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                      have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                      have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                      have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                      have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                      have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                      have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      exact (Ne.symm e58) (h28.trans h20.symm)
                    · -- col 26 = 1
                      have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · -- col 24 = 0
                        have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                        have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                        have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                        have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                        have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                        exact (Ne.symm e58) (h28.trans h20.symm)
                      · -- col 24 = 1
                        have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                        have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                        have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                        exact (Ne.symm e72) (h33.trans h32.symm)
                      · exact e61 (h24.trans h27.symm)
                    · exact (Ne.symm e60) (h26.trans h23.symm)
              · exact e22 (h4.trans h35.symm)
              · -- col 4 = 2
                have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
                rcases f3 (col 6) with h6 | h6 | h6
                · -- col 6 = 0
                  have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                  have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                  have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                  have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                  have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                  have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                  have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                  have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                  have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                  rcases f3 (col 0) with h0 | h0 | h0
                  · exact e3 (h0.trans h36.symm)
                  · -- col 0 = 1
                    have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                    have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                    have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                    have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                    have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                    have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                    exact e12 (h3.trans h4.symm)
                  · -- col 0 = 2
                    have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                    have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                    have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                    have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                    have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                    have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                    have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                    exact e41 (h9.trans h20.symm)
                · -- col 6 = 1
                  rcases f3 (col 28) with h28 | h28 | h28
                  · -- col 28 = 0
                    have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                    have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                    have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                    have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                    have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                    have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                    have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                    have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                    have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                    have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                    have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                    have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                    have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                    have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                    have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                    have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                    have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                    exact (Ne.symm e18) (h23.trans h4.symm)
                  · -- col 28 = 1
                    rcases f3 (col 3) with h3 | h3 | h3
                    · -- col 3 = 0
                      rcases f3 (col 0) with h0 | h0 | h0
                      · -- col 0 = 0
                        have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                        rcases f3 (col 24) with h24 | h24 | h24
                        · exact (Ne.symm e1) (h24.trans h0.symm)
                        · -- col 24 = 1
                          have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                          have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                          have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                          have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                        · -- col 24 = 2
                          have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                          have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                      · exact e2 (h0.trans h28.symm)
                      · -- col 0 = 2
                        have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                        have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · -- col 3 = 1
                      have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                      have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                      have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                      have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                      have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · exact (Ne.symm e1) (h24.trans h0.symm)
                      · -- col 24 = 1
                        have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 24 = 2
                        have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                        have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · exact e12 (h3.trans h4.symm)
                  · exact (Ne.symm e20) (h28.trans h4.symm)
                · exact (Ne.symm e15) (h6.trans h4.symm)
            · -- col 15 = 1
              have h18 : col 18 = 2 := force01 h5 h15 (Ne.symm e27) (Ne.symm e52)
              have h30 : col 30 = 2 := force01 h7 h15 (Ne.symm e35) (Ne.symm e54)
              rcases f3 (col 4) with h4 | h4 | h4
              · -- col 4 = 0
                rcases f3 (col 3) with h3 | h3 | h3
                · exact e12 (h3.trans h4.symm)
                · -- col 3 = 1
                  have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                  have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                  have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                  have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                  have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                  have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                  have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                  rcases f3 (col 19) with h19 | h19 | h19
                  · -- col 19 = 0
                    have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                    have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                    have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                    have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                    have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                    have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                    have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                    exact (Ne.symm e63) (h32.trans h24.symm)
                  · exact (Ne.symm e14) (h19.trans h3.symm)
                  · -- col 19 = 2
                    have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                    rcases f3 (col 0) with h0 | h0 | h0
                    · -- col 0 = 0
                      have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                      have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                      have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                      have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                      exact (Ne.symm e65) (h33.trans h26.symm)
                    · -- col 0 = 1
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                      have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                      have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                      have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                      have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                      have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                      exact (Ne.symm e63) (h32.trans h24.symm)
                    · exact e0 (h0.trans h19.symm)
                · -- col 3 = 2
                  have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                  have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                  have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                  have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                  rcases f3 (col 27) with h27 | h27 | h27
                  · exact (Ne.symm e19) (h27.trans h4.symm)
                  · -- col 27 = 1
                    have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                    have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                    have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                    have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                    have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                    have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                    have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                    have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                    have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                    have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    exact e30 (h6.trans h31.symm)
                  · -- col 27 = 2
                    rcases f3 (col 26) with h26 | h26 | h26
                    · -- col 26 = 0
                      have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                      have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                      have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                      have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                      have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                      have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                      have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                      have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                      have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                      have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                      have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      exact (Ne.symm e58) (h28.trans h20.symm)
                    · -- col 26 = 1
                      have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · -- col 24 = 0
                        have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                        have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                        have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                        have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                        have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                        exact (Ne.symm e58) (h28.trans h20.symm)
                      · -- col 24 = 1
                        have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                        have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                        have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                        exact (Ne.symm e72) (h33.trans h32.symm)
                      · exact e61 (h24.trans h27.symm)
                    · exact (Ne.symm e60) (h26.trans h23.symm)
              · exact e22 (h4.trans h35.symm)
              · -- col 4 = 2
                have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
                rcases f3 (col 6) with h6 | h6 | h6
                · -- col 6 = 0
                  have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                  have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                  have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                  have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                  have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                  have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                  have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                  have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                  have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                  rcases f3 (col 0) with h0 | h0 | h0
                  · exact e3 (h0.trans h36.symm)
                  · -- col 0 = 1
                    have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                    have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                    have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                    have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                    have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                    have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                    exact e12 (h3.trans h4.symm)
                  · -- col 0 = 2
                    have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                    have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                    have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                    have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                    have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                    have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                    have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                    exact e41 (h9.trans h20.symm)
                · -- col 6 = 1
                  rcases f3 (col 28) with h28 | h28 | h28
                  · -- col 28 = 0
                    have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                    have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                    have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                    have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                    have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                    have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                    have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                    have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                    have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                    have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                    have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                    have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                    have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                    have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                    have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                    have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                    have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                    exact (Ne.symm e18) (h23.trans h4.symm)
                  · -- col 28 = 1
                    rcases f3 (col 3) with h3 | h3 | h3
                    · -- col 3 = 0
                      rcases f3 (col 0) with h0 | h0 | h0
                      · -- col 0 = 0
                        have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                        rcases f3 (col 24) with h24 | h24 | h24
                        · exact (Ne.symm e1) (h24.trans h0.symm)
                        · -- col 24 = 1
                          have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                          have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                          have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                          have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                        · -- col 24 = 2
                          have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                          have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                      · exact e2 (h0.trans h28.symm)
                      · -- col 0 = 2
                        have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                        have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · -- col 3 = 1
                      have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                      have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                      have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                      have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                      have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · exact (Ne.symm e1) (h24.trans h0.symm)
                      · -- col 24 = 1
                        have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 24 = 2
                        have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                        have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · exact e12 (h3.trans h4.symm)
                  · exact (Ne.symm e20) (h28.trans h4.symm)
                · exact (Ne.symm e15) (h6.trans h4.symm)
            · exact (Ne.symm e4) (h15.trans h1.symm)
          · exact e32 (h7.trans h10.symm)
          · -- col 7 = 2
            have h18 : col 18 = 1 := force02 h5 h7 (Ne.symm e27) (Ne.symm e34)
            have h30 : col 30 = 1 := force02 h8 h7 (Ne.symm e39) (Ne.symm e35)
            have h15 : col 15 = 0 := force12 h18 h1 e52 (Ne.symm e4)
            rcases f3 (col 4) with h4 | h4 | h4
            · -- col 4 = 0
              rcases f3 (col 3) with h3 | h3 | h3
              · exact e12 (h3.trans h4.symm)
              · -- col 3 = 1
                have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                rcases f3 (col 19) with h19 | h19 | h19
                · -- col 19 = 0
                  have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                  have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                  have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                  have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                  have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                  have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                  have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                  have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                  have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                  have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                  have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                  exact (Ne.symm e63) (h32.trans h24.symm)
                · exact (Ne.symm e14) (h19.trans h3.symm)
                · -- col 19 = 2
                  have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                  rcases f3 (col 0) with h0 | h0 | h0
                  · -- col 0 = 0
                    have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                    have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                    have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                    have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                    exact (Ne.symm e65) (h33.trans h26.symm)
                  · -- col 0 = 1
                    have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                    have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                    have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                    have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                    exact (Ne.symm e63) (h32.trans h24.symm)
                  · exact e0 (h0.trans h19.symm)
              · -- col 3 = 2
                have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                rcases f3 (col 27) with h27 | h27 | h27
                · exact (Ne.symm e19) (h27.trans h4.symm)
                · -- col 27 = 1
                  have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                  have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                  have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                  have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                  have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                  have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                  have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                  have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                  have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                  have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                  have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                  have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                  have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                  exact e30 (h6.trans h31.symm)
                · -- col 27 = 2
                  rcases f3 (col 26) with h26 | h26 | h26
                  · -- col 26 = 0
                    have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                    have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                    have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                    have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                    have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                    have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                    have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                    have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                    have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                    have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                    have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                    exact (Ne.symm e58) (h28.trans h20.symm)
                  · -- col 26 = 1
                    have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                    rcases f3 (col 24) with h24 | h24 | h24
                    · -- col 24 = 0
                      have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                      have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                      have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                      have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                      have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      exact (Ne.symm e58) (h28.trans h20.symm)
                    · -- col 24 = 1
                      have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                      have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                      have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                      exact (Ne.symm e72) (h33.trans h32.symm)
                    · exact e61 (h24.trans h27.symm)
                  · exact (Ne.symm e60) (h26.trans h23.symm)
            · exact e22 (h4.trans h35.symm)
            · -- col 4 = 2
              have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
              rcases f3 (col 6) with h6 | h6 | h6
              · -- col 6 = 0
                have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                rcases f3 (col 0) with h0 | h0 | h0
                · exact e3 (h0.trans h36.symm)
                · -- col 0 = 1
                  have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                  have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                  have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                  have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                  have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                  have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                  exact e12 (h3.trans h4.symm)
                · -- col 0 = 2
                  have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                  have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                  have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                  have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                  have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                  have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                  have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                  exact e41 (h9.trans h20.symm)
              · -- col 6 = 1
                rcases f3 (col 28) with h28 | h28 | h28
                · -- col 28 = 0
                  have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                  have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                  have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                  have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                  have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                  have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                  have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                  have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                  have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                  have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                  have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                  have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                  have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                  have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                  have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                  have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                  have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                  exact (Ne.symm e18) (h23.trans h4.symm)
                · -- col 28 = 1
                  rcases f3 (col 3) with h3 | h3 | h3
                  · -- col 3 = 0
                    rcases f3 (col 0) with h0 | h0 | h0
                    · -- col 0 = 0
                      have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · exact (Ne.symm e1) (h24.trans h0.symm)
                      · -- col 24 = 1
                        have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 24 = 2
                        have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                        have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · exact e2 (h0.trans h28.symm)
                    · -- col 0 = 2
                      have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                      have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                      have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                      have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                      have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                      have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                  · -- col 3 = 1
                    have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                    have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                    have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                    have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                    have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                    rcases f3 (col 24) with h24 | h24 | h24
                    · exact (Ne.symm e1) (h24.trans h0.symm)
                    · -- col 24 = 1
                      have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                      have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                      have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                    · -- col 24 = 2
                      have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                      have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                  · exact e12 (h3.trans h4.symm)
                · exact (Ne.symm e20) (h28.trans h4.symm)
              · exact (Ne.symm e15) (h6.trans h4.symm)
        · -- col 5 = 1
          have h10 : col 10 = 0 := force12 h5 h2 (Ne.symm e25) (Ne.symm e8)
          have h35 : col 35 = 0 := force12 h5 h2 (Ne.symm e29) (Ne.symm e11)
          have h7 : col 7 = 2 := force01 h10 h17 e32 e33
          have h18 : col 18 = 0 := force12 h5 h7 (Ne.symm e27) (Ne.symm e34)
          have h30 : col 30 = 1 := force02 h8 h7 (Ne.symm e39) (Ne.symm e35)
          have h15 : col 15 = 2 := force01 h18 h30 e52 e54
          exact (Ne.symm e4) (h15.trans h1.symm)
        · exact e26 (h5.trans h12.symm)
  · exact e36 (h8.trans h14.symm)
  · -- col 8 = 2
    rcases f3 (col 12) with h12 | h12 | h12
    · -- col 12 = 0
      have h21 : col 21 = 1 := force02 h12 h8 (Ne.symm e48) (Ne.symm e38)
      rcases f3 (col 1) with h1 | h1 | h1
      · -- col 1 = 0
        have h17 : col 17 = 1 := force02 h1 h8 (Ne.symm e5) (Ne.symm e37)
        have h34 : col 34 = 2 := force01 h1 h14 (Ne.symm e7) (Ne.symm e51)
        have h2 : col 2 = 0 := force12 h17 h34 e9 e10
        rcases f3 (col 5) with h5 | h5 | h5
        · exact e26 (h5.trans h12.symm)
        · -- col 5 = 1
          have h10 : col 10 = 2 := force01 h2 h5 (Ne.symm e8) (Ne.symm e25)
          have h35 : col 35 = 2 := force01 h2 h5 (Ne.symm e11) (Ne.symm e29)
          have h7 : col 7 = 0 := force12 h17 h10 e33 e32
          have h18 : col 18 = 2 := force01 h7 h5 (Ne.symm e34) (Ne.symm e27)
          have h30 : col 30 = 1 := force02 h7 h8 (Ne.symm e35) (Ne.symm e39)
          have h15 : col 15 = 2 := force01 h1 h30 (Ne.symm e4) e54
          exact e52 (h15.trans h18.symm)
        · -- col 5 = 2
          have h10 : col 10 = 1 := force02 h2 h5 (Ne.symm e8) (Ne.symm e25)
          have h25 : col 25 = 0 := force12 h21 h5 (Ne.symm e59) (Ne.symm e28)
          have h35 : col 35 = 1 := force02 h2 h5 (Ne.symm e11) (Ne.symm e29)
          rcases f3 (col 7) with h7 | h7 | h7
          · -- col 7 = 0
            have h18 : col 18 = 1 := force02 h7 h5 (Ne.symm e34) (Ne.symm e27)
            have h30 : col 30 = 1 := force02 h7 h8 (Ne.symm e35) (Ne.symm e39)
            have h15 : col 15 = 2 := force01 h1 h18 (Ne.symm e4) e52
            rcases f3 (col 4) with h4 | h4 | h4
            · -- col 4 = 0
              rcases f3 (col 3) with h3 | h3 | h3
              · exact e12 (h3.trans h4.symm)
              · -- col 3 = 1
                have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                rcases f3 (col 19) with h19 | h19 | h19
                · -- col 19 = 0
                  have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                  have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                  have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                  have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                  have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                  have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                  have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                  have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                  have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                  have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                  have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                  exact (Ne.symm e63) (h32.trans h24.symm)
                · exact (Ne.symm e14) (h19.trans h3.symm)
                · -- col 19 = 2
                  have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                  rcases f3 (col 0) with h0 | h0 | h0
                  · -- col 0 = 0
                    have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                    have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                    have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                    have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                    exact (Ne.symm e65) (h33.trans h26.symm)
                  · -- col 0 = 1
                    have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                    have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                    have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                    have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                    exact (Ne.symm e63) (h32.trans h24.symm)
                  · exact e0 (h0.trans h19.symm)
              · -- col 3 = 2
                have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                rcases f3 (col 27) with h27 | h27 | h27
                · exact (Ne.symm e19) (h27.trans h4.symm)
                · -- col 27 = 1
                  have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                  have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                  have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                  have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                  have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                  have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                  have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                  have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                  have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                  have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                  have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                  have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                  have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                  exact e30 (h6.trans h31.symm)
                · -- col 27 = 2
                  rcases f3 (col 26) with h26 | h26 | h26
                  · -- col 26 = 0
                    have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                    have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                    have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                    have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                    have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                    have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                    have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                    have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                    have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                    have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                    have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                    exact (Ne.symm e58) (h28.trans h20.symm)
                  · -- col 26 = 1
                    have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                    rcases f3 (col 24) with h24 | h24 | h24
                    · -- col 24 = 0
                      have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                      have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                      have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                      have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                      have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      exact (Ne.symm e58) (h28.trans h20.symm)
                    · -- col 24 = 1
                      have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                      have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                      have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                      exact (Ne.symm e72) (h33.trans h32.symm)
                    · exact e61 (h24.trans h27.symm)
                  · exact (Ne.symm e60) (h26.trans h23.symm)
            · exact e22 (h4.trans h35.symm)
            · -- col 4 = 2
              have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
              rcases f3 (col 6) with h6 | h6 | h6
              · -- col 6 = 0
                have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                rcases f3 (col 0) with h0 | h0 | h0
                · exact e3 (h0.trans h36.symm)
                · -- col 0 = 1
                  have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                  have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                  have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                  have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                  have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                  have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                  exact e12 (h3.trans h4.symm)
                · -- col 0 = 2
                  have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                  have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                  have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                  have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                  have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                  have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                  have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                  exact e41 (h9.trans h20.symm)
              · -- col 6 = 1
                rcases f3 (col 28) with h28 | h28 | h28
                · -- col 28 = 0
                  have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                  have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                  have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                  have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                  have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                  have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                  have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                  have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                  have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                  have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                  have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                  have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                  have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                  have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                  have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                  have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                  have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                  exact (Ne.symm e18) (h23.trans h4.symm)
                · -- col 28 = 1
                  rcases f3 (col 3) with h3 | h3 | h3
                  · -- col 3 = 0
                    rcases f3 (col 0) with h0 | h0 | h0
                    · -- col 0 = 0
                      have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · exact (Ne.symm e1) (h24.trans h0.symm)
                      · -- col 24 = 1
                        have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 24 = 2
                        have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                        have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · exact e2 (h0.trans h28.symm)
                    · -- col 0 = 2
                      have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                      have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                      have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                      have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                      have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                      have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                  · -- col 3 = 1
                    have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                    have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                    have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                    have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                    have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                    rcases f3 (col 24) with h24 | h24 | h24
                    · exact (Ne.symm e1) (h24.trans h0.symm)
                    · -- col 24 = 1
                      have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                      have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                      have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                    · -- col 24 = 2
                      have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                      have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                  · exact e12 (h3.trans h4.symm)
                · exact (Ne.symm e20) (h28.trans h4.symm)
              · exact (Ne.symm e15) (h6.trans h4.symm)
          · exact e32 (h7.trans h10.symm)
          · -- col 7 = 2
            rcases f3 (col 15) with h15 | h15 | h15
            · exact (Ne.symm e4) (h15.trans h1.symm)
            · -- col 15 = 1
              have h18 : col 18 = 0 := force12 h15 h5 (Ne.symm e52) (Ne.symm e27)
              have h30 : col 30 = 0 := force12 h15 h7 (Ne.symm e54) (Ne.symm e35)
              rcases f3 (col 4) with h4 | h4 | h4
              · -- col 4 = 0
                rcases f3 (col 3) with h3 | h3 | h3
                · exact e12 (h3.trans h4.symm)
                · -- col 3 = 1
                  have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                  have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                  have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                  have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                  have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                  have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                  have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                  rcases f3 (col 19) with h19 | h19 | h19
                  · -- col 19 = 0
                    have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                    have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                    have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                    have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                    have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                    have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                    have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                    exact (Ne.symm e63) (h32.trans h24.symm)
                  · exact (Ne.symm e14) (h19.trans h3.symm)
                  · -- col 19 = 2
                    have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                    rcases f3 (col 0) with h0 | h0 | h0
                    · -- col 0 = 0
                      have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                      have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                      have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                      have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                      exact (Ne.symm e65) (h33.trans h26.symm)
                    · -- col 0 = 1
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                      have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                      have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                      have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                      have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                      have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                      exact (Ne.symm e63) (h32.trans h24.symm)
                    · exact e0 (h0.trans h19.symm)
                · -- col 3 = 2
                  have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                  have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                  have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                  have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                  rcases f3 (col 27) with h27 | h27 | h27
                  · exact (Ne.symm e19) (h27.trans h4.symm)
                  · -- col 27 = 1
                    have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                    have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                    have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                    have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                    have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                    have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                    have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                    have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                    have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                    have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    exact e30 (h6.trans h31.symm)
                  · -- col 27 = 2
                    rcases f3 (col 26) with h26 | h26 | h26
                    · -- col 26 = 0
                      have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                      have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                      have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                      have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                      have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                      have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                      have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                      have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                      have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                      have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                      have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      exact (Ne.symm e58) (h28.trans h20.symm)
                    · -- col 26 = 1
                      have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · -- col 24 = 0
                        have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                        have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                        have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                        have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                        have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                        exact (Ne.symm e58) (h28.trans h20.symm)
                      · -- col 24 = 1
                        have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                        have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                        have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                        exact (Ne.symm e72) (h33.trans h32.symm)
                      · exact e61 (h24.trans h27.symm)
                    · exact (Ne.symm e60) (h26.trans h23.symm)
              · exact e22 (h4.trans h35.symm)
              · -- col 4 = 2
                have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
                rcases f3 (col 6) with h6 | h6 | h6
                · -- col 6 = 0
                  have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                  have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                  have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                  have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                  have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                  have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                  have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                  have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                  have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                  rcases f3 (col 0) with h0 | h0 | h0
                  · exact e3 (h0.trans h36.symm)
                  · -- col 0 = 1
                    have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                    have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                    have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                    have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                    have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                    have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                    exact e12 (h3.trans h4.symm)
                  · -- col 0 = 2
                    have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                    have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                    have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                    have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                    have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                    have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                    have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                    exact e41 (h9.trans h20.symm)
                · -- col 6 = 1
                  rcases f3 (col 28) with h28 | h28 | h28
                  · -- col 28 = 0
                    have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                    have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                    have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                    have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                    have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                    have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                    have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                    have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                    have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                    have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                    have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                    have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                    have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                    have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                    have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                    have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                    have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                    exact (Ne.symm e18) (h23.trans h4.symm)
                  · -- col 28 = 1
                    rcases f3 (col 3) with h3 | h3 | h3
                    · -- col 3 = 0
                      rcases f3 (col 0) with h0 | h0 | h0
                      · -- col 0 = 0
                        have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                        rcases f3 (col 24) with h24 | h24 | h24
                        · exact (Ne.symm e1) (h24.trans h0.symm)
                        · -- col 24 = 1
                          have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                          have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                          have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                          have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                        · -- col 24 = 2
                          have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                          have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                      · exact e2 (h0.trans h28.symm)
                      · -- col 0 = 2
                        have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                        have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · -- col 3 = 1
                      have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                      have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                      have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                      have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                      have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · exact (Ne.symm e1) (h24.trans h0.symm)
                      · -- col 24 = 1
                        have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 24 = 2
                        have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                        have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · exact e12 (h3.trans h4.symm)
                  · exact (Ne.symm e20) (h28.trans h4.symm)
                · exact (Ne.symm e15) (h6.trans h4.symm)
            · -- col 15 = 2
              rcases f3 (col 4) with h4 | h4 | h4
              · -- col 4 = 0
                rcases f3 (col 3) with h3 | h3 | h3
                · exact e12 (h3.trans h4.symm)
                · -- col 3 = 1
                  have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                  have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                  have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                  have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                  have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                  have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                  have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                  rcases f3 (col 19) with h19 | h19 | h19
                  · -- col 19 = 0
                    have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                    have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                    have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                    have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                    have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                    have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                    have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                    exact (Ne.symm e63) (h32.trans h24.symm)
                  · exact (Ne.symm e14) (h19.trans h3.symm)
                  · -- col 19 = 2
                    have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                    rcases f3 (col 0) with h0 | h0 | h0
                    · -- col 0 = 0
                      have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                      have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                      have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                      have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                      exact (Ne.symm e65) (h33.trans h26.symm)
                    · -- col 0 = 1
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                      have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                      have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                      have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                      have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                      have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                      exact (Ne.symm e63) (h32.trans h24.symm)
                    · exact e0 (h0.trans h19.symm)
                · -- col 3 = 2
                  have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                  have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                  have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                  have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                  rcases f3 (col 27) with h27 | h27 | h27
                  · exact (Ne.symm e19) (h27.trans h4.symm)
                  · -- col 27 = 1
                    have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                    have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                    have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                    have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                    have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                    have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                    have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                    have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                    have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                    have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    exact e30 (h6.trans h31.symm)
                  · -- col 27 = 2
                    rcases f3 (col 26) with h26 | h26 | h26
                    · -- col 26 = 0
                      have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                      have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                      have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                      have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                      have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                      have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                      have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                      have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                      have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                      have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                      have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      exact (Ne.symm e58) (h28.trans h20.symm)
                    · -- col 26 = 1
                      have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · -- col 24 = 0
                        have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                        have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                        have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                        have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                        have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                        exact (Ne.symm e58) (h28.trans h20.symm)
                      · -- col 24 = 1
                        have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                        have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                        have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                        exact (Ne.symm e72) (h33.trans h32.symm)
                      · exact e61 (h24.trans h27.symm)
                    · exact (Ne.symm e60) (h26.trans h23.symm)
              · exact e22 (h4.trans h35.symm)
              · -- col 4 = 2
                have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
                rcases f3 (col 6) with h6 | h6 | h6
                · -- col 6 = 0
                  have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                  have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                  have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                  have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                  have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                  have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                  have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                  have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                  have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                  rcases f3 (col 0) with h0 | h0 | h0
                  · exact e3 (h0.trans h36.symm)
                  · -- col 0 = 1
                    have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                    have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                    have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                    have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                    have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                    have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                    exact e12 (h3.trans h4.symm)
                  · -- col 0 = 2
                    have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                    have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                    have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                    have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                    have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                    have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                    have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                    exact e41 (h9.trans h20.symm)
                · -- col 6 = 1
                  rcases f3 (col 28) with h28 | h28 | h28
                  · -- col 28 = 0
                    have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                    have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                    have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                    have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                    have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                    have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                    have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                    have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                    have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                    have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                    have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                    have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                    have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                    have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                    have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                    have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                    have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                    exact (Ne.symm e18) (h23.trans h4.symm)
                  · -- col 28 = 1
                    rcases f3 (col 3) with h3 | h3 | h3
                    · -- col 3 = 0
                      rcases f3 (col 0) with h0 | h0 | h0
                      · -- col 0 = 0
                        have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                        rcases f3 (col 24) with h24 | h24 | h24
                        · exact (Ne.symm e1) (h24.trans h0.symm)
                        · -- col 24 = 1
                          have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                          have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                          have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                          have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                        · -- col 24 = 2
                          have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                          have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                      · exact e2 (h0.trans h28.symm)
                      · -- col 0 = 2
                        have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                        have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · -- col 3 = 1
                      have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                      have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                      have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                      have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                      have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · exact (Ne.symm e1) (h24.trans h0.symm)
                      · -- col 24 = 1
                        have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 24 = 2
                        have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                        have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · exact e12 (h3.trans h4.symm)
                  · exact (Ne.symm e20) (h28.trans h4.symm)
                · exact (Ne.symm e15) (h6.trans h4.symm)
      · exact e6 (h1.trans h21.symm)
      · -- col 1 = 2
        have h34 : col 34 = 0 := force12 h14 h1 (Ne.symm e51) (Ne.symm e7)
        have h30 : col 30 = 1 := force02 h34 h8 e70 (Ne.symm e39)
        have h15 : col 15 = 0 := force12 h30 h1 e54 (Ne.symm e4)
        have h25 : col 25 = 2 := force01 h15 h21 (Ne.symm e53) (Ne.symm e59)
        have h5 : col 5 = 1 := force02 h12 h25 e26 e28
        have h18 : col 18 = 2 := force01 h15 h5 (Ne.symm e52) (Ne.symm e27)
        have h7 : col 7 = 0 := force12 h30 h18 e35 e34
        have h10 : col 10 = 2 := force01 h7 h5 (Ne.symm e32) (Ne.symm e25)
        have h17 : col 17 = 1 := force02 h7 h1 (Ne.symm e33) (Ne.symm e5)
        have h2 : col 2 = 2 := force01 h34 h17 e10 e9
        exact e8 (h2.trans h10.symm)
    · exact e47 (h12.trans h14.symm)
    · -- col 12 = 2
      rcases f3 (col 30) with h30 | h30 | h30
      · -- col 30 = 0
        have h34 : col 34 = 2 := force01 h30 h14 (Ne.symm e70) (Ne.symm e51)
        rcases f3 (col 1) with h1 | h1 | h1
        · -- col 1 = 0
          have h17 : col 17 = 1 := force02 h1 h8 (Ne.symm e5) (Ne.symm e37)
          have h21 : col 21 = 1 := force02 h1 h8 (Ne.symm e6) (Ne.symm e38)
          have h2 : col 2 = 0 := force12 h17 h34 e9 e10
          have h7 : col 7 = 2 := force01 h30 h17 e35 e33
          have h10 : col 10 = 1 := force02 h2 h7 (Ne.symm e8) (Ne.symm e32)
          have h5 : col 5 = 0 := force12 h10 h12 e25 e26
          have h18 : col 18 = 1 := force02 h5 h7 (Ne.symm e27) (Ne.symm e34)
          have h25 : col 25 = 2 := force01 h5 h21 (Ne.symm e28) (Ne.symm e59)
          have h15 : col 15 = 2 := force01 h1 h18 (Ne.symm e4) e52
          exact e53 (h15.trans h25.symm)
        · -- col 1 = 1
          have h15 : col 15 = 2 := force01 h30 h1 e54 (Ne.symm e4)
          have h17 : col 17 = 0 := force12 h1 h8 (Ne.symm e5) (Ne.symm e37)
          have h21 : col 21 = 0 := force12 h1 h8 (Ne.symm e6) (Ne.symm e38)
          have h25 : col 25 = 1 := force02 h21 h15 (Ne.symm e59) (Ne.symm e53)
          have h2 : col 2 = 1 := force02 h17 h34 e9 e10
          have h5 : col 5 = 0 := force12 h25 h12 e28 e26
          have h10 : col 10 = 2 := force01 h5 h2 (Ne.symm e25) (Ne.symm e8)
          have h18 : col 18 = 1 := force02 h5 h15 (Ne.symm e27) (Ne.symm e52)
          have h35 : col 35 = 2 := force01 h5 h2 (Ne.symm e29) (Ne.symm e11)
          have h7 : col 7 = 2 := force01 h17 h18 e33 e34
          exact e32 (h7.trans h10.symm)
        · exact e7 (h1.trans h34.symm)
      · -- col 30 = 1
        rcases f3 (col 7) with h7 | h7 | h7
        · -- col 7 = 0
          have h17 : col 17 = 1 := force02 h7 h8 (Ne.symm e33) (Ne.symm e37)
          rcases f3 (col 1) with h1 | h1 | h1
          · -- col 1 = 0
            have h15 : col 15 = 2 := force01 h1 h30 (Ne.symm e4) e54
            have h18 : col 18 = 1 := force02 h7 h15 (Ne.symm e34) (Ne.symm e52)
            have h21 : col 21 = 1 := force02 h1 h8 (Ne.symm e6) (Ne.symm e38)
            have h25 : col 25 = 0 := force12 h21 h15 (Ne.symm e59) (Ne.symm e53)
            have h34 : col 34 = 2 := force01 h1 h14 (Ne.symm e7) (Ne.symm e51)
            have h2 : col 2 = 0 := force12 h17 h34 e9 e10
            have h5 : col 5 = 2 := force01 h25 h18 e28 e27
            exact e26 (h5.trans h12.symm)
          · exact e5 (h1.trans h17.symm)
          · -- col 1 = 2
            have h15 : col 15 = 0 := force12 h30 h1 e54 (Ne.symm e4)
            have h34 : col 34 = 0 := force12 h14 h1 (Ne.symm e51) (Ne.symm e7)
            have h2 : col 2 = 2 := force01 h34 h17 e10 e9
            have h10 : col 10 = 1 := force02 h7 h2 (Ne.symm e32) (Ne.symm e8)
            have h5 : col 5 = 0 := force12 h10 h12 e25 e26
            have h35 : col 35 = 1 := force02 h5 h2 (Ne.symm e29) (Ne.symm e11)
            rcases f3 (col 4) with h4 | h4 | h4
            · -- col 4 = 0
              rcases f3 (col 3) with h3 | h3 | h3
              · exact e12 (h3.trans h4.symm)
              · -- col 3 = 1
                have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                rcases f3 (col 19) with h19 | h19 | h19
                · -- col 19 = 0
                  have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                  have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                  have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                  have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                  have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                  have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                  have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                  have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                  have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                  have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                  have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                  exact (Ne.symm e63) (h32.trans h24.symm)
                · exact (Ne.symm e14) (h19.trans h3.symm)
                · -- col 19 = 2
                  have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                  rcases f3 (col 0) with h0 | h0 | h0
                  · -- col 0 = 0
                    have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                    have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                    have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                    have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                    exact (Ne.symm e65) (h33.trans h26.symm)
                  · -- col 0 = 1
                    have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                    have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                    have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                    have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                    have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                    have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                    have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                    exact (Ne.symm e63) (h32.trans h24.symm)
                  · exact e0 (h0.trans h19.symm)
              · -- col 3 = 2
                have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                rcases f3 (col 27) with h27 | h27 | h27
                · exact (Ne.symm e19) (h27.trans h4.symm)
                · -- col 27 = 1
                  have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                  have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                  have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                  have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                  have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                  have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                  have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                  have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                  have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                  have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                  have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                  have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                  have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                  exact e30 (h6.trans h31.symm)
                · -- col 27 = 2
                  rcases f3 (col 26) with h26 | h26 | h26
                  · -- col 26 = 0
                    have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                    have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                    have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                    have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                    have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                    have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                    have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                    have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                    have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                    have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                    have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                    have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                    exact (Ne.symm e58) (h28.trans h20.symm)
                  · -- col 26 = 1
                    have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                    rcases f3 (col 24) with h24 | h24 | h24
                    · -- col 24 = 0
                      have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                      have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                      have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                      have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                      have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                      exact (Ne.symm e58) (h28.trans h20.symm)
                    · -- col 24 = 1
                      have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                      have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                      have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                      exact (Ne.symm e72) (h33.trans h32.symm)
                    · exact e61 (h24.trans h27.symm)
                  · exact (Ne.symm e60) (h26.trans h23.symm)
            · exact e22 (h4.trans h35.symm)
            · -- col 4 = 2
              have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
              rcases f3 (col 6) with h6 | h6 | h6
              · -- col 6 = 0
                have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                rcases f3 (col 0) with h0 | h0 | h0
                · exact e3 (h0.trans h36.symm)
                · -- col 0 = 1
                  have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                  have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                  have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                  have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                  have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                  have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                  exact e12 (h3.trans h4.symm)
                · -- col 0 = 2
                  have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                  have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                  have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                  have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                  have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                  have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                  have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                  exact e41 (h9.trans h20.symm)
              · -- col 6 = 1
                rcases f3 (col 28) with h28 | h28 | h28
                · -- col 28 = 0
                  have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                  have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                  have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                  have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                  have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                  have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                  have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                  have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                  have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                  have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                  have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                  have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                  have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                  have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                  have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                  have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                  have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                  exact (Ne.symm e18) (h23.trans h4.symm)
                · -- col 28 = 1
                  rcases f3 (col 3) with h3 | h3 | h3
                  · -- col 3 = 0
                    rcases f3 (col 0) with h0 | h0 | h0
                    · -- col 0 = 0
                      have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                      rcases f3 (col 24) with h24 | h24 | h24
                      · exact (Ne.symm e1) (h24.trans h0.symm)
                      · -- col 24 = 1
                        have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 24 = 2
                        have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                        have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                    · exact e2 (h0.trans h28.symm)
                    · -- col 0 = 2
                      have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                      have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                      have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                      have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                      have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                      have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                  · -- col 3 = 1
                    have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                    have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                    have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                    have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                    have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                    rcases f3 (col 24) with h24 | h24 | h24
                    · exact (Ne.symm e1) (h24.trans h0.symm)
                    · -- col 24 = 1
                      have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                      have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                      have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                    · -- col 24 = 2
                      have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                      have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                  · exact e12 (h3.trans h4.symm)
                · exact (Ne.symm e20) (h28.trans h4.symm)
              · exact (Ne.symm e15) (h6.trans h4.symm)
        · exact e35 (h7.trans h30.symm)
        · -- col 7 = 2
          rcases f3 (col 5) with h5 | h5 | h5
          · -- col 5 = 0
            have h10 : col 10 = 1 := force02 h5 h7 (Ne.symm e25) (Ne.symm e32)
            have h18 : col 18 = 1 := force02 h5 h7 (Ne.symm e27) (Ne.symm e34)
            rcases f3 (col 2) with h2 | h2 | h2
            · -- col 2 = 0
              have h17 : col 17 = 1 := force02 h2 h7 (Ne.symm e9) (Ne.symm e33)
              have h34 : col 34 = 2 := force01 h2 h14 (Ne.symm e10) (Ne.symm e51)
              have h1 : col 1 = 0 := force12 h17 h34 e5 e7
              have h15 : col 15 = 2 := force01 h1 h18 (Ne.symm e4) e52
              have h21 : col 21 = 1 := force02 h1 h8 (Ne.symm e6) (Ne.symm e38)
              have h25 : col 25 = 2 := force01 h5 h21 (Ne.symm e28) (Ne.symm e59)
              exact (Ne.symm e53) (h25.trans h15.symm)
            · exact e8 (h2.trans h10.symm)
            · -- col 2 = 2
              have h34 : col 34 = 0 := force12 h14 h2 (Ne.symm e51) (Ne.symm e10)
              have h35 : col 35 = 1 := force02 h5 h2 (Ne.symm e29) (Ne.symm e11)
              rcases f3 (col 15) with h15 | h15 | h15
              · -- col 15 = 0
                rcases f3 (col 1) with h1 | h1 | h1
                · exact e4 (h1.trans h15.symm)
                · -- col 1 = 1
                  have h17 : col 17 = 0 := force12 h1 h2 (Ne.symm e5) (Ne.symm e9)
                  have h21 : col 21 = 0 := force12 h1 h8 (Ne.symm e6) (Ne.symm e38)
                  rcases f3 (col 4) with h4 | h4 | h4
                  · -- col 4 = 0
                    rcases f3 (col 3) with h3 | h3 | h3
                    · exact e12 (h3.trans h4.symm)
                    · -- col 3 = 1
                      have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                      have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                      have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                      have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                      have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                      have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                      have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                      rcases f3 (col 19) with h19 | h19 | h19
                      · -- col 19 = 0
                        have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                        have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                        have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                        have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                        have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                        have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                        have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                        have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                        have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                        have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                        exact (Ne.symm e63) (h32.trans h24.symm)
                      · exact (Ne.symm e14) (h19.trans h3.symm)
                      · -- col 19 = 2
                        have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                        rcases f3 (col 0) with h0 | h0 | h0
                        · -- col 0 = 0
                          have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                          have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                          have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                          have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                          exact (Ne.symm e65) (h33.trans h26.symm)
                        · -- col 0 = 1
                          have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                          have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                          have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                          have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                          have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                          have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                          have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                          exact (Ne.symm e63) (h32.trans h24.symm)
                        · exact e0 (h0.trans h19.symm)
                    · -- col 3 = 2
                      have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                      have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                      have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                      have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                      rcases f3 (col 27) with h27 | h27 | h27
                      · exact (Ne.symm e19) (h27.trans h4.symm)
                      · -- col 27 = 1
                        have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                        have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                        have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                        have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                        have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                        have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                        have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                        have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                        have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                        have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                        have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                        have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                        exact e30 (h6.trans h31.symm)
                      · -- col 27 = 2
                        rcases f3 (col 26) with h26 | h26 | h26
                        · -- col 26 = 0
                          have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                          have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                          have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                          have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                          have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                          have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                          have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                          have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                          have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                          have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                          have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                          have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                          exact (Ne.symm e58) (h28.trans h20.symm)
                        · -- col 26 = 1
                          have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                          rcases f3 (col 24) with h24 | h24 | h24
                          · -- col 24 = 0
                            have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                            have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                            have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                            have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                            have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                            have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                            exact (Ne.symm e58) (h28.trans h20.symm)
                          · -- col 24 = 1
                            have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                            have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                            have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                            exact (Ne.symm e72) (h33.trans h32.symm)
                          · exact e61 (h24.trans h27.symm)
                        · exact (Ne.symm e60) (h26.trans h23.symm)
                  · exact e22 (h4.trans h35.symm)
                  · -- col 4 = 2
                    have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
                    rcases f3 (col 6) with h6 | h6 | h6
                    · -- col 6 = 0
                      have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                      have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                      have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                      have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                      have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                      have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                      rcases f3 (col 0) with h0 | h0 | h0
                      · exact e3 (h0.trans h36.symm)
                      · -- col 0 = 1
                        have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                        have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                        have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                        have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                        have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                        exact e12 (h3.trans h4.symm)
                      · -- col 0 = 2
                        have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                        have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                        have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                        have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                        have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                        exact e41 (h9.trans h20.symm)
                    · -- col 6 = 1
                      rcases f3 (col 28) with h28 | h28 | h28
                      · -- col 28 = 0
                        have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                        have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                        have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                        have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                        have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                        have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                        have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 28 = 1
                        rcases f3 (col 3) with h3 | h3 | h3
                        · -- col 3 = 0
                          rcases f3 (col 0) with h0 | h0 | h0
                          · -- col 0 = 0
                            have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                            rcases f3 (col 24) with h24 | h24 | h24
                            · exact (Ne.symm e1) (h24.trans h0.symm)
                            · -- col 24 = 1
                              have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                              have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                              have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                              have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                              have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                              have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                              have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                              have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                              have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                              have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                              exact (Ne.symm e18) (h23.trans h4.symm)
                            · -- col 24 = 2
                              have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                              have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                              have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                              have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                              have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                              have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                              have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                              have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                              exact (Ne.symm e18) (h23.trans h4.symm)
                          · exact e2 (h0.trans h28.symm)
                          · -- col 0 = 2
                            have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                            have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                            have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                            have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                            have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                            have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                            have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                        · -- col 3 = 1
                          have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                          have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                          have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                          have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                          have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                          rcases f3 (col 24) with h24 | h24 | h24
                          · exact (Ne.symm e1) (h24.trans h0.symm)
                          · -- col 24 = 1
                            have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                            have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                            have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                            have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                          · -- col 24 = 2
                            have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                            have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                        · exact e12 (h3.trans h4.symm)
                      · exact (Ne.symm e20) (h28.trans h4.symm)
                    · exact (Ne.symm e15) (h6.trans h4.symm)
                · -- col 1 = 2
                  rcases f3 (col 4) with h4 | h4 | h4
                  · -- col 4 = 0
                    rcases f3 (col 3) with h3 | h3 | h3
                    · exact e12 (h3.trans h4.symm)
                    · -- col 3 = 1
                      have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                      have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                      have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                      have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                      have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                      have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                      have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                      rcases f3 (col 19) with h19 | h19 | h19
                      · -- col 19 = 0
                        have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                        have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                        have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                        have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                        have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                        have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                        have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                        have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                        have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                        have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                        exact (Ne.symm e63) (h32.trans h24.symm)
                      · exact (Ne.symm e14) (h19.trans h3.symm)
                      · -- col 19 = 2
                        have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                        rcases f3 (col 0) with h0 | h0 | h0
                        · -- col 0 = 0
                          have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                          have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                          have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                          have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                          exact (Ne.symm e65) (h33.trans h26.symm)
                        · -- col 0 = 1
                          have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                          have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                          have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                          have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                          have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                          have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                          have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                          exact (Ne.symm e63) (h32.trans h24.symm)
                        · exact e0 (h0.trans h19.symm)
                    · -- col 3 = 2
                      have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                      have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                      have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                      have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                      rcases f3 (col 27) with h27 | h27 | h27
                      · exact (Ne.symm e19) (h27.trans h4.symm)
                      · -- col 27 = 1
                        have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                        have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                        have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                        have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                        have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                        have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                        have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                        have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                        have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                        have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                        have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                        have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                        exact e30 (h6.trans h31.symm)
                      · -- col 27 = 2
                        rcases f3 (col 26) with h26 | h26 | h26
                        · -- col 26 = 0
                          have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                          have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                          have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                          have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                          have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                          have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                          have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                          have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                          have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                          have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                          have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                          have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                          exact (Ne.symm e58) (h28.trans h20.symm)
                        · -- col 26 = 1
                          have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                          rcases f3 (col 24) with h24 | h24 | h24
                          · -- col 24 = 0
                            have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                            have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                            have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                            have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                            have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                            have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                            exact (Ne.symm e58) (h28.trans h20.symm)
                          · -- col 24 = 1
                            have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                            have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                            have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                            exact (Ne.symm e72) (h33.trans h32.symm)
                          · exact e61 (h24.trans h27.symm)
                        · exact (Ne.symm e60) (h26.trans h23.symm)
                  · exact e22 (h4.trans h35.symm)
                  · -- col 4 = 2
                    have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
                    rcases f3 (col 6) with h6 | h6 | h6
                    · -- col 6 = 0
                      have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                      have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                      have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                      have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                      have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                      have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                      have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                      rcases f3 (col 0) with h0 | h0 | h0
                      · exact e3 (h0.trans h36.symm)
                      · -- col 0 = 1
                        have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                        have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                        have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                        have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                        have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                        exact e12 (h3.trans h4.symm)
                      · -- col 0 = 2
                        have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                        have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                        have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                        have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                        have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                        have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                        exact e41 (h9.trans h20.symm)
                    · -- col 6 = 1
                      rcases f3 (col 28) with h28 | h28 | h28
                      · -- col 28 = 0
                        have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                        have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                        have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                        have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                        have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                        have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                        have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                        have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                        have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                        have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                        have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                        have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                        have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                        have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                        have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                        have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                        have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                        exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 28 = 1
                        rcases f3 (col 3) with h3 | h3 | h3
                        · -- col 3 = 0
                          rcases f3 (col 0) with h0 | h0 | h0
                          · -- col 0 = 0
                            have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                            rcases f3 (col 24) with h24 | h24 | h24
                            · exact (Ne.symm e1) (h24.trans h0.symm)
                            · -- col 24 = 1
                              have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                              have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                              have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                              have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                              have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                              have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                              have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                              have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                              have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                              have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                              exact (Ne.symm e18) (h23.trans h4.symm)
                            · -- col 24 = 2
                              have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                              have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                              have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                              have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                              have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                              have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                              have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                              have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                              exact (Ne.symm e18) (h23.trans h4.symm)
                          · exact e2 (h0.trans h28.symm)
                          · -- col 0 = 2
                            have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                            have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                            have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                            have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                            have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                            have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                            have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                        · -- col 3 = 1
                          have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                          have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                          have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                          have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                          have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                          rcases f3 (col 24) with h24 | h24 | h24
                          · exact (Ne.symm e1) (h24.trans h0.symm)
                          · -- col 24 = 1
                            have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                            have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                            have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                            have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                          · -- col 24 = 2
                            have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                            have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                        · exact e12 (h3.trans h4.symm)
                      · exact (Ne.symm e20) (h28.trans h4.symm)
                    · exact (Ne.symm e15) (h6.trans h4.symm)
              · exact e52 (h15.trans h18.symm)
              · -- col 15 = 2
                have h1 : col 1 = 1 := force02 h34 h15 e7 e4
                have h17 : col 17 = 0 := force12 h1 h2 (Ne.symm e5) (Ne.symm e9)
                have h21 : col 21 = 0 := force12 h1 h8 (Ne.symm e6) (Ne.symm e38)
                have h25 : col 25 = 1 := force02 h5 h15 (Ne.symm e28) (Ne.symm e53)
                rcases f3 (col 4) with h4 | h4 | h4
                · -- col 4 = 0
                  rcases f3 (col 3) with h3 | h3 | h3
                  · exact e12 (h3.trans h4.symm)
                  · -- col 3 = 1
                    have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                    have h22 : col 22 = 1 := force02 h4 h9 (Ne.symm e17) (Ne.symm e42)
                    have h11 : col 11 = 2 := force01 h13 h22 e43 e44
                    have h23 : col 23 = 1 := force02 h4 h11 (Ne.symm e18) (Ne.symm e45)
                    have h31 : col 31 = 0 := force12 h35 h11 e71 (Ne.symm e46)
                    have h26 : col 26 = 2 := force01 h31 h23 e64 (Ne.symm e60)
                    have h37 : col 37 = 1 := force02 h4 h26 (Ne.symm e24) (Ne.symm e66)
                    rcases f3 (col 19) with h19 | h19 | h19
                    · -- col 19 = 0
                      have h20 : col 20 = 1 := force02 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 2 := force01 h4 h20 (Ne.symm e20) (Ne.symm e58)
                      have h0 : col 0 = 1 := force02 h19 h28 e0 e2
                      have h16 : col 16 = 2 := force01 h4 h20 (Ne.symm e16) e55
                      have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                      have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                      have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                      have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                      have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                      have h27 : col 27 = 1 := force02 h4 h24 (Ne.symm e19) (Ne.symm e61)
                      have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                      exact (Ne.symm e63) (h32.trans h24.symm)
                    · exact (Ne.symm e14) (h19.trans h3.symm)
                    · -- col 19 = 2
                      have h27 : col 27 = 1 := force02 h4 h19 (Ne.symm e19) (Ne.symm e57)
                      rcases f3 (col 0) with h0 | h0 | h0
                      · -- col 0 = 0
                        have h24 : col 24 = 2 := force01 h0 h27 (Ne.symm e1) e61
                        have h29 : col 29 = 0 := force12 h37 h24 e69 (Ne.symm e62)
                        have h32 : col 32 = 1 := force02 h4 h24 (Ne.symm e21) (Ne.symm e63)
                        have h33 : col 33 = 2 := force01 h29 h32 (Ne.symm e67) (Ne.symm e72)
                        exact (Ne.symm e65) (h33.trans h26.symm)
                      · -- col 0 = 1
                        have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                        have h36 : col 36 = 2 := force01 h4 h0 (Ne.symm e23) (Ne.symm e3)
                        have h29 : col 29 = 0 := force12 h37 h36 e69 e68
                        have h33 : col 33 = 1 := force02 h29 h26 (Ne.symm e67) (Ne.symm e65)
                        have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                        have h24 : col 24 = 2 := force01 h29 h0 e62 (Ne.symm e1)
                        have h32 : col 32 = 2 := force01 h4 h33 (Ne.symm e21) e72
                        exact (Ne.symm e63) (h32.trans h24.symm)
                      · exact e0 (h0.trans h19.symm)
                  · -- col 3 = 2
                    have h9 : col 9 = 1 := force02 h13 h3 e40 (Ne.symm e13)
                    have h22 : col 22 = 2 := force01 h4 h9 (Ne.symm e17) (Ne.symm e42)
                    have h11 : col 11 = 1 := force02 h13 h22 e43 e44
                    have h23 : col 23 = 2 := force01 h4 h11 (Ne.symm e18) (Ne.symm e45)
                    rcases f3 (col 27) with h27 | h27 | h27
                    · exact (Ne.symm e19) (h27.trans h4.symm)
                    · -- col 27 = 1
                      have h19 : col 19 = 0 := force12 h27 h3 e57 (Ne.symm e14)
                      have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                      have h28 : col 28 = 1 := force02 h4 h20 (Ne.symm e20) (Ne.symm e58)
                      have h0 : col 0 = 2 := force01 h19 h28 e0 e2
                      have h16 : col 16 = 1 := force02 h4 h20 (Ne.symm e16) e55
                      have h24 : col 24 = 0 := force12 h27 h0 e61 (Ne.symm e1)
                      have h36 : col 36 = 1 := force02 h4 h0 (Ne.symm e23) (Ne.symm e3)
                      have h29 : col 29 = 2 := force01 h24 h36 (Ne.symm e62) e68
                      have h37 : col 37 = 1 := force02 h4 h29 (Ne.symm e24) (Ne.symm e69)
                      have h26 : col 26 = 0 := force12 h37 h23 e66 (Ne.symm e60)
                      have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                      have h33 : col 33 = 1 := force02 h26 h29 (Ne.symm e65) (Ne.symm e67)
                      have h6 : col 6 = 2 := force01 h4 h33 (Ne.symm e15) e31
                      exact e30 (h6.trans h31.symm)
                    · -- col 27 = 2
                      rcases f3 (col 26) with h26 | h26 | h26
                      · -- col 26 = 0
                        have h31 : col 31 = 2 := force01 h26 h11 (Ne.symm e64) (Ne.symm e46)
                        have h6 : col 6 = 1 := force02 h4 h31 (Ne.symm e15) e30
                        have h33 : col 33 = 2 := force01 h26 h6 (Ne.symm e65) (Ne.symm e31)
                        have h32 : col 32 = 1 := force02 h4 h33 (Ne.symm e21) e72
                        have h24 : col 24 = 0 := force12 h32 h27 e63 e61
                        have h29 : col 29 = 1 := force02 h24 h33 (Ne.symm e62) e67
                        have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                        have h37 : col 37 = 2 := force01 h4 h29 (Ne.symm e24) (Ne.symm e69)
                        have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                        have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                        have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                        have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                        exact (Ne.symm e58) (h28.trans h20.symm)
                      · -- col 26 = 1
                        have h37 : col 37 = 2 := force01 h4 h26 (Ne.symm e24) (Ne.symm e66)
                        rcases f3 (col 24) with h24 | h24 | h24
                        · -- col 24 = 0
                          have h29 : col 29 = 1 := force02 h24 h37 (Ne.symm e62) e69
                          have h36 : col 36 = 2 := force01 h4 h29 (Ne.symm e23) (Ne.symm e68)
                          have h0 : col 0 = 1 := force02 h24 h36 e1 e3
                          have h19 : col 19 = 0 := force12 h0 h3 (Ne.symm e0) (Ne.symm e14)
                          have h20 : col 20 = 2 := force01 h19 h9 (Ne.symm e56) (Ne.symm e41)
                          have h28 : col 28 = 2 := force01 h4 h0 (Ne.symm e20) (Ne.symm e2)
                          exact (Ne.symm e58) (h28.trans h20.symm)
                        · -- col 24 = 1
                          have h29 : col 29 = 0 := force12 h24 h37 (Ne.symm e62) e69
                          have h32 : col 32 = 2 := force01 h4 h24 (Ne.symm e21) (Ne.symm e63)
                          have h33 : col 33 = 2 := force01 h29 h26 (Ne.symm e67) (Ne.symm e65)
                          exact (Ne.symm e72) (h33.trans h32.symm)
                        · exact e61 (h24.trans h27.symm)
                      · exact (Ne.symm e60) (h26.trans h23.symm)
                · exact e22 (h4.trans h35.symm)
                · -- col 4 = 2
                  have h16 : col 16 = 1 := force02 h13 h4 (Ne.symm e50) (Ne.symm e16)
                  rcases f3 (col 6) with h6 | h6 | h6
                  · -- col 6 = 0
                    have h31 : col 31 = 2 := force01 h6 h35 (Ne.symm e30) e71
                    have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                    have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                    have h23 : col 23 = 0 := force12 h11 h4 (Ne.symm e45) (Ne.symm e18)
                    have h26 : col 26 = 1 := force02 h23 h31 (Ne.symm e60) e64
                    have h33 : col 33 = 2 := force01 h6 h26 (Ne.symm e31) (Ne.symm e65)
                    have h37 : col 37 = 0 := force12 h26 h4 (Ne.symm e66) (Ne.symm e24)
                    have h29 : col 29 = 1 := force02 h37 h33 e69 e67
                    have h36 : col 36 = 0 := force12 h29 h4 (Ne.symm e68) (Ne.symm e23)
                    rcases f3 (col 0) with h0 | h0 | h0
                    · exact e3 (h0.trans h36.symm)
                    · -- col 0 = 1
                      have h28 : col 28 = 0 := force12 h0 h4 (Ne.symm e2) (Ne.symm e20)
                      have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                      have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                      have h19 : col 19 = 0 := force12 h0 h20 (Ne.symm e0) e56
                      have h27 : col 27 = 1 := force02 h19 h4 (Ne.symm e57) (Ne.symm e19)
                      have h3 : col 3 = 2 := force01 h19 h9 e14 e13
                      exact e12 (h3.trans h4.symm)
                    · -- col 0 = 2
                      have h24 : col 24 = 0 := force12 h29 h0 e62 (Ne.symm e1)
                      have h27 : col 27 = 1 := force02 h24 h4 (Ne.symm e61) (Ne.symm e19)
                      have h32 : col 32 = 1 := force02 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h19 : col 19 = 0 := force12 h27 h0 e57 (Ne.symm e0)
                      have h20 : col 20 = 2 := force01 h19 h16 (Ne.symm e56) (Ne.symm e55)
                      have h3 : col 3 = 1 := force02 h19 h4 e14 e12
                      have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                      exact e41 (h9.trans h20.symm)
                  · -- col 6 = 1
                    rcases f3 (col 28) with h28 | h28 | h28
                    · -- col 28 = 0
                      have h20 : col 20 = 2 := force01 h28 h16 e58 (Ne.symm e55)
                      have h9 : col 9 = 1 := force02 h13 h20 e40 e41
                      have h22 : col 22 = 0 := force12 h9 h4 (Ne.symm e42) (Ne.symm e17)
                      have h3 : col 3 = 0 := force12 h9 h4 e13 e12
                      have h19 : col 19 = 1 := force02 h3 h20 (Ne.symm e14) e56
                      have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                      have h0 : col 0 = 2 := force01 h28 h19 e2 e0
                      have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                      have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                      have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                      have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                      have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                      have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                      have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                      have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                      have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                      have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                      exact (Ne.symm e18) (h23.trans h4.symm)
                    · -- col 28 = 1
                      rcases f3 (col 3) with h3 | h3 | h3
                      · -- col 3 = 0
                        rcases f3 (col 0) with h0 | h0 | h0
                        · -- col 0 = 0
                          have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                          rcases f3 (col 24) with h24 | h24 | h24
                          · exact (Ne.symm e1) (h24.trans h0.symm)
                          · -- col 24 = 1
                            have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                            have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                            have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                            have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                          · -- col 24 = 2
                            have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                            have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                            have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                            have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                            have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                            have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                            have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                            have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                            exact (Ne.symm e18) (h23.trans h4.symm)
                        · exact e2 (h0.trans h28.symm)
                        · -- col 0 = 2
                          have h19 : col 19 = 1 := force02 h3 h0 (Ne.symm e14) (Ne.symm e0)
                          have h27 : col 27 = 0 := force12 h19 h4 (Ne.symm e57) (Ne.symm e19)
                          have h24 : col 24 = 1 := force02 h27 h0 e61 (Ne.symm e1)
                          have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                          have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                          have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                          have h36 : col 36 = 1 := force02 h29 h0 (Ne.symm e68) (Ne.symm e3)
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                      · -- col 3 = 1
                        have h9 : col 9 = 2 := force01 h13 h3 e40 (Ne.symm e13)
                        have h20 : col 20 = 0 := force12 h16 h9 (Ne.symm e55) (Ne.symm e41)
                        have h19 : col 19 = 2 := force01 h20 h3 e56 (Ne.symm e14)
                        have h0 : col 0 = 0 := force12 h28 h19 e2 e0
                        have h36 : col 36 = 1 := force02 h0 h4 (Ne.symm e3) (Ne.symm e23)
                        rcases f3 (col 24) with h24 | h24 | h24
                        · exact (Ne.symm e1) (h24.trans h0.symm)
                        · -- col 24 = 1
                          have h27 : col 27 = 0 := force12 h24 h4 (Ne.symm e61) (Ne.symm e19)
                          have h32 : col 32 = 0 := force12 h24 h4 (Ne.symm e63) (Ne.symm e21)
                          have h33 : col 33 = 2 := force01 h32 h6 (Ne.symm e72) (Ne.symm e31)
                          have h29 : col 29 = 0 := force12 h24 h33 (Ne.symm e62) e67
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                        · -- col 24 = 2
                          have h29 : col 29 = 0 := force12 h36 h24 e68 (Ne.symm e62)
                          have h33 : col 33 = 2 := force01 h29 h6 (Ne.symm e67) (Ne.symm e31)
                          have h37 : col 37 = 1 := force02 h29 h4 (Ne.symm e69) (Ne.symm e24)
                          have h26 : col 26 = 0 := force12 h37 h33 e66 e65
                          have h31 : col 31 = 2 := force01 h26 h6 (Ne.symm e64) (Ne.symm e30)
                          have h11 : col 11 = 1 := force02 h13 h31 e43 e46
                          have h22 : col 22 = 0 := force12 h11 h4 (Ne.symm e44) (Ne.symm e17)
                          have h23 : col 23 = 2 := force01 h26 h11 e60 (Ne.symm e45)
                          exact (Ne.symm e18) (h23.trans h4.symm)
                      · exact e12 (h3.trans h4.symm)
                    · exact (Ne.symm e20) (h28.trans h4.symm)
                  · exact (Ne.symm e15) (h6.trans h4.symm)
          · -- col 5 = 1
            have h10 : col 10 = 0 := force12 h5 h7 (Ne.symm e25) (Ne.symm e32)
            have h18 : col 18 = 0 := force12 h5 h7 (Ne.symm e27) (Ne.symm e34)
            have h15 : col 15 = 2 := force01 h18 h30 e52 e54
            have h25 : col 25 = 0 := force12 h5 h15 (Ne.symm e28) (Ne.symm e53)
            have h21 : col 21 = 1 := force02 h25 h8 e59 (Ne.symm e38)
            have h1 : col 1 = 0 := force12 h21 h15 e6 e4
            have h17 : col 17 = 1 := force02 h1 h7 (Ne.symm e5) (Ne.symm e33)
            have h34 : col 34 = 2 := force01 h1 h14 (Ne.symm e7) (Ne.symm e51)
            have h2 : col 2 = 2 := force01 h10 h17 e8 e9
            exact e10 (h2.trans h34.symm)
          · exact e26 (h5.trans h12.symm)
      · exact (Ne.symm e39) (h30.trans h8.symm)

end PEqualNP.Outside.L_lib_27459_aux

theorem PEqualNP.Outside.L_lib_27459 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 19), (0, 24), (0, 28), (0, 36), (1, 15), (1, 17), (1, 21), (1, 34), (2, 10), (2, 17), (2, 34), (2, 35), (3, 4), (3, 9), (3, 19), (4, 6), (4, 16), (4, 22), (4, 23), (4, 27), (4, 28), (4, 32), (4, 35), (4, 36), (4, 37), (5, 10), (5, 12), (5, 18), (5, 25), (5, 35), (6, 31), (6, 33), (7, 10), (7, 17), (7, 18), (7, 30), (8, 14), (8, 17), (8, 21), (8, 30), (9, 13), (9, 20), (9, 22), (11, 13), (11, 22), (11, 23), (11, 31), (12, 14), (12, 21), (13, 14), (13, 16), (14, 34), (15, 18), (15, 25), (15, 30), (16, 20), (19, 20), (19, 27), (20, 28), (21, 25), (23, 26), (24, 27), (24, 29), (24, 32), (26, 31), (26, 33), (26, 37), (29, 33), (29, 36), (29, 37), (30, 34), (31, 35), (32, 33)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  obtain ⟨s0, s1, si⟩ := PEqualNP.Outside.L_lib_27459_aux.sp (col 13) (col 14) (h (13, 14) (by simp))
  exact PEqualNP.Outside.L_lib_27459_aux.main
    (fun v => PEqualNP.Outside.L_lib_27459_aux.sf (col 13) (col 14) (col v)) s0 s1
    (fun hh => h (0, 19) (by simp) (si _ _ hh))
    (fun hh => h (0, 24) (by simp) (si _ _ hh))
    (fun hh => h (0, 28) (by simp) (si _ _ hh))
    (fun hh => h (0, 36) (by simp) (si _ _ hh))
    (fun hh => h (1, 15) (by simp) (si _ _ hh))
    (fun hh => h (1, 17) (by simp) (si _ _ hh))
    (fun hh => h (1, 21) (by simp) (si _ _ hh))
    (fun hh => h (1, 34) (by simp) (si _ _ hh))
    (fun hh => h (2, 10) (by simp) (si _ _ hh))
    (fun hh => h (2, 17) (by simp) (si _ _ hh))
    (fun hh => h (2, 34) (by simp) (si _ _ hh))
    (fun hh => h (2, 35) (by simp) (si _ _ hh))
    (fun hh => h (3, 4) (by simp) (si _ _ hh))
    (fun hh => h (3, 9) (by simp) (si _ _ hh))
    (fun hh => h (3, 19) (by simp) (si _ _ hh))
    (fun hh => h (4, 6) (by simp) (si _ _ hh))
    (fun hh => h (4, 16) (by simp) (si _ _ hh))
    (fun hh => h (4, 22) (by simp) (si _ _ hh))
    (fun hh => h (4, 23) (by simp) (si _ _ hh))
    (fun hh => h (4, 27) (by simp) (si _ _ hh))
    (fun hh => h (4, 28) (by simp) (si _ _ hh))
    (fun hh => h (4, 32) (by simp) (si _ _ hh))
    (fun hh => h (4, 35) (by simp) (si _ _ hh))
    (fun hh => h (4, 36) (by simp) (si _ _ hh))
    (fun hh => h (4, 37) (by simp) (si _ _ hh))
    (fun hh => h (5, 10) (by simp) (si _ _ hh))
    (fun hh => h (5, 12) (by simp) (si _ _ hh))
    (fun hh => h (5, 18) (by simp) (si _ _ hh))
    (fun hh => h (5, 25) (by simp) (si _ _ hh))
    (fun hh => h (5, 35) (by simp) (si _ _ hh))
    (fun hh => h (6, 31) (by simp) (si _ _ hh))
    (fun hh => h (6, 33) (by simp) (si _ _ hh))
    (fun hh => h (7, 10) (by simp) (si _ _ hh))
    (fun hh => h (7, 17) (by simp) (si _ _ hh))
    (fun hh => h (7, 18) (by simp) (si _ _ hh))
    (fun hh => h (7, 30) (by simp) (si _ _ hh))
    (fun hh => h (8, 14) (by simp) (si _ _ hh))
    (fun hh => h (8, 17) (by simp) (si _ _ hh))
    (fun hh => h (8, 21) (by simp) (si _ _ hh))
    (fun hh => h (8, 30) (by simp) (si _ _ hh))
    (fun hh => h (9, 13) (by simp) (si _ _ hh))
    (fun hh => h (9, 20) (by simp) (si _ _ hh))
    (fun hh => h (9, 22) (by simp) (si _ _ hh))
    (fun hh => h (11, 13) (by simp) (si _ _ hh))
    (fun hh => h (11, 22) (by simp) (si _ _ hh))
    (fun hh => h (11, 23) (by simp) (si _ _ hh))
    (fun hh => h (11, 31) (by simp) (si _ _ hh))
    (fun hh => h (12, 14) (by simp) (si _ _ hh))
    (fun hh => h (12, 21) (by simp) (si _ _ hh))
    (fun hh => h (13, 14) (by simp) (si _ _ hh))
    (fun hh => h (13, 16) (by simp) (si _ _ hh))
    (fun hh => h (14, 34) (by simp) (si _ _ hh))
    (fun hh => h (15, 18) (by simp) (si _ _ hh))
    (fun hh => h (15, 25) (by simp) (si _ _ hh))
    (fun hh => h (15, 30) (by simp) (si _ _ hh))
    (fun hh => h (16, 20) (by simp) (si _ _ hh))
    (fun hh => h (19, 20) (by simp) (si _ _ hh))
    (fun hh => h (19, 27) (by simp) (si _ _ hh))
    (fun hh => h (20, 28) (by simp) (si _ _ hh))
    (fun hh => h (21, 25) (by simp) (si _ _ hh))
    (fun hh => h (23, 26) (by simp) (si _ _ hh))
    (fun hh => h (24, 27) (by simp) (si _ _ hh))
    (fun hh => h (24, 29) (by simp) (si _ _ hh))
    (fun hh => h (24, 32) (by simp) (si _ _ hh))
    (fun hh => h (26, 31) (by simp) (si _ _ hh))
    (fun hh => h (26, 33) (by simp) (si _ _ hh))
    (fun hh => h (26, 37) (by simp) (si _ _ hh))
    (fun hh => h (29, 33) (by simp) (si _ _ hh))
    (fun hh => h (29, 36) (by simp) (si _ _ hh))
    (fun hh => h (29, 37) (by simp) (si _ _ hh))
    (fun hh => h (30, 34) (by simp) (si _ _ hh))
    (fun hh => h (31, 35) (by simp) (si _ _ hh))
    (fun hh => h (32, 33) (by simp) (si _ _ hh))
