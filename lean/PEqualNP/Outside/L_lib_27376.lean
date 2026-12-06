import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27376_aux

theorem F (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

theorem main (col : ℕ → Fin 3) (c5 : col 5 = 0) (c13 : col 13 = 1) (c22 : col 22 = 2)
    (e0 : col 0 ≠ col 2)
    (e1 : col 0 ≠ col 9)
    (e2 : col 0 ≠ col 12)
    (e3 : col 1 ≠ col 2)
    (e4 : col 1 ≠ col 3)
    (e5 : col 1 ≠ col 19)
    (e6 : col 1 ≠ col 25)
    (e7 : col 1 ≠ col 27)
    (e8 : col 2 ≠ col 10)
    (e9 : col 2 ≠ col 11)
    (e10 : col 2 ≠ col 15)
    (e11 : col 2 ≠ col 16)
    (e12 : col 2 ≠ col 20)
    (e13 : col 2 ≠ col 23)
    (e14 : col 2 ≠ col 24)
    (e15 : col 3 ≠ col 27)
    (e16 : col 4 ≠ col 11)
    (e17 : col 4 ≠ col 23)
    (e18 : col 4 ≠ col 28)
    (e19 : col 4 ≠ col 29)
    (e20 : col 5 ≠ col 13)
    (e21 : col 5 ≠ col 22)
    (e22 : col 6 ≠ col 8)
    (e23 : col 6 ≠ col 10)
    (e24 : col 6 ≠ col 16)
    (e25 : col 6 ≠ col 18)
    (e26 : col 7 ≠ col 11)
    (e27 : col 7 ≠ col 14)
    (e28 : col 7 ≠ col 20)
    (e29 : col 7 ≠ col 29)
    (e30 : col 8 ≠ col 26)
    (e31 : col 8 ≠ col 30)
    (e32 : col 8 ≠ col 31)
    (e33 : col 9 ≠ col 14)
    (e34 : col 9 ≠ col 20)
    (e35 : col 9 ≠ col 31)
    (e36 : col 10 ≠ col 30)
    (e37 : col 12 ≠ col 24)
    (e38 : col 12 ≠ col 26)
    (e39 : col 12 ≠ col 31)
    (e40 : col 13 ≠ col 22)
    (e41 : col 14 ≠ col 17)
    (e42 : col 14 ≠ col 18)
    (e43 : col 15 ≠ col 21)
    (e44 : col 15 ≠ col 25)
    (e45 : col 16 ≠ col 19)
    (e46 : col 17 ≠ col 19)
    (e47 : col 17 ≠ col 25)
    (e48 : col 17 ≠ col 29)
    (e49 : col 18 ≠ col 19)
    (e50 : col 18 ≠ col 31)
    (e51 : col 21 ≠ col 22)
    (e52 : col 21 ≠ col 24)
    (e53 : col 21 ≠ col 26)
    (e54 : col 22 ≠ col 25)
    (e55 : col 22 ≠ col 28)
    (e56 : col 22 ≠ col 29)
    (e57 : col 23 ≠ col 30)
    (e58 : col 26 ≠ col 28)
    (e59 : col 28 ≠ col 30)
    : False := by
  rcases F (col 21) with c21|c21|c21
  rcases F (col 25) with c25|c25|c25
  rcases F (col 1) with c1|c1|c1
  exact e6 (c1.trans c25.symm)
  rcases F (col 2) with c2|c2|c2
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e2 (c0.trans c12.symm)
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  exact e34 (c9.trans c20.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e2 (c0.trans c12.symm)
  exact e30 (c8.trans c26.symm)
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e34 (c9.trans c20.symm)
  exact e27 (c7.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  exact e5 (c1.trans c19.symm)
  exact e45 (c16.trans c19.symm)
  exact e23 (c6.trans c10.symm)
  exact e57 (c23.trans c30.symm)
  exact e26 (c7.trans c11.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e17 (c4.trans c23.symm)
  exact e1 (c0.trans c9.symm)
  exact e28 (c7.trans c20.symm)
  exact e41 (c14.trans c17.symm)
  exact e27 (c7.trans c14.symm)
  exact e16 (c4.trans c11.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 14) with c14|c14|c14
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e2 (c0.trans c12.symm)
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e2 (c0.trans c12.symm)
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e23 (c6.trans c10.symm)
  exact e57 (c23.trans c30.symm)
  exact e34 (c9.trans c20.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  exact e38 (c12.trans c26.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e17 (c4.trans c23.symm)
  exact e1 (c0.trans c9.symm)
  exact e28 (c7.trans c20.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e16 (c4.trans c11.symm)
  exact e17 (c4.trans c23.symm)
  exact e48 (c17.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e17 (c4.trans c23.symm)
  exact e28 (c7.trans c20.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e30 (c8.trans c26.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e17 (c4.trans c23.symm)
  exact e48 (c17.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e30 (c8.trans c26.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e17 (c4.trans c23.symm)
  exact e28 (c7.trans c20.symm)
  exact e26 (c7.trans c11.symm)
  exact e25 (c6.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e3 (c1.trans c2.symm)
  rcases F (col 24) with c24|c24|c24
  exact e52 (c21.trans c24.symm)
  rcases F (col 15) with c15|c15|c15
  exact e43 (c15.trans c21.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e24 (c6.trans c16.symm)
  exact e25 (c6.trans c18.symm)
  exact e11 (c2.trans c16.symm)
  exact e9 (c2.trans c11.symm)
  exact e50 (c18.trans c31.symm)
  exact e41 (c14.trans c17.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e24 (c6.trans c16.symm)
  exact e25 (c6.trans c18.symm)
  exact e11 (c2.trans c16.symm)
  exact e50 (c18.trans c31.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e27 (c7.trans c14.symm)
  exact e12 (c2.trans c20.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e33 (c9.trans c14.symm)
  exact e46 (c17.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e33 (c9.trans c14.symm)
  exact e50 (c18.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e33 (c9.trans c14.symm)
  exact e46 (c17.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  exact e22 (c6.trans c8.symm)
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e35 (c9.trans c31.symm)
  exact e0 (c0.trans c2.symm)
  exact e37 (c12.trans c24.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 4) with c4|c4|c4
  exact e18 (c4.trans c28.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  rcases F (col 23) with c23|c23|c23
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 7) with c7|c7|c7
  exact e26 (c7.trans c11.symm)
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e27 (c7.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 7) with c7|c7|c7
  exact e26 (c7.trans c11.symm)
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e27 (c7.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  exact e46 (c17.trans c19.symm)
  exact e50 (c18.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  exact e39 (c12.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 7) with c7|c7|c7
  exact e26 (c7.trans c11.symm)
  rcases F (col 31) with c31|c31|c31
  exact e50 (c18.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  exact e32 (c8.trans c31.symm)
  exact e27 (c7.trans c14.symm)
  exact e46 (c17.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  exact e22 (c6.trans c8.symm)
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  exact e31 (c8.trans c30.symm)
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e16 (c4.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  exact e19 (c4.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e19 (c4.trans c29.symm)
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e19 (c4.trans c29.symm)
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  exact e46 (c17.trans c19.symm)
  exact e50 (c18.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  exact e39 (c12.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 31) with c31|c31|c31
  exact e50 (c18.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  exact e32 (c8.trans c31.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e19 (c4.trans c29.symm)
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  exact e22 (c6.trans c8.symm)
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e10 (c2.trans c15.symm)
  exact e14 (c2.trans c24.symm)
  rcases F (col 2) with c2|c2|c2
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 29) with c29|c29|c29
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e2 (c0.trans c12.symm)
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  exact e34 (c9.trans c20.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e2 (c0.trans c12.symm)
  exact e30 (c8.trans c26.symm)
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e34 (c9.trans c20.symm)
  exact e27 (c7.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  exact e23 (c6.trans c10.symm)
  exact e57 (c23.trans c30.symm)
  exact e26 (c7.trans c11.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e17 (c4.trans c23.symm)
  exact e1 (c0.trans c9.symm)
  exact e28 (c7.trans c20.symm)
  exact e41 (c14.trans c17.symm)
  exact e27 (c7.trans c14.symm)
  exact e16 (c4.trans c11.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e2 (c0.trans c12.symm)
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e2 (c0.trans c12.symm)
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e23 (c6.trans c10.symm)
  exact e57 (c23.trans c30.symm)
  exact e34 (c9.trans c20.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  exact e38 (c12.trans c26.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e17 (c4.trans c23.symm)
  exact e1 (c0.trans c9.symm)
  exact e28 (c7.trans c20.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 31) with c31|c31|c31
  exact e50 (c18.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e30 (c8.trans c26.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  exact e25 (c6.trans c18.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e36 (c10.trans c30.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e36 (c10.trans c30.symm)
  exact e35 (c9.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e34 (c9.trans c20.symm)
  exact e1 (c0.trans c9.symm)
  exact e16 (c4.trans c11.symm)
  exact e17 (c4.trans c23.symm)
  exact e48 (c17.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 31) with c31|c31|c31
  exact e50 (c18.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e30 (c8.trans c26.symm)
  exact e29 (c7.trans c29.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  exact e25 (c6.trans c18.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e17 (c4.trans c23.symm)
  exact e28 (c7.trans c20.symm)
  exact e26 (c7.trans c11.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 24) with c24|c24|c24
  exact e52 (c21.trans c24.symm)
  exact e14 (c2.trans c24.symm)
  rcases F (col 15) with c15|c15|c15
  exact e43 (c15.trans c21.symm)
  exact e10 (c2.trans c15.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 6) with c6|c6|c6
  exact e25 (c6.trans c18.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e41 (c14.trans c17.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  exact e18 (c4.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  exact e57 (c23.trans c30.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e55 (c22.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e32 (c8.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  exact e24 (c6.trans c16.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e42 (c14.trans c18.symm)
  exact e46 (c17.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e5 (c1.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e57 (c23.trans c30.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e16 (c4.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  exact e33 (c9.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e56 (c22.trans c29.symm)
  exact e18 (c4.trans c28.symm)
  exact e17 (c4.trans c23.symm)
  exact e55 (c22.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 30) with c30|c30|c30
  exact e36 (c10.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e5 (c1.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e32 (c8.trans c31.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e48 (c17.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e28 (c7.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e41 (c14.trans c17.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e48 (c17.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e28 (c7.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e41 (c14.trans c17.symm)
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e5 (c1.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 23) with c23|c23|c23
  exact e57 (c23.trans c30.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e16 (c4.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e41 (c14.trans c17.symm)
  exact e29 (c7.trans c29.symm)
  exact e26 (c7.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  exact e18 (c4.trans c28.symm)
  exact e17 (c4.trans c23.symm)
  exact e55 (c22.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 30) with c30|c30|c30
  exact e36 (c10.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e50 (c18.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e48 (c17.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e28 (c7.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e41 (c14.trans c17.symm)
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e5 (c1.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e30 (c8.trans c26.symm)
  exact e37 (c12.trans c24.symm)
  exact e3 (c1.trans c2.symm)
  rcases F (col 15) with c15|c15|c15
  exact e43 (c15.trans c21.symm)
  exact e44 (c15.trans c25.symm)
  rcases F (col 2) with c2|c2|c2
  rcases F (col 1) with c1|c1|c1
  exact e3 (c1.trans c2.symm)
  exact e6 (c1.trans c25.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 19) with c19|c19|c19
  exact e46 (c17.trans c19.symm)
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e30 (c8.trans c26.symm)
  exact e24 (c6.trans c16.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e24 (c6.trans c16.symm)
  exact e17 (c4.trans c23.symm)
  exact e16 (c4.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  exact e5 (c1.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e2 (c0.trans c12.symm)
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e2 (c0.trans c12.symm)
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e23 (c6.trans c10.symm)
  exact e57 (c23.trans c30.symm)
  exact e34 (c9.trans c20.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  exact e38 (c12.trans c26.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e17 (c4.trans c23.symm)
  exact e1 (c0.trans c9.symm)
  exact e28 (c7.trans c20.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 31) with c31|c31|c31
  exact e50 (c18.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e30 (c8.trans c26.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  exact e25 (c6.trans c18.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e36 (c10.trans c30.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e36 (c10.trans c30.symm)
  exact e35 (c9.trans c31.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e34 (c9.trans c20.symm)
  exact e1 (c0.trans c9.symm)
  exact e16 (c4.trans c11.symm)
  exact e17 (c4.trans c23.symm)
  exact e48 (c17.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 31) with c31|c31|c31
  exact e50 (c18.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e30 (c8.trans c26.symm)
  exact e29 (c7.trans c29.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  exact e25 (c6.trans c18.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e24 (c6.trans c16.symm)
  exact e5 (c1.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 12) with c12|c12|c12
  exact e39 (c12.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e1 (c0.trans c9.symm)
  exact e38 (c12.trans c26.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  exact e58 (c26.trans c28.symm)
  exact e18 (c4.trans c28.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e17 (c4.trans c23.symm)
  exact e28 (c7.trans c20.symm)
  exact e26 (c7.trans c11.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 24) with c24|c24|c24
  exact e52 (c21.trans c24.symm)
  exact e14 (c2.trans c24.symm)
  rcases F (col 1) with c1|c1|c1
  rcases F (col 12) with c12|c12|c12
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  exact e23 (c6.trans c10.symm)
  exact e30 (c8.trans c26.symm)
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e56 (c22.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 16) with c16|c16|c16
  rcases F (col 14) with c14|c14|c14
  rcases F (col 17) with c17|c17|c17
  exact e41 (c14.trans c17.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e56 (c22.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 30) with c30|c30|c30
  exact e36 (c10.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  rcases F (col 23) with c23|c23|c23
  rcases F (col 4) with c4|c4|c4
  exact e17 (c4.trans c23.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e19 (c4.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 7) with c7|c7|c7
  exact e26 (c7.trans c11.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e27 (c7.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e29 (c7.trans c29.symm)
  exact e19 (c4.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 17) with c17|c17|c17
  exact e41 (c14.trans c17.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e32 (c8.trans c31.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e56 (c22.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e35 (c9.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 16) with c16|c16|c16
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 17) with c17|c17|c17
  exact e41 (c14.trans c17.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e56 (c22.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e35 (c9.trans c31.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 23) with c23|c23|c23
  exact e57 (c23.trans c30.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e16 (c4.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e42 (c14.trans c18.symm)
  exact e29 (c7.trans c29.symm)
  exact e26 (c7.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  exact e18 (c4.trans c28.symm)
  exact e17 (c4.trans c23.symm)
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e45 (c16.trans c19.symm)
  exact e55 (c22.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 30) with c30|c30|c30
  exact e36 (c10.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  rcases F (col 23) with c23|c23|c23
  rcases F (col 4) with c4|c4|c4
  exact e17 (c4.trans c23.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 31) with c31|c31|c31
  exact e50 (c18.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e41 (c14.trans c17.symm)
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e46 (c17.trans c19.symm)
  exact e19 (c4.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 7) with c7|c7|c7
  exact e26 (c7.trans c11.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e27 (c7.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e29 (c7.trans c29.symm)
  exact e19 (c4.trans c29.symm)
  rcases F (col 20) with c20|c20|c20
  rcases F (col 9) with c9|c9|c9
  exact e34 (c9.trans c20.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 17) with c17|c17|c17
  exact e41 (c14.trans c17.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 17) with c17|c17|c17
  exact e41 (c14.trans c17.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e27 (c7.trans c14.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e30 (c8.trans c26.symm)
  exact e37 (c12.trans c24.symm)
  exact e3 (c1.trans c2.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e58 (c26.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  exact e23 (c6.trans c10.symm)
  exact e30 (c8.trans c26.symm)
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 19) with c19|c19|c19
  exact e46 (c17.trans c19.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e5 (c1.trans c19.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e56 (c22.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e56 (c22.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e5 (c1.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e57 (c23.trans c30.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e16 (c4.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  exact e48 (c17.trans c29.symm)
  exact e18 (c4.trans c28.symm)
  exact e17 (c4.trans c23.symm)
  exact e55 (c22.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e33 (c9.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 30) with c30|c30|c30
  exact e36 (c10.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e56 (c22.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e5 (c1.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e32 (c8.trans c31.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 26) with c26|c26|c26
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e56 (c22.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e35 (c9.trans c31.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e56 (c22.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e35 (c9.trans c31.symm)
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e5 (c1.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 28) with c28|c28|c28
  exact e59 (c28.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 23) with c23|c23|c23
  exact e57 (c23.trans c30.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e16 (c4.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 19) with c19|c19|c19
  exact e46 (c17.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 19) with c19|c19|c19
  exact e46 (c17.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e42 (c14.trans c18.symm)
  exact e34 (c9.trans c20.symm)
  exact e29 (c7.trans c29.symm)
  exact e26 (c7.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  exact e18 (c4.trans c28.symm)
  exact e17 (c4.trans c23.symm)
  exact e55 (c22.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 30) with c30|c30|c30
  exact e36 (c10.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  rcases F (col 19) with c19|c19|c19
  exact e45 (c16.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 31) with c31|c31|c31
  exact e50 (c18.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 4) with c4|c4|c4
  exact e17 (c4.trans c23.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e41 (c14.trans c17.symm)
  exact e19 (c4.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 7) with c7|c7|c7
  exact e26 (c7.trans c11.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  exact e29 (c7.trans c29.symm)
  exact e19 (c4.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 20) with c20|c20|c20
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  exact e27 (c7.trans c14.symm)
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e5 (c1.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  exact e30 (c8.trans c26.symm)
  exact e37 (c12.trans c24.symm)
  exact e10 (c2.trans c15.symm)
  exact e54 (c22.trans c25.symm)
  rcases F (col 25) with c25|c25|c25
  rcases F (col 15) with c15|c15|c15
  exact e44 (c15.trans c25.symm)
  exact e43 (c15.trans c21.symm)
  rcases F (col 2) with c2|c2|c2
  rcases F (col 24) with c24|c24|c24
  exact e14 (c2.trans c24.symm)
  exact e52 (c21.trans c24.symm)
  rcases F (col 1) with c1|c1|c1
  exact e3 (c1.trans c2.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 4) with c4|c4|c4
  exact e18 (c4.trans c28.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e27 (c7.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  exact e26 (c7.trans c11.symm)
  exact e19 (c4.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e17 (c4.trans c23.symm)
  exact e50 (c18.trans c31.symm)
  exact e5 (c1.trans c19.symm)
  exact e45 (c16.trans c19.symm)
  exact e59 (c28.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  exact e29 (c7.trans c29.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e25 (c6.trans c18.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e56 (c22.trans c29.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e19 (c4.trans c29.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e27 (c7.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e27 (c7.trans c14.symm)
  exact e50 (c18.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e28 (c7.trans c20.symm)
  exact e16 (c4.trans c11.symm)
  exact e57 (c23.trans c30.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 26) with c26|c26|c26
  exact e30 (c8.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e56 (c22.trans c29.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e19 (c4.trans c29.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e27 (c7.trans c14.symm)
  exact e16 (c4.trans c11.symm)
  exact e57 (c23.trans c30.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  exact e23 (c6.trans c10.symm)
  exact e31 (c8.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  exact e1 (c0.trans c9.symm)
  exact e37 (c12.trans c24.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 4) with c4|c4|c4
  exact e18 (c4.trans c28.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  exact e34 (c9.trans c20.symm)
  exact e26 (c7.trans c11.symm)
  exact e19 (c4.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e17 (c4.trans c23.symm)
  exact e59 (c28.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  exact e29 (c7.trans c29.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e56 (c22.trans c29.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  exact e19 (c4.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e27 (c7.trans c14.symm)
  exact e16 (c4.trans c11.symm)
  exact e57 (c23.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 9) with c9|c9|c9
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e48 (c17.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e48 (c17.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 26) with c26|c26|c26
  exact e30 (c8.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 4) with c4|c4|c4
  exact e18 (c4.trans c28.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  exact e19 (c4.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  exact e17 (c4.trans c23.symm)
  exact e59 (c28.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e36 (c10.trans c30.symm)
  exact e41 (c14.trans c17.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e16 (c4.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  exact e25 (c6.trans c18.symm)
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e46 (c17.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  exact e25 (c6.trans c18.symm)
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e42 (c14.trans c18.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  exact e41 (c14.trans c17.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  exact e23 (c6.trans c10.symm)
  exact e31 (c8.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  exact e1 (c0.trans c9.symm)
  exact e37 (c12.trans c24.symm)
  rcases F (col 1) with c1|c1|c1
  exact e6 (c1.trans c25.symm)
  exact e3 (c1.trans c2.symm)
  rcases F (col 17) with c17|c17|c17
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 29) with c29|c29|c29
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  exact e41 (c14.trans c17.symm)
  exact e42 (c14.trans c18.symm)
  exact e22 (c6.trans c8.symm)
  exact e30 (c8.trans c26.symm)
  exact e24 (c6.trans c16.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 23) with c23|c23|c23
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 8) with c8|c8|c8
  rcases F (col 26) with c26|c26|c26
  exact e30 (c8.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e41 (c14.trans c17.symm)
  exact e42 (c14.trans c18.symm)
  exact e24 (c6.trans c16.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e48 (c17.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e35 (c9.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 11) with c11|c11|c11
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  rcases F (col 20) with c20|c20|c20
  rcases F (col 12) with c12|c12|c12
  exact e2 (c0.trans c12.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e31 (c8.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 20) with c20|c20|c20
  rcases F (col 4) with c4|c4|c4
  exact e16 (c4.trans c11.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e35 (c9.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e19 (c4.trans c29.symm)
  exact e29 (c7.trans c29.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 26) with c26|c26|c26
  exact e30 (c8.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e25 (c6.trans c18.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  exact e32 (c8.trans c31.symm)
  exact e23 (c6.trans c10.symm)
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  exact e33 (c9.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e48 (c17.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 20) with c20|c20|c20
  rcases F (col 9) with c9|c9|c9
  exact e34 (c9.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  rcases F (col 4) with c4|c4|c4
  exact e16 (c4.trans c11.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 12) with c12|c12|c12
  exact e2 (c0.trans c12.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e25 (c6.trans c18.symm)
  exact e30 (c8.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 12) with c12|c12|c12
  exact e2 (c0.trans c12.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e31 (c8.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  exact e41 (c14.trans c17.symm)
  exact e10 (c2.trans c15.symm)
  rcases F (col 1) with c1|c1|c1
  rcases F (col 2) with c2|c2|c2
  exact e3 (c1.trans c2.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 11) with c11|c11|c11
  exact e16 (c4.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 12) with c12|c12|c12
  exact e38 (c12.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  exact e42 (c14.trans c18.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 9) with c9|c9|c9
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  exact e38 (c12.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  exact e34 (c9.trans c20.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e23 (c6.trans c10.symm)
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  exact e29 (c7.trans c29.symm)
  exact e26 (c7.trans c11.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 7) with c7|c7|c7
  exact e26 (c7.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  rcases F (col 20) with c20|c20|c20
  rcases F (col 9) with c9|c9|c9
  exact e34 (c9.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  rcases F (col 23) with c23|c23|c23
  rcases F (col 12) with c12|c12|c12
  exact e2 (c0.trans c12.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e31 (c8.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e27 (c7.trans c14.symm)
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 20) with c20|c20|c20
  rcases F (col 4) with c4|c4|c4
  exact e16 (c4.trans c11.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  exact e30 (c8.trans c26.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 11) with c11|c11|c11
  rcases F (col 8) with c8|c8|c8
  rcases F (col 26) with c26|c26|c26
  exact e30 (c8.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 20) with c20|c20|c20
  rcases F (col 4) with c4|c4|c4
  exact e16 (c4.trans c11.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  exact e30 (c8.trans c26.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 8) with c8|c8|c8
  rcases F (col 26) with c26|c26|c26
  exact e30 (c8.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  exact e32 (c8.trans c31.symm)
  exact e23 (c6.trans c10.symm)
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  exact e33 (c9.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e48 (c17.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 20) with c20|c20|c20
  rcases F (col 9) with c9|c9|c9
  exact e34 (c9.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  rcases F (col 4) with c4|c4|c4
  exact e16 (c4.trans c11.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 12) with c12|c12|c12
  exact e2 (c0.trans c12.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e25 (c6.trans c18.symm)
  exact e30 (c8.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 12) with c12|c12|c12
  exact e2 (c0.trans c12.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e31 (c8.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  exact e41 (c14.trans c17.symm)
  exact e46 (c17.trans c19.symm)
  rcases F (col 24) with c24|c24|c24
  rcases F (col 15) with c15|c15|c15
  rcases F (col 12) with c12|c12|c12
  exact e37 (c12.trans c24.symm)
  rcases F (col 0) with c0|c0|c0
  rcases F (col 9) with c9|c9|c9
  exact e1 (c0.trans c9.symm)
  rcases F (col 20) with c20|c20|c20
  rcases F (col 7) with c7|c7|c7
  exact e28 (c7.trans c20.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 11) with c11|c11|c11
  rcases F (col 16) with c16|c16|c16
  rcases F (col 6) with c6|c6|c6
  exact e24 (c6.trans c16.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e25 (c6.trans c18.symm)
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e27 (c7.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e46 (c17.trans c19.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 17) with c17|c17|c17
  exact e41 (c14.trans c17.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 16) with c16|c16|c16
  rcases F (col 6) with c6|c6|c6
  exact e24 (c6.trans c16.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e25 (c6.trans c18.symm)
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  exact e46 (c17.trans c19.symm)
  exact e33 (c9.trans c14.symm)
  exact e27 (c7.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e33 (c9.trans c14.symm)
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 17) with c17|c17|c17
  exact e41 (c14.trans c17.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e46 (c17.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e33 (c9.trans c14.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  exact e33 (c9.trans c14.symm)
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  exact e8 (c2.trans c10.symm)
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 29) with c29|c29|c29
  exact e19 (c4.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e16 (c4.trans c11.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  rcases F (col 8) with c8|c8|c8
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e26 (c7.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  exact e49 (c18.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e26 (c7.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 31) with c31|c31|c31
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  exact e50 (c18.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  exact e26 (c7.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  exact e8 (c2.trans c10.symm)
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e13 (c2.trans c23.symm)
  exact e9 (c2.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  exact e18 (c4.trans c28.symm)
  rcases F (col 8) with c8|c8|c8
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e19 (c4.trans c29.symm)
  exact e33 (c9.trans c14.symm)
  exact e49 (c18.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e8 (c2.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e19 (c4.trans c29.symm)
  exact e33 (c9.trans c14.symm)
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 16) with c16|c16|c16
  exact e24 (c6.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  exact e5 (c1.trans c19.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 31) with c31|c31|c31
  rcases F (col 9) with c9|c9|c9
  exact e35 (c9.trans c31.symm)
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  exact e50 (c18.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  exact e19 (c4.trans c29.symm)
  exact e49 (c18.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  exact e46 (c17.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  exact e8 (c2.trans c10.symm)
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e43 (c15.trans c21.symm)
  exact e10 (c2.trans c15.symm)
  exact e52 (c21.trans c24.symm)
  exact e14 (c2.trans c24.symm)
  exact e6 (c1.trans c25.symm)
  rcases F (col 2) with c2|c2|c2
  rcases F (col 24) with c24|c24|c24
  exact e14 (c2.trans c24.symm)
  exact e52 (c21.trans c24.symm)
  rcases F (col 15) with c15|c15|c15
  exact e10 (c2.trans c15.symm)
  exact e43 (c15.trans c21.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 4) with c4|c4|c4
  exact e18 (c4.trans c28.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e50 (c18.trans c31.symm)
  exact e27 (c7.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e26 (c7.trans c11.symm)
  exact e19 (c4.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e17 (c4.trans c23.symm)
  exact e59 (c28.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e25 (c6.trans c18.symm)
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 31) with c31|c31|c31
  exact e39 (c12.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  exact e35 (c9.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e25 (c6.trans c18.symm)
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e30 (c8.trans c26.symm)
  rcases F (col 0) with c0|c0|c0
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 26) with c26|c26|c26
  exact e30 (c8.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 19) with c19|c19|c19
  exact e49 (c18.trans c19.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  rcases F (col 4) with c4|c4|c4
  exact e18 (c4.trans c28.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e46 (c17.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  rcases F (col 7) with c7|c7|c7
  exact e29 (c7.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  exact e41 (c14.trans c17.symm)
  exact e19 (c4.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e17 (c4.trans c23.symm)
  exact e59 (c28.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e36 (c10.trans c30.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 19) with c19|c19|c19
  exact e46 (c17.trans c19.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 17) with c17|c17|c17
  exact e46 (c17.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  exact e33 (c9.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  exact e49 (c18.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  exact e41 (c14.trans c17.symm)
  exact e45 (c16.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e24 (c6.trans c16.symm)
  exact e23 (c6.trans c10.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 20) with c20|c20|c20
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 19) with c19|c19|c19
  exact e46 (c17.trans c19.symm)
  rcases F (col 18) with c18|c18|c18
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 31) with c31|c31|c31
  exact e50 (c18.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 16) with c16|c16|c16
  exact e11 (c2.trans c16.symm)
  exact e45 (c16.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  exact e25 (c6.trans c18.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 26) with c26|c26|c26
  exact e30 (c8.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e23 (c6.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e31 (c8.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 4) with c4|c4|c4
  exact e18 (c4.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e57 (c23.trans c30.symm)
  exact e17 (c4.trans c23.symm)
  exact e59 (c28.trans c30.symm)
  exact e55 (c22.trans c28.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  exact e24 (c6.trans c16.symm)
  exact e56 (c22.trans c29.symm)
  exact e49 (c18.trans c19.symm)
  exact e42 (c14.trans c18.symm)
  exact e5 (c1.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  exact e41 (c14.trans c17.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 17) with c17|c17|c17
  exact e48 (c17.trans c29.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 11) with c11|c11|c11
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  rcases F (col 23) with c23|c23|c23
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 10) with c10|c10|c10
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e23 (c6.trans c10.symm)
  exact e50 (c18.trans c31.symm)
  exact e31 (c8.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e57 (c23.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  exact e16 (c4.trans c11.symm)
  exact e27 (c7.trans c14.symm)
  exact e41 (c14.trans c17.symm)
  exact e29 (c7.trans c29.symm)
  exact e56 (c22.trans c29.symm)
  exact e28 (c7.trans c20.symm)
  exact e1 (c0.trans c9.symm)
  exact e37 (c12.trans c24.symm)
  rcases F (col 17) with c17|c17|c17
  rcases F (col 19) with c19|c19|c19
  exact e46 (c17.trans c19.symm)
  rcases F (col 29) with c29|c29|c29
  exact e48 (c17.trans c29.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 11) with c11|c11|c11
  exact e16 (c4.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e49 (c18.trans c19.symm)
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 12) with c12|c12|c12
  exact e38 (c12.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  exact e33 (c9.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 9) with c9|c9|c9
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  exact e38 (c12.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  exact e2 (c0.trans c12.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 14) with c14|c14|c14
  exact e27 (c7.trans c14.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e32 (c8.trans c31.symm)
  exact e34 (c9.trans c20.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e23 (c6.trans c10.symm)
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  exact e29 (c7.trans c29.symm)
  exact e26 (c7.trans c11.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 7) with c7|c7|c7
  exact e26 (c7.trans c11.symm)
  exact e29 (c7.trans c29.symm)
  rcases F (col 14) with c14|c14|c14
  exact e41 (c14.trans c17.symm)
  rcases F (col 20) with c20|c20|c20
  rcases F (col 9) with c9|c9|c9
  exact e34 (c9.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  rcases F (col 23) with c23|c23|c23
  rcases F (col 12) with c12|c12|c12
  exact e2 (c0.trans c12.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e31 (c8.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e27 (c7.trans c14.symm)
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e56 (c22.trans c29.symm)
  exact e5 (c1.trans c19.symm)
  exact e47 (c17.trans c25.symm)
  rcases F (col 14) with c14|c14|c14
  rcases F (col 7) with c7|c7|c7
  exact e27 (c7.trans c14.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 4) with c4|c4|c4
  exact e19 (c4.trans c29.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e35 (c9.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 11) with c11|c11|c11
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e25 (c6.trans c18.symm)
  exact e35 (c9.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  rcases F (col 20) with c20|c20|c20
  rcases F (col 12) with c12|c12|c12
  exact e2 (c0.trans c12.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e31 (c8.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e12 (c2.trans c20.symm)
  exact e34 (c9.trans c20.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e9 (c2.trans c11.symm)
  exact e16 (c4.trans c11.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e29 (c7.trans c29.symm)
  exact e48 (c17.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 20) with c20|c20|c20
  rcases F (col 4) with c4|c4|c4
  exact e16 (c4.trans c11.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 29) with c29|c29|c29
  rcases F (col 8) with c8|c8|c8
  rcases F (col 6) with c6|c6|c6
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e35 (c9.trans c31.symm)
  exact e25 (c6.trans c18.symm)
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  rcases F (col 6) with c6|c6|c6
  exact e23 (c6.trans c10.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  exact e25 (c6.trans c18.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e30 (c8.trans c26.symm)
  exact e19 (c4.trans c29.symm)
  exact e29 (c7.trans c29.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 18) with c18|c18|c18
  exact e42 (c14.trans c18.symm)
  rcases F (col 19) with c19|c19|c19
  rcases F (col 16) with c16|c16|c16
  exact e45 (c16.trans c19.symm)
  exact e11 (c2.trans c16.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e24 (c6.trans c16.symm)
  exact e49 (c18.trans c19.symm)
  exact e5 (c1.trans c19.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  rcases F (col 26) with c26|c26|c26
  exact e30 (c8.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  exact e32 (c8.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 9) with c9|c9|c9
  exact e33 (c9.trans c14.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 0) with c0|c0|c0
  exact e2 (c0.trans c12.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e39 (c12.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e50 (c18.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e31 (c8.trans c30.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e25 (c6.trans c18.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  rcases F (col 7) with c7|c7|c7
  rcases F (col 29) with c29|c29|c29
  exact e29 (c7.trans c29.symm)
  rcases F (col 11) with c11|c11|c11
  exact e26 (c7.trans c11.symm)
  exact e9 (c2.trans c11.symm)
  rcases F (col 4) with c4|c4|c4
  rcases F (col 28) with c28|c28|c28
  exact e18 (c4.trans c28.symm)
  rcases F (col 20) with c20|c20|c20
  exact e28 (c7.trans c20.symm)
  exact e12 (c2.trans c20.symm)
  rcases F (col 9) with c9|c9|c9
  rcases F (col 0) with c0|c0|c0
  exact e1 (c0.trans c9.symm)
  exact e0 (c0.trans c2.symm)
  rcases F (col 23) with c23|c23|c23
  exact e17 (c4.trans c23.symm)
  exact e13 (c2.trans c23.symm)
  rcases F (col 30) with c30|c30|c30
  rcases F (col 10) with c10|c10|c10
  exact e36 (c10.trans c30.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 18) with c18|c18|c18
  exact e25 (c6.trans c18.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e32 (c8.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  exact e50 (c18.trans c31.symm)
  rcases F (col 8) with c8|c8|c8
  exact e31 (c8.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 31) with c31|c31|c31
  exact e35 (c9.trans c31.symm)
  rcases F (col 12) with c12|c12|c12
  rcases F (col 26) with c26|c26|c26
  exact e38 (c12.trans c26.symm)
  exact e53 (c21.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  exact e2 (c0.trans c12.symm)
  exact e32 (c8.trans c31.symm)
  exact e23 (c6.trans c10.symm)
  exact e59 (c28.trans c30.symm)
  exact e57 (c23.trans c30.symm)
  exact e33 (c9.trans c14.symm)
  exact e34 (c9.trans c20.symm)
  exact e55 (c22.trans c28.symm)
  exact e19 (c4.trans c29.symm)
  exact e16 (c4.trans c11.symm)
  exact e48 (c17.trans c29.symm)
  exact e27 (c7.trans c14.symm)
  rcases F (col 11) with c11|c11|c11
  rcases F (col 20) with c20|c20|c20
  rcases F (col 9) with c9|c9|c9
  exact e34 (c9.trans c20.symm)
  exact e33 (c9.trans c14.symm)
  rcases F (col 0) with c0|c0|c0
  rcases F (col 4) with c4|c4|c4
  exact e16 (c4.trans c11.symm)
  rcases F (col 28) with c28|c28|c28
  rcases F (col 26) with c26|c26|c26
  exact e58 (c26.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  rcases F (col 12) with c12|c12|c12
  exact e2 (c0.trans c12.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 30) with c30|c30|c30
  exact e59 (c28.trans c30.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e25 (c6.trans c18.symm)
  exact e30 (c8.trans c26.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e38 (c12.trans c26.symm)
  exact e18 (c4.trans c28.symm)
  exact e55 (c22.trans c28.symm)
  rcases F (col 23) with c23|c23|c23
  rcases F (col 12) with c12|c12|c12
  exact e2 (c0.trans c12.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e22 (c6.trans c8.symm)
  exact e31 (c8.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e36 (c10.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e32 (c8.trans c31.symm)
  exact e22 (c6.trans c8.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  exact e59 (c28.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e38 (c12.trans c26.symm)
  exact e30 (c8.trans c26.symm)
  exact e31 (c8.trans c30.symm)
  exact e25 (c6.trans c18.symm)
  exact e39 (c12.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  rcases F (col 26) with c26|c26|c26
  rcases F (col 28) with c28|c28|c28
  exact e58 (c26.trans c28.symm)
  rcases F (col 30) with c30|c30|c30
  exact e57 (c23.trans c30.symm)
  exact e59 (c28.trans c30.symm)
  rcases F (col 8) with c8|c8|c8
  exact e30 (c8.trans c26.symm)
  rcases F (col 31) with c31|c31|c31
  rcases F (col 18) with c18|c18|c18
  exact e50 (c18.trans c31.symm)
  exact e42 (c14.trans c18.symm)
  rcases F (col 6) with c6|c6|c6
  rcases F (col 10) with c10|c10|c10
  exact e23 (c6.trans c10.symm)
  exact e8 (c2.trans c10.symm)
  exact e36 (c10.trans c30.symm)
  exact e22 (c6.trans c8.symm)
  exact e25 (c6.trans c18.symm)
  exact e32 (c8.trans c31.symm)
  exact e35 (c9.trans c31.symm)
  exact e31 (c8.trans c30.symm)
  exact e18 (c4.trans c28.symm)
  exact e53 (c21.trans c26.symm)
  exact e38 (c12.trans c26.symm)
  exact e13 (c2.trans c23.symm)
  exact e17 (c4.trans c23.symm)
  exact e0 (c0.trans c2.symm)
  exact e1 (c0.trans c9.symm)
  exact e12 (c2.trans c20.symm)
  exact e28 (c7.trans c20.symm)
  exact e9 (c2.trans c11.symm)
  exact e26 (c7.trans c11.symm)
  exact e41 (c14.trans c17.symm)
  exact e3 (c1.trans c2.symm)
  exact e54 (c22.trans c25.symm)
  exact e51 (c21.trans c22.symm)

end PEqualNP.Outside.L_lib_27376_aux

theorem PEqualNP.Outside.L_lib_27376 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 9), (0, 12), (1, 2), (1, 3), (1, 19), (1, 25), (1, 27), (2, 10), (2, 11), (2, 15), (2, 16), (2, 20), (2, 23), (2, 24), (3, 27), (4, 11), (4, 23), (4, 28), (4, 29), (5, 13), (5, 22), (6, 8), (6, 10), (6, 16), (6, 18), (7, 11), (7, 14), (7, 20), (7, 29), (8, 26), (8, 30), (8, 31), (9, 14), (9, 20), (9, 31), (10, 30), (12, 24), (12, 26), (12, 31), (13, 22), (14, 17), (14, 18), (15, 21), (15, 25), (16, 19), (17, 19), (17, 25), (17, 29), (18, 19), (18, 31), (21, 22), (21, 24), (21, 26), (22, 25), (22, 28), (22, 29), (23, 30), (26, 28), (28, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have e5 : col 5 ≠ col 13 := h (5, 13) (by decide)
  have e22 : col 5 ≠ col 22 := h (5, 22) (by decide)
  have e40 : col 13 ≠ col 22 := h (13, 22) (by decide)
  have key : ∀ p : Fin 3 → Fin 3, Function.Injective p → p (col 5) = 0 → p (col 13) = 1 → p (col 22) = 2 → False := by
    intro p hp h5 h13 h22
    exact PEqualNP.Outside.L_lib_27376_aux.main (fun x => p (col x)) h5 h13 h22 (fun q => h (0, 2) (by decide) (hp q)) (fun q => h (0, 9) (by decide) (hp q)) (fun q => h (0, 12) (by decide) (hp q)) (fun q => h (1, 2) (by decide) (hp q)) (fun q => h (1, 3) (by decide) (hp q)) (fun q => h (1, 19) (by decide) (hp q)) (fun q => h (1, 25) (by decide) (hp q)) (fun q => h (1, 27) (by decide) (hp q)) (fun q => h (2, 10) (by decide) (hp q)) (fun q => h (2, 11) (by decide) (hp q)) (fun q => h (2, 15) (by decide) (hp q)) (fun q => h (2, 16) (by decide) (hp q)) (fun q => h (2, 20) (by decide) (hp q)) (fun q => h (2, 23) (by decide) (hp q)) (fun q => h (2, 24) (by decide) (hp q)) (fun q => h (3, 27) (by decide) (hp q)) (fun q => h (4, 11) (by decide) (hp q)) (fun q => h (4, 23) (by decide) (hp q)) (fun q => h (4, 28) (by decide) (hp q)) (fun q => h (4, 29) (by decide) (hp q)) (fun q => h (5, 13) (by decide) (hp q)) (fun q => h (5, 22) (by decide) (hp q)) (fun q => h (6, 8) (by decide) (hp q)) (fun q => h (6, 10) (by decide) (hp q)) (fun q => h (6, 16) (by decide) (hp q)) (fun q => h (6, 18) (by decide) (hp q)) (fun q => h (7, 11) (by decide) (hp q)) (fun q => h (7, 14) (by decide) (hp q)) (fun q => h (7, 20) (by decide) (hp q)) (fun q => h (7, 29) (by decide) (hp q)) (fun q => h (8, 26) (by decide) (hp q)) (fun q => h (8, 30) (by decide) (hp q)) (fun q => h (8, 31) (by decide) (hp q)) (fun q => h (9, 14) (by decide) (hp q)) (fun q => h (9, 20) (by decide) (hp q)) (fun q => h (9, 31) (by decide) (hp q)) (fun q => h (10, 30) (by decide) (hp q)) (fun q => h (12, 24) (by decide) (hp q)) (fun q => h (12, 26) (by decide) (hp q)) (fun q => h (12, 31) (by decide) (hp q)) (fun q => h (13, 22) (by decide) (hp q)) (fun q => h (14, 17) (by decide) (hp q)) (fun q => h (14, 18) (by decide) (hp q)) (fun q => h (15, 21) (by decide) (hp q)) (fun q => h (15, 25) (by decide) (hp q)) (fun q => h (16, 19) (by decide) (hp q)) (fun q => h (17, 19) (by decide) (hp q)) (fun q => h (17, 25) (by decide) (hp q)) (fun q => h (17, 29) (by decide) (hp q)) (fun q => h (18, 19) (by decide) (hp q)) (fun q => h (18, 31) (by decide) (hp q)) (fun q => h (21, 22) (by decide) (hp q)) (fun q => h (21, 24) (by decide) (hp q)) (fun q => h (21, 26) (by decide) (hp q)) (fun q => h (22, 25) (by decide) (hp q)) (fun q => h (22, 28) (by decide) (hp q)) (fun q => h (22, 29) (by decide) (hp q)) (fun q => h (23, 30) (by decide) (hp q)) (fun q => h (26, 28) (by decide) (hp q)) (fun q => h (28, 30) (by decide) (hp q))
  rcases PEqualNP.Outside.L_lib_27376_aux.F (col 5) with a|a|a <;> rcases PEqualNP.Outside.L_lib_27376_aux.F (col 13) with b|b|b <;> rcases PEqualNP.Outside.L_lib_27376_aux.F (col 22) with c|c|c <;>
    first
    | exact absurd (a.trans b.symm) e5
    | exact absurd (a.trans c.symm) e22
    | exact absurd (b.trans c.symm) e40
    | exact key ![0, 1, 2] (by decide) (by rw [a]; rfl) (by rw [b]; rfl) (by rw [c]; rfl)
    | exact key ![0, 2, 1] (by decide) (by rw [a]; rfl) (by rw [b]; rfl) (by rw [c]; rfl)
    | exact key ![1, 0, 2] (by decide) (by rw [a]; rfl) (by rw [b]; rfl) (by rw [c]; rfl)
    | exact key ![2, 0, 1] (by decide) (by rw [a]; rfl) (by rw [b]; rfl) (by rw [c]; rfl)
    | exact key ![1, 2, 0] (by decide) (by rw [a]; rfl) (by rw [b]; rfl) (by rw [c]; rfl)
    | exact key ![2, 1, 0] (by decide) (by rw [a]; rfl) (by rw [b]; rfl) (by rw [c]; rfl)
