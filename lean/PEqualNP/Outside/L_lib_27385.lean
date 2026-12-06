import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27385 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 10), (0, 16), (0, 18), (0, 24), (1, 10), (1, 23), (1, 24), (1, 29), (2, 7), (2, 14), (2, 27), (2, 28), (2, 30), (3, 12), (3, 14), (3, 27), (3, 28), (4, 9), (4, 22), (4, 23), (4, 29), (5, 10), (5, 12), (5, 18), (6, 8), (6, 12), (6, 19), (7, 12), (7, 21), (8, 26), (8, 28), (8, 30), (9, 12), (9, 21), (10, 20), (11, 16), (11, 18), (11, 19), (11, 25), (12, 13), (12, 15), (12, 16), (12, 17), (12, 20), (12, 24), (12, 25), (12, 29), (12, 30), (12, 31), (13, 26), (13, 28), (14, 25), (15, 22), (15, 23), (17, 18), (17, 19), (19, 26), (20, 23), (21, 22), (21, 27), (22, 31), (25, 26), (27, 31)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have h3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  have e0 : col 0 ≠ col 10 := h (0, 10) (by simp)
  have e1 : col 0 ≠ col 16 := h (0, 16) (by simp)
  have e2 : col 0 ≠ col 18 := h (0, 18) (by simp)
  have e3 : col 0 ≠ col 24 := h (0, 24) (by simp)
  have e4 : col 1 ≠ col 10 := h (1, 10) (by simp)
  have e5 : col 1 ≠ col 23 := h (1, 23) (by simp)
  have e6 : col 1 ≠ col 24 := h (1, 24) (by simp)
  have e7 : col 1 ≠ col 29 := h (1, 29) (by simp)
  have e8 : col 2 ≠ col 7 := h (2, 7) (by simp)
  have e9 : col 2 ≠ col 14 := h (2, 14) (by simp)
  have e10 : col 2 ≠ col 27 := h (2, 27) (by simp)
  have e11 : col 2 ≠ col 28 := h (2, 28) (by simp)
  have e12 : col 2 ≠ col 30 := h (2, 30) (by simp)
  have e13 : col 3 ≠ col 12 := h (3, 12) (by simp)
  have e14 : col 3 ≠ col 14 := h (3, 14) (by simp)
  have e15 : col 3 ≠ col 27 := h (3, 27) (by simp)
  have e16 : col 3 ≠ col 28 := h (3, 28) (by simp)
  have e17 : col 4 ≠ col 9 := h (4, 9) (by simp)
  have e18 : col 4 ≠ col 22 := h (4, 22) (by simp)
  have e19 : col 4 ≠ col 23 := h (4, 23) (by simp)
  have e20 : col 4 ≠ col 29 := h (4, 29) (by simp)
  have e21 : col 5 ≠ col 10 := h (5, 10) (by simp)
  have e22 : col 5 ≠ col 12 := h (5, 12) (by simp)
  have e23 : col 5 ≠ col 18 := h (5, 18) (by simp)
  have e24 : col 6 ≠ col 8 := h (6, 8) (by simp)
  have e25 : col 6 ≠ col 12 := h (6, 12) (by simp)
  have e26 : col 6 ≠ col 19 := h (6, 19) (by simp)
  have e27 : col 7 ≠ col 12 := h (7, 12) (by simp)
  have e28 : col 7 ≠ col 21 := h (7, 21) (by simp)
  have e29 : col 8 ≠ col 26 := h (8, 26) (by simp)
  have e30 : col 8 ≠ col 28 := h (8, 28) (by simp)
  have e31 : col 8 ≠ col 30 := h (8, 30) (by simp)
  have e32 : col 9 ≠ col 12 := h (9, 12) (by simp)
  have e33 : col 9 ≠ col 21 := h (9, 21) (by simp)
  have e34 : col 10 ≠ col 20 := h (10, 20) (by simp)
  have e35 : col 11 ≠ col 16 := h (11, 16) (by simp)
  have e36 : col 11 ≠ col 18 := h (11, 18) (by simp)
  have e37 : col 11 ≠ col 19 := h (11, 19) (by simp)
  have e38 : col 11 ≠ col 25 := h (11, 25) (by simp)
  have e39 : col 12 ≠ col 13 := h (12, 13) (by simp)
  have e40 : col 12 ≠ col 15 := h (12, 15) (by simp)
  have e41 : col 12 ≠ col 16 := h (12, 16) (by simp)
  have e42 : col 12 ≠ col 17 := h (12, 17) (by simp)
  have e43 : col 12 ≠ col 20 := h (12, 20) (by simp)
  have e44 : col 12 ≠ col 24 := h (12, 24) (by simp)
  have e45 : col 12 ≠ col 25 := h (12, 25) (by simp)
  have e46 : col 12 ≠ col 29 := h (12, 29) (by simp)
  have e47 : col 12 ≠ col 30 := h (12, 30) (by simp)
  have e48 : col 12 ≠ col 31 := h (12, 31) (by simp)
  have e49 : col 13 ≠ col 26 := h (13, 26) (by simp)
  have e50 : col 13 ≠ col 28 := h (13, 28) (by simp)
  have e51 : col 14 ≠ col 25 := h (14, 25) (by simp)
  have e52 : col 15 ≠ col 22 := h (15, 22) (by simp)
  have e53 : col 15 ≠ col 23 := h (15, 23) (by simp)
  have e54 : col 17 ≠ col 18 := h (17, 18) (by simp)
  have e55 : col 17 ≠ col 19 := h (17, 19) (by simp)
  have e56 : col 19 ≠ col 26 := h (19, 26) (by simp)
  have e57 : col 20 ≠ col 23 := h (20, 23) (by simp)
  have e58 : col 21 ≠ col 22 := h (21, 22) (by simp)
  have e59 : col 21 ≠ col 27 := h (21, 27) (by simp)
  have e60 : col 22 ≠ col 31 := h (22, 31) (by simp)
  have e61 : col 25 ≠ col 26 := h (25, 26) (by simp)
  have e62 : col 27 ≠ col 31 := h (27, 31) (by simp)
  rcases h3 (col 12) with a12 | a12 | a12
  rcases h3 (col 3) with a3 | a3 | a3
  exact e13 (a3.trans a12.symm)
  rcases h3 (col 25) with a25 | a25 | a25
  exact e45 (a12.trans a25.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e11 (a2.trans a28.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e12 (a2.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e20 (a4.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e57 (a20.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e5 (a1.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e11 (a2.trans a28.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e12 (a2.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e17 (a4.trans a9.symm)
  exact e6 (a1.trans a24.symm)
  exact e7 (a1.trans a29.symm)
  exact e21 (a5.trans a10.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e11 (a2.trans a28.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e12 (a2.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e20 (a4.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e57 (a20.trans a23.symm)
  exact e0 (a0.trans a10.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e5 (a1.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e11 (a2.trans a28.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e12 (a2.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e17 (a4.trans a9.symm)
  exact e7 (a1.trans a29.symm)
  exact e1 (a0.trans a16.symm)
  exact e3 (a0.trans a24.symm)
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e29 (a8.trans a26.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 14) with a14 | a14 | a14
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e58 (a21.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  exact e58 (a21.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e20 (a4.trans a29.symm)
  exact e4 (a1.trans a10.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e35 (a11.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e58 (a21.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e19 (a4.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e58 (a21.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e20 (a4.trans a29.symm)
  exact e6 (a1.trans a24.symm)
  exact e2 (a0.trans a18.symm)
  exact e14 (a3.trans a14.symm)
  exact e9 (a2.trans a14.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e26 (a6.trans a19.symm)
  exact e61 (a25.trans a26.symm)
  exact e56 (a19.trans a26.symm)
  exact e54 (a17.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e24 (a6.trans a8.symm)
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e12 (a2.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e24 (a6.trans a8.symm)
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e12 (a2.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e20 (a4.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e57 (a20.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e24 (a6.trans a8.symm)
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e12 (a2.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e5 (a1.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e24 (a6.trans a8.symm)
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e12 (a2.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e17 (a4.trans a9.symm)
  exact e6 (a1.trans a24.symm)
  exact e7 (a1.trans a29.symm)
  exact e21 (a5.trans a10.symm)
  exact e36 (a11.trans a18.symm)
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  exact e24 (a6.trans a8.symm)
  exact e37 (a11.trans a19.symm)
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e12 (a2.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 26) with a26 | a26 | a26
  exact e56 (a19.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e12 (a2.trans a30.symm)
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e11 (a2.trans a28.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e12 (a2.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e37 (a11.trans a19.symm)
  exact e20 (a4.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e57 (a20.trans a23.symm)
  exact e0 (a0.trans a10.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  exact e24 (a6.trans a8.symm)
  exact e37 (a11.trans a19.symm)
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e12 (a2.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e5 (a1.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 26) with a26 | a26 | a26
  exact e56 (a19.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e12 (a2.trans a30.symm)
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e11 (a2.trans a28.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e12 (a2.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e37 (a11.trans a19.symm)
  exact e17 (a4.trans a9.symm)
  exact e7 (a1.trans a29.symm)
  exact e3 (a0.trans a24.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 14) with a14 | a14 | a14
  rcases h3 (col 2) with a2 | a2 | a2
  exact e9 (a2.trans a14.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e50 (a13.trans a28.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e17 (a4.trans a9.symm)
  exact e57 (a20.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e52 (a15.trans a22.symm)
  exact e5 (a1.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e17 (a4.trans a9.symm)
  exact e6 (a1.trans a24.symm)
  exact e7 (a1.trans a29.symm)
  exact e21 (a5.trans a10.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e17 (a4.trans a9.symm)
  exact e57 (a20.trans a23.symm)
  exact e0 (a0.trans a10.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e52 (a15.trans a22.symm)
  exact e5 (a1.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  exact e17 (a4.trans a9.symm)
  exact e7 (a1.trans a29.symm)
  exact e1 (a0.trans a16.symm)
  exact e3 (a0.trans a24.symm)
  exact e54 (a17.trans a18.symm)
  exact e37 (a11.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e26 (a6.trans a19.symm)
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  exact e23 (a5.trans a18.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  exact e54 (a17.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e35 (a11.trans a16.symm)
  exact e38 (a11.trans a25.symm)
  exact e1 (a0.trans a16.symm)
  exact e34 (a10.trans a20.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  exact e23 (a5.trans a18.symm)
  exact e4 (a1.trans a10.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e2 (a0.trans a18.symm)
  exact e35 (a11.trans a16.symm)
  exact e38 (a11.trans a25.symm)
  exact e1 (a0.trans a16.symm)
  exact e7 (a1.trans a29.symm)
  exact e6 (a1.trans a24.symm)
  exact e53 (a15.trans a23.symm)
  exact e58 (a21.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  exact e23 (a5.trans a18.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  exact e54 (a17.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e35 (a11.trans a16.symm)
  exact e38 (a11.trans a25.symm)
  exact e1 (a0.trans a16.symm)
  exact e34 (a10.trans a20.symm)
  exact e19 (a4.trans a23.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  exact e23 (a5.trans a18.symm)
  exact e4 (a1.trans a10.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e2 (a0.trans a18.symm)
  exact e35 (a11.trans a16.symm)
  exact e38 (a11.trans a25.symm)
  exact e1 (a0.trans a16.symm)
  exact e6 (a1.trans a24.symm)
  exact e20 (a4.trans a29.symm)
  exact e24 (a6.trans a8.symm)
  exact e12 (a2.trans a30.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e14 (a3.trans a14.symm)
  exact e51 (a14.trans a25.symm)
  rcases h3 (col 25) with a25 | a25 | a25
  exact e45 (a12.trans a25.symm)
  rcases h3 (col 14) with a14 | a14 | a14
  rcases h3 (col 2) with a2 | a2 | a2
  exact e9 (a2.trans a14.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e26 (a6.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e41 (a12.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e54 (a17.trans a18.symm)
  exact e26 (a6.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e35 (a11.trans a16.symm)
  exact e0 (a0.trans a10.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e26 (a6.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e36 (a11.trans a18.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e41 (a12.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e26 (a6.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e35 (a11.trans a16.symm)
  exact e3 (a0.trans a24.symm)
  exact e5 (a1.trans a23.symm)
  exact e60 (a22.trans a31.symm)
  exact e57 (a20.trans a23.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e26 (a6.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e41 (a12.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e54 (a17.trans a18.symm)
  exact e26 (a6.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e35 (a11.trans a16.symm)
  exact e0 (a0.trans a10.symm)
  exact e21 (a5.trans a10.symm)
  exact e57 (a20.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e26 (a6.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e36 (a11.trans a18.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e41 (a12.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e26 (a6.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e35 (a11.trans a16.symm)
  exact e3 (a0.trans a24.symm)
  exact e7 (a1.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e31 (a8.trans a30.symm)
  exact e28 (a7.trans a21.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e50 (a13.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e49 (a13.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  exact e54 (a17.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e19 (a4.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e58 (a21.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e20 (a4.trans a29.symm)
  exact e4 (a1.trans a10.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e35 (a11.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e19 (a4.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e57 (a20.trans a23.symm)
  exact e28 (a7.trans a21.symm)
  exact e58 (a21.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e20 (a4.trans a29.symm)
  exact e6 (a1.trans a24.symm)
  exact e2 (a0.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e37 (a11.trans a19.symm)
  exact e24 (a6.trans a8.symm)
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e12 (a2.trans a30.symm)
  exact e8 (a2.trans a7.symm)
  exact e51 (a14.trans a25.symm)
  exact e14 (a3.trans a14.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 14) with a14 | a14 | a14
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e17 (a4.trans a9.symm)
  exact e57 (a20.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e52 (a15.trans a22.symm)
  exact e20 (a4.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e7 (a1.trans a29.symm)
  exact e21 (a5.trans a10.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e17 (a4.trans a9.symm)
  exact e57 (a20.trans a23.symm)
  exact e0 (a0.trans a10.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e52 (a15.trans a22.symm)
  exact e5 (a1.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e7 (a1.trans a29.symm)
  exact e1 (a0.trans a16.symm)
  exact e3 (a0.trans a24.symm)
  exact e9 (a2.trans a14.symm)
  exact e14 (a3.trans a14.symm)
  exact e28 (a7.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  exact e56 (a19.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e58 (a21.trans a22.symm)
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e49 (a13.trans a26.symm)
  exact e16 (a3.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e31 (a8.trans a30.symm)
  exact e19 (a4.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e58 (a21.trans a22.symm)
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e49 (a13.trans a26.symm)
  exact e16 (a3.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e31 (a8.trans a30.symm)
  exact e20 (a4.trans a29.symm)
  exact e4 (a1.trans a10.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e35 (a11.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e58 (a21.trans a22.symm)
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e49 (a13.trans a26.symm)
  exact e16 (a3.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e31 (a8.trans a30.symm)
  exact e19 (a4.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e58 (a21.trans a22.symm)
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e57 (a20.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e49 (a13.trans a26.symm)
  exact e16 (a3.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e31 (a8.trans a30.symm)
  exact e20 (a4.trans a29.symm)
  exact e6 (a1.trans a24.symm)
  exact e2 (a0.trans a18.symm)
  exact e26 (a6.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e41 (a12.trans a16.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e58 (a21.trans a22.symm)
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e59 (a21.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e19 (a4.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e58 (a21.trans a22.symm)
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e59 (a21.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e20 (a4.trans a29.symm)
  exact e4 (a1.trans a10.symm)
  exact e34 (a10.trans a20.symm)
  exact e54 (a17.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e44 (a12.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e26 (a6.trans a19.symm)
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e58 (a21.trans a22.symm)
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 26) with a26 | a26 | a26
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e16 (a3.trans a28.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e24 (a6.trans a8.symm)
  exact e31 (a8.trans a30.symm)
  exact e61 (a25.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e49 (a13.trans a26.symm)
  exact e16 (a3.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e31 (a8.trans a30.symm)
  exact e55 (a17.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e19 (a4.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 19) with a19 | a19 | a19
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e26 (a6.trans a19.symm)
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e58 (a21.trans a22.symm)
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e57 (a20.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 26) with a26 | a26 | a26
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e16 (a3.trans a28.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e24 (a6.trans a8.symm)
  exact e31 (a8.trans a30.symm)
  exact e61 (a25.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e49 (a13.trans a26.symm)
  exact e16 (a3.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  exact e8 (a2.trans a7.symm)
  exact e31 (a8.trans a30.symm)
  exact e55 (a17.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e20 (a4.trans a29.symm)
  exact e6 (a1.trans a24.symm)
  exact e1 (a0.trans a16.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 3) with a3 | a3 | a3
  rcases h3 (col 25) with a25 | a25 | a25
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 5) with a5 | a5 | a5
  exact e23 (a5.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  exact e11 (a2.trans a28.symm)
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  exact e7 (a1.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  exact e11 (a2.trans a28.symm)
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e3 (a0.trans a24.symm)
  exact e6 (a1.trans a24.symm)
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e0 (a0.trans a10.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 1) with a1 | a1 | a1
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  exact e11 (a2.trans a28.symm)
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  exact e7 (a1.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 20) with a20 | a20 | a20
  exact e57 (a20.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  exact e11 (a2.trans a28.symm)
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e35 (a11.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  exact e44 (a12.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  exact e37 (a11.trans a19.symm)
  exact e55 (a17.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 19) with a19 | a19 | a19
  exact e55 (a17.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 14) with a14 | a14 | a14
  exact e14 (a3.trans a14.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e21 (a5.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  exact e2 (a0.trans a18.symm)
  exact e9 (a2.trans a14.symm)
  exact e32 (a9.trans a12.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 0) with a0 | a0 | a0
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 5) with a5 | a5 | a5
  exact e23 (a5.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e29 (a8.trans a26.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e29 (a8.trans a26.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  exact e7 (a1.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e29 (a8.trans a26.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e29 (a8.trans a26.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e3 (a0.trans a24.symm)
  exact e6 (a1.trans a24.symm)
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e0 (a0.trans a10.symm)
  exact e21 (a5.trans a10.symm)
  exact e2 (a0.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 1) with a1 | a1 | a1
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 5) with a5 | a5 | a5
  exact e21 (a5.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e29 (a8.trans a26.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  exact e29 (a8.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e49 (a13.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e7 (a1.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 20) with a20 | a20 | a20
  exact e57 (a20.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e56 (a19.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e29 (a8.trans a26.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e27 (a7.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e62 (a27.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e50 (a13.trans a28.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  exact e29 (a8.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e49 (a13.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e44 (a12.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  exact e41 (a12.trans a16.symm)
  exact e35 (a11.trans a16.symm)
  exact e45 (a12.trans a25.symm)
  rcases h3 (col 14) with a14 | a14 | a14
  exact e14 (a3.trans a14.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 11) with a11 | a11 | a11
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 5) with a5 | a5 | a5
  exact e23 (a5.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e28 (a7.trans a21.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e28 (a7.trans a21.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e3 (a0.trans a24.symm)
  exact e6 (a1.trans a24.symm)
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e0 (a0.trans a10.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 1) with a1 | a1 | a1
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e28 (a7.trans a21.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e57 (a20.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e28 (a7.trans a21.symm)
  exact e18 (a4.trans a22.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  exact e32 (a9.trans a12.symm)
  exact e17 (a4.trans a9.symm)
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e35 (a11.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  exact e44 (a12.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  exact e36 (a11.trans a18.symm)
  exact e54 (a17.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  exact e56 (a19.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 13) with a13 | a13 | a13
  exact e49 (a13.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e50 (a13.trans a28.symm)
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  exact e9 (a2.trans a14.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 4) with a4 | a4 | a4
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 20) with a20 | a20 | a20
  exact e57 (a20.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 5) with a5 | a5 | a5
  exact e21 (a5.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 11) with a11 | a11 | a11
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e2 (a0.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 11) with a11 | a11 | a11
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 18) with a18 | a18 | a18
  exact e54 (a17.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e41 (a12.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  exact e4 (a1.trans a10.symm)
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 0) with a0 | a0 | a0
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 5) with a5 | a5 | a5
  exact e21 (a5.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 11) with a11 | a11 | a11
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e2 (a0.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 11) with a11 | a11 | a11
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  exact e41 (a12.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  exact e20 (a4.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e44 (a12.trans a24.symm)
  exact e6 (a1.trans a24.symm)
  exact e19 (a4.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 1) with a1 | a1 | a1
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e57 (a20.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 5) with a5 | a5 | a5
  exact e21 (a5.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 11) with a11 | a11 | a11
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e2 (a0.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 11) with a11 | a11 | a11
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 18) with a18 | a18 | a18
  exact e54 (a17.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e41 (a12.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  exact e4 (a1.trans a10.symm)
  exact e34 (a10.trans a20.symm)
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 0) with a0 | a0 | a0
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 5) with a5 | a5 | a5
  exact e21 (a5.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 11) with a11 | a11 | a11
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  exact e2 (a0.trans a18.symm)
  exact e23 (a5.trans a18.symm)
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 11) with a11 | a11 | a11
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  exact e41 (a12.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  exact e44 (a12.trans a24.symm)
  exact e6 (a1.trans a24.symm)
  exact e46 (a12.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e32 (a9.trans a12.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e11 (a2.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e51 (a14.trans a25.symm)
  exact e13 (a3.trans a12.symm)
  rcases h3 (col 25) with a25 | a25 | a25
  rcases h3 (col 14) with a14 | a14 | a14
  exact e51 (a14.trans a25.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 9) with a9 | a9 | a9
  exact e33 (a9.trans a21.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 24) with a24 | a24 | a24
  exact e6 (a1.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 18) with a18 | a18 | a18
  exact e23 (a5.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e21 (a5.trans a10.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 10) with a10 | a10 | a10
  exact e34 (a10.trans a20.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e54 (a17.trans a18.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e23 (a5.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e0 (a0.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  exact e21 (a5.trans a10.symm)
  exact e43 (a12.trans a20.symm)
  exact e57 (a20.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 23) with a23 | a23 | a23
  exact e53 (a15.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 24) with a24 | a24 | a24
  exact e6 (a1.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 18) with a18 | a18 | a18
  exact e23 (a5.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e21 (a5.trans a10.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e34 (a10.trans a20.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e54 (a17.trans a18.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e23 (a5.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e0 (a0.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  exact e21 (a5.trans a10.symm)
  exact e5 (a1.trans a23.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e43 (a12.trans a20.symm)
  exact e57 (a20.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  exact e59 (a21.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e16 (a3.trans a28.symm)
  exact e15 (a3.trans a27.symm)
  exact e9 (a2.trans a14.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 28) with a28 | a28 | a28
  exact e50 (a13.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 18) with a18 | a18 | a18
  exact e54 (a17.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e43 (a12.trans a20.symm)
  exact e57 (a20.trans a23.symm)
  exact e58 (a21.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e21 (a5.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e6 (a1.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  exact e2 (a0.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e23 (a5.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e29 (a8.trans a26.symm)
  exact e47 (a12.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e14 (a3.trans a14.symm)
  exact e45 (a12.trans a25.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 16) with a16 | a16 | a16
  exact e35 (a11.trans a16.symm)
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 13) with a13 | a13 | a13
  exact e49 (a13.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e56 (a19.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  exact e61 (a25.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e43 (a12.trans a20.symm)
  exact e57 (a20.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 13) with a13 | a13 | a13
  exact e49 (a13.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e25 (a6.trans a12.symm)
  exact e24 (a6.trans a8.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e56 (a19.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e42 (a12.trans a17.symm)
  exact e55 (a17.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  exact e61 (a25.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e19 (a4.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  exact e22 (a5.trans a12.symm)
  exact e21 (a5.trans a10.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 10) with a10 | a10 | a10
  exact e21 (a5.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e6 (a1.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  exact e61 (a25.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  exact e61 (a25.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  exact e61 (a25.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  exact e61 (a25.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e19 (a4.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e23 (a5.trans a18.symm)
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 5) with a5 | a5 | a5
  exact e23 (a5.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 26) with a26 | a26 | a26
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 9) with a9 | a9 | a9
  exact e33 (a9.trans a21.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 14) with a14 | a14 | a14
  exact e9 (a2.trans a14.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 23) with a23 | a23 | a23
  exact e53 (a15.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e0 (a0.trans a10.symm)
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 1) with a1 | a1 | a1
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e5 (a1.trans a23.symm)
  exact e57 (a20.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e17 (a4.trans a9.symm)
  exact e46 (a12.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e35 (a11.trans a16.symm)
  exact e1 (a0.trans a16.symm)
  exact e44 (a12.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  exact e14 (a3.trans a14.symm)
  exact e59 (a21.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e15 (a3.trans a27.symm)
  exact e11 (a2.trans a28.symm)
  exact e12 (a2.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e29 (a8.trans a26.symm)
  exact e24 (a6.trans a8.symm)
  exact e61 (a25.trans a26.symm)
  exact e37 (a11.trans a19.symm)
  exact e55 (a17.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 19) with a19 | a19 | a19
  exact e55 (a17.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e43 (a12.trans a20.symm)
  exact e57 (a20.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e19 (a4.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e21 (a5.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e6 (a1.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e52 (a15.trans a22.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e29 (a8.trans a26.symm)
  exact e49 (a13.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e33 (a9.trans a21.symm)
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e8 (a2.trans a7.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e16 (a3.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e19 (a4.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e53 (a15.trans a23.symm)
  exact e4 (a1.trans a10.symm)
  exact e43 (a12.trans a20.symm)
  exact e34 (a10.trans a20.symm)
  exact e2 (a0.trans a18.symm)
  exact e25 (a6.trans a12.symm)
  exact e26 (a6.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e54 (a17.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e23 (a5.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 3) with a3 | a3 | a3
  rcases h3 (col 25) with a25 | a25 | a25
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 0) with a0 | a0 | a0
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 1) with a1 | a1 | a1
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e29 (a8.trans a26.symm)
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e30 (a8.trans a28.symm)
  exact e42 (a12.trans a17.symm)
  exact e25 (a6.trans a12.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e25 (a6.trans a12.symm)
  exact e47 (a12.trans a30.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e30 (a8.trans a28.symm)
  exact e49 (a13.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e56 (a19.trans a26.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 20) with a20 | a20 | a20
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e59 (a21.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e43 (a12.trans a20.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 5) with a5 | a5 | a5
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e29 (a8.trans a26.symm)
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e30 (a8.trans a28.symm)
  exact e42 (a12.trans a17.symm)
  exact e25 (a6.trans a12.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e25 (a6.trans a12.symm)
  exact e47 (a12.trans a30.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e30 (a8.trans a28.symm)
  exact e49 (a13.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e56 (a19.trans a26.symm)
  exact e20 (a4.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e30 (a8.trans a28.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e59 (a21.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e22 (a5.trans a12.symm)
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  exact e3 (a0.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 5) with a5 | a5 | a5
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e30 (a8.trans a28.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e30 (a8.trans a28.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e59 (a21.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e6 (a1.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e30 (a8.trans a28.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e20 (a4.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e30 (a8.trans a28.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e59 (a21.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e42 (a12.trans a17.symm)
  exact e21 (a5.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  exact e36 (a11.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e35 (a11.trans a16.symm)
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 5) with a5 | a5 | a5
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 1) with a1 | a1 | a1
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e29 (a8.trans a26.symm)
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e30 (a8.trans a28.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 20) with a20 | a20 | a20
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e30 (a8.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e59 (a21.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e43 (a12.trans a20.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e29 (a8.trans a26.symm)
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e30 (a8.trans a28.symm)
  exact e20 (a4.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e30 (a8.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e59 (a21.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  exact e1 (a0.trans a16.symm)
  exact e35 (a11.trans a16.symm)
  exact e3 (a0.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e29 (a8.trans a26.symm)
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e30 (a8.trans a28.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e30 (a8.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e59 (a21.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e6 (a1.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 26) with a26 | a26 | a26
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e27 (a7.trans a12.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e10 (a2.trans a27.symm)
  exact e29 (a8.trans a26.symm)
  exact e50 (a13.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e30 (a8.trans a28.symm)
  exact e20 (a4.trans a29.symm)
  exact e7 (a1.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e62 (a27.trans a31.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 2) with a2 | a2 | a2
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e30 (a8.trans a28.symm)
  exact e10 (a2.trans a27.symm)
  exact e28 (a7.trans a21.symm)
  exact e27 (a7.trans a12.symm)
  exact e59 (a21.trans a27.symm)
  exact e48 (a12.trans a31.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e21 (a5.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  exact e25 (a6.trans a12.symm)
  exact e55 (a17.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 19) with a19 | a19 | a19
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e56 (a19.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 14) with a14 | a14 | a14
  exact e14 (a3.trans a14.symm)
  exact e9 (a2.trans a14.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e17 (a4.trans a9.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e19 (a4.trans a23.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e46 (a12.trans a29.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e17 (a4.trans a9.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e5 (a1.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  exact e4 (a1.trans a10.symm)
  exact e35 (a11.trans a16.symm)
  exact e44 (a12.trans a24.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e17 (a4.trans a9.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  exact e53 (a15.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e46 (a12.trans a29.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e17 (a4.trans a9.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e5 (a1.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  exact e0 (a0.trans a10.symm)
  exact e33 (a9.trans a21.symm)
  exact e32 (a9.trans a12.symm)
  exact e59 (a21.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  exact e11 (a2.trans a28.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e29 (a8.trans a26.symm)
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e37 (a11.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e23 (a5.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 14) with a14 | a14 | a14
  exact e14 (a3.trans a14.symm)
  exact e51 (a14.trans a25.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 11) with a11 | a11 | a11
  exact e37 (a11.trans a19.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 5) with a5 | a5 | a5
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 1) with a1 | a1 | a1
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e43 (a12.trans a20.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  exact e1 (a0.trans a16.symm)
  exact e35 (a11.trans a16.symm)
  exact e3 (a0.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e6 (a1.trans a24.symm)
  exact e3 (a0.trans a24.symm)
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 21) with a21 | a21 | a21
  exact e33 (a9.trans a21.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e58 (a21.trans a22.symm)
  exact e17 (a4.trans a9.symm)
  exact e32 (a9.trans a12.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 21) with a21 | a21 | a21
  exact e58 (a21.trans a22.symm)
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  exact e62 (a27.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e21 (a5.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  exact e54 (a17.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e25 (a6.trans a12.symm)
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 13) with a13 | a13 | a13
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e50 (a13.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e47 (a12.trans a30.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e16 (a3.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 9) with a9 | a9 | a9
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 4) with a4 | a4 | a4
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 1) with a1 | a1 | a1
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 0) with a0 | a0 | a0
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 11) with a11 | a11 | a11
  exact e35 (a11.trans a16.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e37 (a11.trans a19.symm)
  exact e2 (a0.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e1 (a0.trans a16.symm)
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 5) with a5 | a5 | a5
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 11) with a11 | a11 | a11
  exact e36 (a11.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e37 (a11.trans a19.symm)
  exact e23 (a5.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  exact e6 (a1.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 5) with a5 | a5 | a5
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 11) with a11 | a11 | a11
  exact e35 (a11.trans a16.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 18) with a18 | a18 | a18
  exact e54 (a17.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e37 (a11.trans a19.symm)
  exact e1 (a0.trans a16.symm)
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 11) with a11 | a11 | a11
  exact e36 (a11.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e37 (a11.trans a19.symm)
  exact e23 (a5.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e34 (a10.trans a20.symm)
  exact e4 (a1.trans a10.symm)
  exact e43 (a12.trans a20.symm)
  exact e40 (a12.trans a15.symm)
  exact e19 (a4.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e20 (a4.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  rcases h3 (col 15) with a15 | a15 | a15
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 20) with a20 | a20 | a20
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e60 (a22.trans a31.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 0) with a0 | a0 | a0
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 11) with a11 | a11 | a11
  exact e35 (a11.trans a16.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e37 (a11.trans a19.symm)
  exact e2 (a0.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e1 (a0.trans a16.symm)
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 5) with a5 | a5 | a5
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 11) with a11 | a11 | a11
  exact e36 (a11.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e37 (a11.trans a19.symm)
  exact e23 (a5.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e4 (a1.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  exact e7 (a1.trans a29.symm)
  exact e20 (a4.trans a29.symm)
  exact e6 (a1.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 5) with a5 | a5 | a5
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 11) with a11 | a11 | a11
  exact e35 (a11.trans a16.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 18) with a18 | a18 | a18
  exact e54 (a17.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e37 (a11.trans a19.symm)
  exact e1 (a0.trans a16.symm)
  exact e41 (a12.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 11) with a11 | a11 | a11
  exact e36 (a11.trans a18.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e37 (a11.trans a19.symm)
  exact e23 (a5.trans a18.symm)
  exact e2 (a0.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e34 (a10.trans a20.symm)
  exact e4 (a1.trans a10.symm)
  exact e48 (a12.trans a31.symm)
  exact e43 (a12.trans a20.symm)
  exact e53 (a15.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e18 (a4.trans a22.symm)
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e30 (a8.trans a28.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e33 (a9.trans a21.symm)
  exact e32 (a9.trans a12.symm)
  exact e59 (a21.trans a27.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  exact e9 (a2.trans a14.symm)
  exact e45 (a12.trans a25.symm)
  rcases h3 (col 25) with a25 | a25 | a25
  rcases h3 (col 14) with a14 | a14 | a14
  exact e51 (a14.trans a25.symm)
  exact e14 (a3.trans a14.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 9) with a9 | a9 | a9
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 24) with a24 | a24 | a24
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e41 (a12.trans a16.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 18) with a18 | a18 | a18
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e2 (a0.trans a18.symm)
  exact e21 (a5.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  exact e0 (a0.trans a10.symm)
  exact e44 (a12.trans a24.symm)
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 10) with a10 | a10 | a10
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e54 (a17.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e41 (a12.trans a16.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e2 (a0.trans a18.symm)
  exact e21 (a5.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  exact e4 (a1.trans a10.symm)
  exact e57 (a20.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e46 (a12.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 23) with a23 | a23 | a23
  exact e53 (a15.trans a23.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 24) with a24 | a24 | a24
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e36 (a11.trans a18.symm)
  exact e41 (a12.trans a16.symm)
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 18) with a18 | a18 | a18
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e2 (a0.trans a18.symm)
  exact e21 (a5.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  exact e0 (a0.trans a10.symm)
  exact e20 (a4.trans a29.symm)
  exact e44 (a12.trans a24.symm)
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e2 (a0.trans a18.symm)
  exact e54 (a17.trans a18.symm)
  exact e36 (a11.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e41 (a12.trans a16.symm)
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 17) with a17 | a17 | a17
  exact e55 (a17.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e2 (a0.trans a18.symm)
  exact e21 (a5.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  exact e4 (a1.trans a10.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e57 (a20.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e19 (a4.trans a23.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e25 (a6.trans a12.symm)
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e47 (a12.trans a30.symm)
  exact e32 (a9.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 8) with a8 | a8 | a8
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 19) with a19 | a19 | a19
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  exact e38 (a11.trans a25.symm)
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 18) with a18 | a18 | a18
  exact e54 (a17.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e32 (a9.trans a12.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e57 (a20.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e19 (a4.trans a23.symm)
  exact e46 (a12.trans a29.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e32 (a9.trans a12.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  exact e4 (a1.trans a10.symm)
  exact e35 (a11.trans a16.symm)
  exact e44 (a12.trans a24.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e32 (a9.trans a12.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e19 (a4.trans a23.symm)
  exact e3 (a0.trans a24.symm)
  exact e46 (a12.trans a29.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e32 (a9.trans a12.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  exact e0 (a0.trans a10.symm)
  exact e23 (a5.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e36 (a11.trans a18.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e56 (a19.trans a26.symm)
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 13) with a13 | a13 | a13
  rcases h3 (col 28) with a28 | a28 | a28
  exact e50 (a13.trans a28.symm)
  exact e11 (a2.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e49 (a13.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e29 (a8.trans a26.symm)
  exact e12 (a2.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  exact e9 (a2.trans a14.symm)
  rcases h3 (col 11) with a11 | a11 | a11
  rcases h3 (col 16) with a16 | a16 | a16
  exact e35 (a11.trans a16.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 13) with a13 | a13 | a13
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e61 (a25.trans a26.symm)
  exact e56 (a19.trans a26.symm)
  exact e32 (a9.trans a12.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e56 (a19.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e47 (a12.trans a30.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e57 (a20.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e19 (a4.trans a23.symm)
  exact e46 (a12.trans a29.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e55 (a17.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 13) with a13 | a13 | a13
  exact e49 (a13.trans a26.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e29 (a8.trans a26.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e24 (a6.trans a8.symm)
  exact e25 (a6.trans a12.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e39 (a12.trans a13.symm)
  exact e61 (a25.trans a26.symm)
  exact e56 (a19.trans a26.symm)
  exact e7 (a1.trans a29.symm)
  exact e32 (a9.trans a12.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e56 (a19.trans a26.symm)
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e47 (a12.trans a30.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  exact e21 (a5.trans a10.symm)
  exact e22 (a5.trans a12.symm)
  exact e4 (a1.trans a10.symm)
  exact e44 (a12.trans a24.symm)
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  exact e36 (a11.trans a18.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 10) with a10 | a10 | a10
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e25 (a6.trans a12.symm)
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e47 (a12.trans a30.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e32 (a9.trans a12.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e25 (a6.trans a12.symm)
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e47 (a12.trans a30.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e19 (a4.trans a23.symm)
  exact e3 (a0.trans a24.symm)
  exact e46 (a12.trans a29.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 27) with a27 | a27 | a27
  exact e59 (a21.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e25 (a6.trans a12.symm)
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e47 (a12.trans a30.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e7 (a1.trans a29.symm)
  exact e32 (a9.trans a12.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 26) with a26 | a26 | a26
  exact e29 (a8.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  exact e37 (a11.trans a19.symm)
  exact e26 (a6.trans a19.symm)
  exact e56 (a19.trans a26.symm)
  exact e25 (a6.trans a12.symm)
  exact e31 (a8.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e47 (a12.trans a30.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e0 (a0.trans a10.symm)
  exact e23 (a5.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e2 (a0.trans a18.symm)
  exact e41 (a12.trans a16.symm)
  exact e38 (a11.trans a25.symm)
  rcases h3 (col 18) with a18 | a18 | a18
  rcases h3 (col 5) with a5 | a5 | a5
  exact e23 (a5.trans a18.symm)
  rcases h3 (col 17) with a17 | a17 | a17
  exact e54 (a17.trans a18.symm)
  rcases h3 (col 19) with a19 | a19 | a19
  rcases h3 (col 26) with a26 | a26 | a26
  exact e56 (a19.trans a26.symm)
  exact e61 (a25.trans a26.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  exact e26 (a6.trans a19.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  rcases h3 (col 28) with a28 | a28 | a28
  exact e30 (a8.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e31 (a8.trans a30.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 27) with a27 | a27 | a27
  exact e10 (a2.trans a27.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  exact e8 (a2.trans a7.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 9) with a9 | a9 | a9
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 14) with a14 | a14 | a14
  exact e9 (a2.trans a14.symm)
  exact e14 (a3.trans a14.symm)
  rcases h3 (col 0) with a0 | a0 | a0
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  rcases h3 (col 16) with a16 | a16 | a16
  rcases h3 (col 1) with a1 | a1 | a1
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e18 (a4.trans a22.symm)
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e0 (a0.trans a10.symm)
  exact e4 (a1.trans a10.symm)
  exact e1 (a0.trans a16.symm)
  exact e35 (a11.trans a16.symm)
  exact e3 (a0.trans a24.symm)
  exact e44 (a12.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  rcases h3 (col 20) with a20 | a20 | a20
  exact e34 (a10.trans a20.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  rcases h3 (col 4) with a4 | a4 | a4
  exact e20 (a4.trans a29.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 23) with a23 | a23 | a23
  exact e53 (a15.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e19 (a4.trans a23.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e7 (a1.trans a29.symm)
  exact e46 (a12.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  rcases h3 (col 4) with a4 | a4 | a4
  exact e19 (a4.trans a23.symm)
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e58 (a21.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  exact e53 (a15.trans a23.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e18 (a4.trans a22.symm)
  exact e57 (a20.trans a23.symm)
  exact e5 (a1.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e21 (a5.trans a10.symm)
  exact e0 (a0.trans a10.symm)
  exact e32 (a9.trans a12.symm)
  exact e28 (a7.trans a21.symm)
  exact e59 (a21.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e12 (a2.trans a30.symm)
  exact e11 (a2.trans a28.symm)
  exact e47 (a12.trans a30.symm)
  exact e24 (a6.trans a8.symm)
  exact e29 (a8.trans a26.symm)
  exact e25 (a6.trans a12.symm)
  exact e55 (a17.trans a19.symm)
  exact e37 (a11.trans a19.symm)
  exact e42 (a12.trans a17.symm)
  exact e22 (a5.trans a12.symm)
  rcases h3 (col 5) with a5 | a5 | a5
  rcases h3 (col 17) with a17 | a17 | a17
  rcases h3 (col 19) with a19 | a19 | a19
  exact e55 (a17.trans a19.symm)
  rcases h3 (col 6) with a6 | a6 | a6
  rcases h3 (col 0) with a0 | a0 | a0
  rcases h3 (col 24) with a24 | a24 | a24
  exact e3 (a0.trans a24.symm)
  rcases h3 (col 16) with a16 | a16 | a16
  exact e1 (a0.trans a16.symm)
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e32 (a9.trans a12.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e57 (a20.trans a23.symm)
  exact e43 (a12.trans a20.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e19 (a4.trans a23.symm)
  exact e46 (a12.trans a29.symm)
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e0 (a0.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e7 (a1.trans a29.symm)
  exact e32 (a9.trans a12.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  exact e4 (a1.trans a10.symm)
  exact e35 (a11.trans a16.symm)
  exact e44 (a12.trans a24.symm)
  exact e2 (a0.trans a18.symm)
  rcases h3 (col 10) with a10 | a10 | a10
  exact e21 (a5.trans a10.symm)
  rcases h3 (col 20) with a20 | a20 | a20
  rcases h3 (col 1) with a1 | a1 | a1
  rcases h3 (col 29) with a29 | a29 | a29
  exact e7 (a1.trans a29.symm)
  rcases h3 (col 24) with a24 | a24 | a24
  exact e6 (a1.trans a24.symm)
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e52 (a15.trans a22.symm)
  exact e40 (a12.trans a15.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e32 (a9.trans a12.symm)
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e5 (a1.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e19 (a4.trans a23.symm)
  exact e3 (a0.trans a24.symm)
  exact e46 (a12.trans a29.symm)
  exact e4 (a1.trans a10.symm)
  rcases h3 (col 23) with a23 | a23 | a23
  exact e57 (a20.trans a23.symm)
  rcases h3 (col 15) with a15 | a15 | a15
  rcases h3 (col 4) with a4 | a4 | a4
  rcases h3 (col 9) with a9 | a9 | a9
  exact e17 (a4.trans a9.symm)
  rcases h3 (col 29) with a29 | a29 | a29
  exact e20 (a4.trans a29.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  rcases h3 (col 2) with a2 | a2 | a2
  exact e12 (a2.trans a30.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  rcases h3 (col 28) with a28 | a28 | a28
  rcases h3 (col 13) with a13 | a13 | a13
  exact e50 (a13.trans a28.symm)
  rcases h3 (col 26) with a26 | a26 | a26
  rcases h3 (col 2) with a2 | a2 | a2
  exact e11 (a2.trans a28.symm)
  rcases h3 (col 7) with a7 | a7 | a7
  rcases h3 (col 21) with a21 | a21 | a21
  exact e28 (a7.trans a21.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e10 (a2.trans a27.symm)
  exact e59 (a21.trans a27.symm)
  exact e58 (a21.trans a22.symm)
  exact e8 (a2.trans a7.symm)
  exact e27 (a7.trans a12.symm)
  rcases h3 (col 27) with a27 | a27 | a27
  rcases h3 (col 21) with a21 | a21 | a21
  exact e59 (a21.trans a27.symm)
  exact e33 (a9.trans a21.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e18 (a4.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  exact e62 (a27.trans a31.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e58 (a21.trans a22.symm)
  exact e15 (a3.trans a27.symm)
  exact e10 (a2.trans a27.symm)
  exact e49 (a13.trans a26.symm)
  exact e29 (a8.trans a26.symm)
  exact e39 (a12.trans a13.symm)
  exact e16 (a3.trans a28.symm)
  exact e30 (a8.trans a28.symm)
  exact e7 (a1.trans a29.symm)
  exact e32 (a9.trans a12.symm)
  exact e19 (a4.trans a23.symm)
  rcases h3 (col 22) with a22 | a22 | a22
  exact e52 (a15.trans a22.symm)
  rcases h3 (col 31) with a31 | a31 | a31
  rcases h3 (col 27) with a27 | a27 | a27
  exact e62 (a27.trans a31.symm)
  exact e15 (a3.trans a27.symm)
  rcases h3 (col 21) with a21 | a21 | a21
  rcases h3 (col 7) with a7 | a7 | a7
  exact e28 (a7.trans a21.symm)
  rcases h3 (col 2) with a2 | a2 | a2
  rcases h3 (col 28) with a28 | a28 | a28
  exact e11 (a2.trans a28.symm)
  exact e16 (a3.trans a28.symm)
  rcases h3 (col 8) with a8 | a8 | a8
  exact e24 (a6.trans a8.symm)
  rcases h3 (col 30) with a30 | a30 | a30
  exact e12 (a2.trans a30.symm)
  exact e31 (a8.trans a30.symm)
  exact e47 (a12.trans a30.symm)
  exact e30 (a8.trans a28.symm)
  exact e8 (a2.trans a7.symm)
  exact e10 (a2.trans a27.symm)
  exact e27 (a7.trans a12.symm)
  exact e58 (a21.trans a22.symm)
  exact e59 (a21.trans a27.symm)
  exact e60 (a22.trans a31.symm)
  exact e48 (a12.trans a31.symm)
  exact e18 (a4.trans a22.symm)
  exact e53 (a15.trans a23.symm)
  exact e40 (a12.trans a15.symm)
  exact e5 (a1.trans a23.symm)
  exact e34 (a10.trans a20.symm)
  exact e43 (a12.trans a20.symm)
  exact e0 (a0.trans a10.symm)
  exact e26 (a6.trans a19.symm)
  exact e25 (a6.trans a12.symm)
  exact e37 (a11.trans a19.symm)
  exact e54 (a17.trans a18.symm)
  exact e42 (a12.trans a17.symm)
  exact e23 (a5.trans a18.symm)
  exact e22 (a5.trans a12.symm)
  exact e36 (a11.trans a18.symm)
  exact e45 (a12.trans a25.symm)
  exact e13 (a3.trans a12.symm)
