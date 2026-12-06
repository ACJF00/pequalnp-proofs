import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27710_aux

theorem f3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem coreB :
    ∀ c25 : Fin 3,
    ∀ c24 : Fin 3,
    c24 ≠ c25 →
    ∀ c23 : Fin 3,
    c23 ≠ c24 →
    ∀ c22 : Fin 3,
    c22 ≠ c23 →
    ∀ c30 : Fin 3,
    c22 ≠ c30 →
    c25 ≠ c30 →
    ∀ c29 : Fin 3,
    c24 ≠ c29 →
    c29 ≠ c30 →
    ∀ c0 : Fin 3,
    c0 ≠ c29 →
    c0 ≠ c22 →
    ∀ c26 : Fin 3,
    c0 ≠ c26 →
    c25 ≠ c26 →
    ∀ c31 : Fin 3,
    c23 ≠ c31 →
    c26 ≠ c31 →
    c30 ≠ c31 →
    ∀ c27 : Fin 3,
    c22 ≠ c27 →
    c26 ≠ c27 →
    ∀ c28 : Fin 3,
    c23 ≠ c28 →
    c27 ≠ c28 →
    c28 ≠ c29 →
    ∀ c32 : Fin 3,
    c24 ≠ c32 →
    c27 ≠ c32 →
    c31 ≠ c32 →
    ∀ c33 : Fin 3,
    c0 ≠ c33 →
    c25 ≠ c33 →
    c28 ≠ c33 →
    c32 ≠ c33 → False := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem coreA :
    ∀ c6 : Fin 3,
    c6 = 0 →
    ∀ c0 : Fin 3,
    c0 = 1 →
    c0 ≠ c6 →
    ∀ c1 : Fin 3,
    c0 ≠ c1 →
    ∀ c7 : Fin 3,
    c1 ≠ c7 →
    c6 ≠ c7 →
    ∀ c2 : Fin 3,
    c1 ≠ c2 →
    ∀ c8 : Fin 3,
    c0 ≠ c8 →
    c2 ≠ c8 →
    ∀ c3 : Fin 3,
    c2 ≠ c3 →
    ∀ c9 : Fin 3,
    c1 ≠ c9 →
    c3 ≠ c9 →
    ∀ c15 : Fin 3,
    c7 ≠ c15 →
    c9 ≠ c15 →
    ∀ c21 : Fin 3,
    c15 ≠ c21 →
    ∀ c14 : Fin 3,
    c8 ≠ c14 →
    c14 ≠ c21 →
    ∀ c13 : Fin 3,
    c0 ≠ c13 →
    c13 ≠ c14 →
    ∀ c5 : Fin 3,
    c5 ≠ c6 →
    c5 ≠ c13 →
    ∀ c4 : Fin 3,
    c3 ≠ c4 →
    c4 ≠ c5 →
    ∀ c10 : Fin 3,
    c2 ≠ c10 →
    c4 ≠ c10 →
    ∀ c16 : Fin 3,
    c8 ≠ c16 →
    c10 ≠ c16 →
    c16 ≠ c21 →
    ∀ c11 : Fin 3,
    c3 ≠ c11 →
    c5 ≠ c11 →
    ∀ c17 : Fin 3,
    c9 ≠ c17 →
    c11 ≠ c17 →
    c17 ≠ c21 →
    ∀ c19 : Fin 3,
    c11 ≠ c19 →
    c13 ≠ c19 →
    c19 ≠ c21 →
    ∀ c12 : Fin 3,
    c4 ≠ c12 →
    c6 ≠ c12 →
    ∀ c18 : Fin 3,
    c10 ≠ c18 →
    c12 ≠ c18 →
    c18 ≠ c21 →
    ∀ c20 : Fin 3,
    c7 ≠ c20 →
    c12 ≠ c20 →
    c20 ≠ c21 → False := by decide +kernel

theorem genA (c0 : Fin 3) (c1 : Fin 3) (c2 : Fin 3) (c3 : Fin 3) (c4 : Fin 3) (c5 : Fin 3) (c6 : Fin 3) (c7 : Fin 3) (c8 : Fin 3) (c9 : Fin 3) (c10 : Fin 3) (c11 : Fin 3) (c12 : Fin 3) (c13 : Fin 3) (c14 : Fin 3) (c15 : Fin 3) (c16 : Fin 3) (c17 : Fin 3) (c18 : Fin 3) (c19 : Fin 3) (c20 : Fin 3) (c21 : Fin 3)
    (h0_6 : c0 ≠ c6) (h0_8 : c0 ≠ c8) (h0_13 : c0 ≠ c13) (h1_2 : c1 ≠ c2) (h1_7 : c1 ≠ c7) (h1_9 : c1 ≠ c9) (h2_3 : c2 ≠ c3) (h2_8 : c2 ≠ c8) (h2_10 : c2 ≠ c10) (h3_4 : c3 ≠ c4) (h3_9 : c3 ≠ c9) (h3_11 : c3 ≠ c11) (h4_5 : c4 ≠ c5) (h4_10 : c4 ≠ c10) (h4_12 : c4 ≠ c12) (h5_6 : c5 ≠ c6) (h5_11 : c5 ≠ c11) (h5_13 : c5 ≠ c13) (h6_7 : c6 ≠ c7) (h6_12 : c6 ≠ c12) (h7_15 : c7 ≠ c15) (h7_20 : c7 ≠ c20) (h8_14 : c8 ≠ c14) (h8_16 : c8 ≠ c16) (h9_15 : c9 ≠ c15) (h9_17 : c9 ≠ c17) (h10_16 : c10 ≠ c16) (h10_18 : c10 ≠ c18) (h11_17 : c11 ≠ c17) (h11_19 : c11 ≠ c19) (h12_18 : c12 ≠ c18) (h12_20 : c12 ≠ c20) (h13_14 : c13 ≠ c14) (h13_19 : c13 ≠ c19) (h14_21 : c14 ≠ c21) (h15_21 : c15 ≠ c21) (h16_21 : c16 ≠ c21) (h17_21 : c17 ≠ c21) (h18_21 : c18 ≠ c21) (h19_21 : c19 ≠ c21) (h20_21 : c20 ≠ c21) (h0_1 : c0 ≠ c1) : False := by
  rcases f3 c6 with h6 | h6 | h6 <;> rcases f3 c0 with h0 | h0 | h0
  all_goals first
    | exact absurd (h0.trans h6.symm) h0_6
    | exact (fun (σ : Fin 3 → Fin 3) (hσ : ∀ x y : Fin 3, x ≠ y → σ x ≠ σ y) (hs6 : σ c6 = 0) (hs0 : σ c0 = 1) => coreA (σ c6) hs6 (σ c0) hs0 (hσ _ _ h0_6) (σ c1) (hσ _ _ h0_1) (σ c7) (hσ _ _ h1_7) (hσ _ _ h6_7) (σ c2) (hσ _ _ h1_2) (σ c8) (hσ _ _ h0_8) (hσ _ _ h2_8) (σ c3) (hσ _ _ h2_3) (σ c9) (hσ _ _ h1_9) (hσ _ _ h3_9) (σ c15) (hσ _ _ h7_15) (hσ _ _ h9_15) (σ c21) (hσ _ _ h15_21) (σ c14) (hσ _ _ h8_14) (hσ _ _ h14_21) (σ c13) (hσ _ _ h0_13) (hσ _ _ h13_14) (σ c5) (hσ _ _ h5_6) (hσ _ _ h5_13) (σ c4) (hσ _ _ h3_4) (hσ _ _ h4_5) (σ c10) (hσ _ _ h2_10) (hσ _ _ h4_10) (σ c16) (hσ _ _ h8_16) (hσ _ _ h10_16) (hσ _ _ h16_21) (σ c11) (hσ _ _ h3_11) (hσ _ _ h5_11) (σ c17) (hσ _ _ h9_17) (hσ _ _ h11_17) (hσ _ _ h17_21) (σ c19) (hσ _ _ h11_19) (hσ _ _ h13_19) (hσ _ _ h19_21) (σ c12) (hσ _ _ h4_12) (hσ _ _ h6_12) (σ c18) (hσ _ _ h10_18) (hσ _ _ h12_18) (hσ _ _ h18_21) (σ c20) (hσ _ _ h7_20) (hσ _ _ h12_20) (hσ _ _ h20_21)) (fun x => ![0, 1, 2] x) (by decide) (by rw [h6]; rfl) (by rw [h0]; rfl)
    | exact (fun (σ : Fin 3 → Fin 3) (hσ : ∀ x y : Fin 3, x ≠ y → σ x ≠ σ y) (hs6 : σ c6 = 0) (hs0 : σ c0 = 1) => coreA (σ c6) hs6 (σ c0) hs0 (hσ _ _ h0_6) (σ c1) (hσ _ _ h0_1) (σ c7) (hσ _ _ h1_7) (hσ _ _ h6_7) (σ c2) (hσ _ _ h1_2) (σ c8) (hσ _ _ h0_8) (hσ _ _ h2_8) (σ c3) (hσ _ _ h2_3) (σ c9) (hσ _ _ h1_9) (hσ _ _ h3_9) (σ c15) (hσ _ _ h7_15) (hσ _ _ h9_15) (σ c21) (hσ _ _ h15_21) (σ c14) (hσ _ _ h8_14) (hσ _ _ h14_21) (σ c13) (hσ _ _ h0_13) (hσ _ _ h13_14) (σ c5) (hσ _ _ h5_6) (hσ _ _ h5_13) (σ c4) (hσ _ _ h3_4) (hσ _ _ h4_5) (σ c10) (hσ _ _ h2_10) (hσ _ _ h4_10) (σ c16) (hσ _ _ h8_16) (hσ _ _ h10_16) (hσ _ _ h16_21) (σ c11) (hσ _ _ h3_11) (hσ _ _ h5_11) (σ c17) (hσ _ _ h9_17) (hσ _ _ h11_17) (hσ _ _ h17_21) (σ c19) (hσ _ _ h11_19) (hσ _ _ h13_19) (hσ _ _ h19_21) (σ c12) (hσ _ _ h4_12) (hσ _ _ h6_12) (σ c18) (hσ _ _ h10_18) (hσ _ _ h12_18) (hσ _ _ h18_21) (σ c20) (hσ _ _ h7_20) (hσ _ _ h12_20) (hσ _ _ h20_21)) (fun x => ![0, 2, 1] x) (by decide) (by rw [h6]; rfl) (by rw [h0]; rfl)
    | exact (fun (σ : Fin 3 → Fin 3) (hσ : ∀ x y : Fin 3, x ≠ y → σ x ≠ σ y) (hs6 : σ c6 = 0) (hs0 : σ c0 = 1) => coreA (σ c6) hs6 (σ c0) hs0 (hσ _ _ h0_6) (σ c1) (hσ _ _ h0_1) (σ c7) (hσ _ _ h1_7) (hσ _ _ h6_7) (σ c2) (hσ _ _ h1_2) (σ c8) (hσ _ _ h0_8) (hσ _ _ h2_8) (σ c3) (hσ _ _ h2_3) (σ c9) (hσ _ _ h1_9) (hσ _ _ h3_9) (σ c15) (hσ _ _ h7_15) (hσ _ _ h9_15) (σ c21) (hσ _ _ h15_21) (σ c14) (hσ _ _ h8_14) (hσ _ _ h14_21) (σ c13) (hσ _ _ h0_13) (hσ _ _ h13_14) (σ c5) (hσ _ _ h5_6) (hσ _ _ h5_13) (σ c4) (hσ _ _ h3_4) (hσ _ _ h4_5) (σ c10) (hσ _ _ h2_10) (hσ _ _ h4_10) (σ c16) (hσ _ _ h8_16) (hσ _ _ h10_16) (hσ _ _ h16_21) (σ c11) (hσ _ _ h3_11) (hσ _ _ h5_11) (σ c17) (hσ _ _ h9_17) (hσ _ _ h11_17) (hσ _ _ h17_21) (σ c19) (hσ _ _ h11_19) (hσ _ _ h13_19) (hσ _ _ h19_21) (σ c12) (hσ _ _ h4_12) (hσ _ _ h6_12) (σ c18) (hσ _ _ h10_18) (hσ _ _ h12_18) (hσ _ _ h18_21) (σ c20) (hσ _ _ h7_20) (hσ _ _ h12_20) (hσ _ _ h20_21)) (fun x => ![1, 0, 2] x) (by decide) (by rw [h6]; rfl) (by rw [h0]; rfl)
    | exact (fun (σ : Fin 3 → Fin 3) (hσ : ∀ x y : Fin 3, x ≠ y → σ x ≠ σ y) (hs6 : σ c6 = 0) (hs0 : σ c0 = 1) => coreA (σ c6) hs6 (σ c0) hs0 (hσ _ _ h0_6) (σ c1) (hσ _ _ h0_1) (σ c7) (hσ _ _ h1_7) (hσ _ _ h6_7) (σ c2) (hσ _ _ h1_2) (σ c8) (hσ _ _ h0_8) (hσ _ _ h2_8) (σ c3) (hσ _ _ h2_3) (σ c9) (hσ _ _ h1_9) (hσ _ _ h3_9) (σ c15) (hσ _ _ h7_15) (hσ _ _ h9_15) (σ c21) (hσ _ _ h15_21) (σ c14) (hσ _ _ h8_14) (hσ _ _ h14_21) (σ c13) (hσ _ _ h0_13) (hσ _ _ h13_14) (σ c5) (hσ _ _ h5_6) (hσ _ _ h5_13) (σ c4) (hσ _ _ h3_4) (hσ _ _ h4_5) (σ c10) (hσ _ _ h2_10) (hσ _ _ h4_10) (σ c16) (hσ _ _ h8_16) (hσ _ _ h10_16) (hσ _ _ h16_21) (σ c11) (hσ _ _ h3_11) (hσ _ _ h5_11) (σ c17) (hσ _ _ h9_17) (hσ _ _ h11_17) (hσ _ _ h17_21) (σ c19) (hσ _ _ h11_19) (hσ _ _ h13_19) (hσ _ _ h19_21) (σ c12) (hσ _ _ h4_12) (hσ _ _ h6_12) (σ c18) (hσ _ _ h10_18) (hσ _ _ h12_18) (hσ _ _ h18_21) (σ c20) (hσ _ _ h7_20) (hσ _ _ h12_20) (hσ _ _ h20_21)) (fun x => ![1, 2, 0] x) (by decide) (by rw [h6]; rfl) (by rw [h0]; rfl)
    | exact (fun (σ : Fin 3 → Fin 3) (hσ : ∀ x y : Fin 3, x ≠ y → σ x ≠ σ y) (hs6 : σ c6 = 0) (hs0 : σ c0 = 1) => coreA (σ c6) hs6 (σ c0) hs0 (hσ _ _ h0_6) (σ c1) (hσ _ _ h0_1) (σ c7) (hσ _ _ h1_7) (hσ _ _ h6_7) (σ c2) (hσ _ _ h1_2) (σ c8) (hσ _ _ h0_8) (hσ _ _ h2_8) (σ c3) (hσ _ _ h2_3) (σ c9) (hσ _ _ h1_9) (hσ _ _ h3_9) (σ c15) (hσ _ _ h7_15) (hσ _ _ h9_15) (σ c21) (hσ _ _ h15_21) (σ c14) (hσ _ _ h8_14) (hσ _ _ h14_21) (σ c13) (hσ _ _ h0_13) (hσ _ _ h13_14) (σ c5) (hσ _ _ h5_6) (hσ _ _ h5_13) (σ c4) (hσ _ _ h3_4) (hσ _ _ h4_5) (σ c10) (hσ _ _ h2_10) (hσ _ _ h4_10) (σ c16) (hσ _ _ h8_16) (hσ _ _ h10_16) (hσ _ _ h16_21) (σ c11) (hσ _ _ h3_11) (hσ _ _ h5_11) (σ c17) (hσ _ _ h9_17) (hσ _ _ h11_17) (hσ _ _ h17_21) (σ c19) (hσ _ _ h11_19) (hσ _ _ h13_19) (hσ _ _ h19_21) (σ c12) (hσ _ _ h4_12) (hσ _ _ h6_12) (σ c18) (hσ _ _ h10_18) (hσ _ _ h12_18) (hσ _ _ h18_21) (σ c20) (hσ _ _ h7_20) (hσ _ _ h12_20) (hσ _ _ h20_21)) (fun x => ![2, 0, 1] x) (by decide) (by rw [h6]; rfl) (by rw [h0]; rfl)
    | exact (fun (σ : Fin 3 → Fin 3) (hσ : ∀ x y : Fin 3, x ≠ y → σ x ≠ σ y) (hs6 : σ c6 = 0) (hs0 : σ c0 = 1) => coreA (σ c6) hs6 (σ c0) hs0 (hσ _ _ h0_6) (σ c1) (hσ _ _ h0_1) (σ c7) (hσ _ _ h1_7) (hσ _ _ h6_7) (σ c2) (hσ _ _ h1_2) (σ c8) (hσ _ _ h0_8) (hσ _ _ h2_8) (σ c3) (hσ _ _ h2_3) (σ c9) (hσ _ _ h1_9) (hσ _ _ h3_9) (σ c15) (hσ _ _ h7_15) (hσ _ _ h9_15) (σ c21) (hσ _ _ h15_21) (σ c14) (hσ _ _ h8_14) (hσ _ _ h14_21) (σ c13) (hσ _ _ h0_13) (hσ _ _ h13_14) (σ c5) (hσ _ _ h5_6) (hσ _ _ h5_13) (σ c4) (hσ _ _ h3_4) (hσ _ _ h4_5) (σ c10) (hσ _ _ h2_10) (hσ _ _ h4_10) (σ c16) (hσ _ _ h8_16) (hσ _ _ h10_16) (hσ _ _ h16_21) (σ c11) (hσ _ _ h3_11) (hσ _ _ h5_11) (σ c17) (hσ _ _ h9_17) (hσ _ _ h11_17) (hσ _ _ h17_21) (σ c19) (hσ _ _ h11_19) (hσ _ _ h13_19) (hσ _ _ h19_21) (σ c12) (hσ _ _ h4_12) (hσ _ _ h6_12) (σ c18) (hσ _ _ h10_18) (hσ _ _ h12_18) (hσ _ _ h18_21) (σ c20) (hσ _ _ h7_20) (hσ _ _ h12_20) (hσ _ _ h20_21)) (fun x => ![2, 1, 0] x) (by decide) (by rw [h6]; rfl) (by rw [h0]; rfl)

end PEqualNP.Outside.L_lib_27710_aux

theorem PEqualNP.Outside.L_lib_27710 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 8), (0, 13), (0, 26), (0, 29), (0, 33), (1, 2), (1, 7), (1, 9), (1, 22), (2, 3), (2, 8), (2, 10), (3, 4), (3, 9), (3, 11), (4, 5), (4, 10), (4, 12), (5, 6), (5, 11), (5, 13), (6, 7), (6, 12), (7, 15), (7, 20), (8, 14), (8, 16), (9, 15), (9, 17), (10, 16), (10, 18), (11, 17), (11, 19), (12, 18), (12, 20), (13, 14), (13, 19), (14, 21), (15, 21), (16, 21), (17, 21), (18, 21), (19, 21), (20, 21), (22, 23), (22, 27), (22, 30), (23, 24), (23, 28), (23, 31), (24, 25), (24, 29), (24, 32), (25, 26), (25, 30), (25, 33), (26, 27), (26, 31), (27, 28), (27, 32), (28, 29), (28, 33), (29, 30), (30, 31), (31, 32), (32, 33)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl ⟨col, h⟩
  have h01e : col 0 = col 1 := by
    by_contra h01
    exact PEqualNP.Outside.L_lib_27710_aux.genA (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8) (col 9) (col 10) (col 11) (col 12) (col 13) (col 14) (col 15) (col 16) (col 17) (col 18) (col 19) (col 20) (col 21) (h (0, 6) (by simp)) (h (0, 8) (by simp)) (h (0, 13) (by simp)) (h (1, 2) (by simp)) (h (1, 7) (by simp)) (h (1, 9) (by simp)) (h (2, 3) (by simp)) (h (2, 8) (by simp)) (h (2, 10) (by simp)) (h (3, 4) (by simp)) (h (3, 9) (by simp)) (h (3, 11) (by simp)) (h (4, 5) (by simp)) (h (4, 10) (by simp)) (h (4, 12) (by simp)) (h (5, 6) (by simp)) (h (5, 11) (by simp)) (h (5, 13) (by simp)) (h (6, 7) (by simp)) (h (6, 12) (by simp)) (h (7, 15) (by simp)) (h (7, 20) (by simp)) (h (8, 14) (by simp)) (h (8, 16) (by simp)) (h (9, 15) (by simp)) (h (9, 17) (by simp)) (h (10, 16) (by simp)) (h (10, 18) (by simp)) (h (11, 17) (by simp)) (h (11, 19) (by simp)) (h (12, 18) (by simp)) (h (12, 20) (by simp)) (h (13, 14) (by simp)) (h (13, 19) (by simp)) (h (14, 21) (by simp)) (h (15, 21) (by simp)) (h (16, 21) (by simp)) (h (17, 21) (by simp)) (h (18, 21) (by simp)) (h (19, 21) (by simp)) (h (20, 21) (by simp)) h01
  exact PEqualNP.Outside.L_lib_27710_aux.coreB (col 25) (col 24) (h (24, 25) (by simp)) (col 23) (h (23, 24) (by simp)) (col 22) (h (22, 23) (by simp)) (col 30) (h (22, 30) (by simp)) (h (25, 30) (by simp)) (col 29) (h (24, 29) (by simp)) (h (29, 30) (by simp)) (col 0) (h (0, 29) (by simp)) (by rw [h01e]; exact h (1, 22) (by simp)) (col 26) (h (0, 26) (by simp)) (h (25, 26) (by simp)) (col 31) (h (23, 31) (by simp)) (h (26, 31) (by simp)) (h (30, 31) (by simp)) (col 27) (h (22, 27) (by simp)) (h (26, 27) (by simp)) (col 28) (h (23, 28) (by simp)) (h (27, 28) (by simp)) (h (28, 29) (by simp)) (col 32) (h (24, 32) (by simp)) (h (27, 32) (by simp)) (h (31, 32) (by simp)) (col 33) (h (0, 33) (by simp)) (h (25, 33) (by simp)) (h (28, 33) (by simp)) (h (32, 33) (by simp))
