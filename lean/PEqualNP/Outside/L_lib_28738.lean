import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28738_aux

theorem extra (L : List ℕ) (a b : ℕ) (h : 3 ≤ L.toFinset.card) : ∃ w ∈ L, w ≠ a ∧ w ≠ b := by
  by_contra hc
  push_neg at hc
  have hs : L.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hc x hx hxa]
  have h1 := Finset.card_le_card hs
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

theorem consK {M : List (List ℕ)} {K : List (ℕ × ℕ)} {a b : ℕ} (h : b ∈ M.getD a [])
    (hK : ∀ e ∈ K, e.2 ∈ M.getD e.1 []) : ∀ e ∈ (a, b) :: K, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact h
  · exact hK e he

theorem nilK {M : List (List ℕ)} : ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 [] := by
  simp

theorem walk (M : List (List ℕ)) (A : List (ℕ × ℕ)) (hA : ∀ e ∈ A, e.2 ∈ M.getD e.1 [])
    (F S : List ℕ) (s : ℕ) (hs : s ∈ S)
    (hc : ∀ v ∈ S, F.getD v 0 ∈ S ∧ (v, F.getD v 0) ∈ A) :
    ∀ i, (fun v => F.getD v 0)^[i] s ∈ S ∧
      (fun v => F.getD v 0)^[i+1] s ∈ M.getD ((fun v => F.getD v 0)^[i] s) [] := by
  have h1 : ∀ i, (fun v => F.getD v 0)^[i] s ∈ S := by
    intro i
    induction i with
    | zero => simpa using hs
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hc _ ih).1
  intro i
  refine ⟨h1 i, ?_⟩
  rw [Function.iterate_succ_apply']
  exact hA _ (hc _ (h1 i)).2

theorem finish (M : List (List ℕ)) (A : List (ℕ × ℕ)) (hA : ∀ e ∈ A, e.2 ∈ M.getD e.1 [])
    (F G S T : List ℕ)
    (h : 5 ∈ S ∧ 8 ∈ T ∧ (∀ v ∈ S, F.getD v 0 ∈ S ∧ (v, F.getD v 0) ∈ A) ∧
      (∀ v ∈ T, G.getD v 0 ∈ T ∧ (v, G.getD v 0) ∈ A) ∧ ∀ v ∈ S, v ∉ T) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨h5, h8, hS, hT, hd⟩ := h
  have wp := walk M A hA F S 5 h5 hS
  have wq := walk M A hA G T 8 h8 hT
  refine ⟨fun i => (fun v => F.getD v 0)^[i] 5, fun i => (fun v => G.getD v 0)^[i] 8, rfl, rfl,
    fun i => ⟨(wp i).2, (wq i).2⟩, ?_⟩
  intro i j heq
  have h2 := (wq j).1
  have h3 : (fun v => F.getD v 0)^[i] 5 = (fun v => G.getD v 0)^[j] 8 := heq
  rw [← h3] at h2
  exact hd _ (wp i).1 h2


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem br0 (M : List (List ℕ)) (h : ∀ v : ℕ, v < 11 → (∀ w ∈ ([[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (hx9 : 0 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have a0_1 := (h 0 (by norm_num)).1 1 (by decide)
  have a0_7 := (h 0 (by norm_num)).1 7 (by decide)
  have a1_2 := (h 1 (by norm_num)).1 2 (by decide)
  have a1_8 := (h 1 (by norm_num)).1 8 (by decide)
  have a2_3 := (h 2 (by norm_num)).1 3 (by decide)
  have a2_4 := (h 2 (by norm_num)).1 4 (by decide)
  have a3_4 := (h 3 (by norm_num)).1 4 (by decide)
  have a3_9 := (h 3 (by norm_num)).1 9 (by decide)
  have a4_5 := (h 4 (by norm_num)).1 5 (by decide)
  have a4_10 := (h 4 (by norm_num)).1 10 (by decide)
  have a5_0 := (h 5 (by norm_num)).1 0 (by decide)
  have a5_6 := (h 5 (by norm_num)).1 6 (by decide)
  have a6_0 := (h 6 (by norm_num)).1 0 (by decide)
  have a6_1 := (h 6 (by norm_num)).1 1 (by decide)
  have a7_1 := (h 7 (by norm_num)).1 1 (by decide)
  have a7_2 := (h 7 (by norm_num)).1 2 (by decide)
  have a8_2 := (h 8 (by norm_num)).1 2 (by decide)
  have a8_3 := (h 8 (by norm_num)).1 3 (by decide)
  have a9_4 := (h 9 (by norm_num)).1 4 (by decide)
  have a9_5 := (h 9 (by norm_num)).1 5 (by decide)
  have a10_5 := (h 10 (by norm_num)).1 5 (by decide)
  have a10_6 := (h 10 (by norm_num)).1 6 (by decide)
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 8 (h 1 (by norm_num)).2.2
  have hxr1 := (h 1 (by norm_num)).2.1 _ hx1
  obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (h 2 (by norm_num)).2.2
  have hxr2 := (h 2 (by norm_num)).2.1 _ hx2
  obtain ⟨x3, hx3, hxa3, hxb3⟩ := extra _ 4 9 (h 3 (by norm_num)).2.2
  have hxr3 := (h 3 (by norm_num)).2.1 _ hx3
  obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 5 10 (h 4 (by norm_num)).2.2
  have hxr4 := (h 4 (by norm_num)).2.1 _ hx4
  obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 0 6 (h 5 (by norm_num)).2.2
  have hxr5 := (h 5 (by norm_num)).2.1 _ hx5
  obtain ⟨x6, hx6, hxa6, hxb6⟩ := extra _ 0 1 (h 6 (by norm_num)).2.2
  have hxr6 := (h 6 (by norm_num)).2.1 _ hx6
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 1 2 (h 7 (by norm_num)).2.2
  have hxr7 := (h 7 (by norm_num)).2.1 _ hx7
  obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (h 8 (by norm_num)).2.2
  have hxr8 := (h 8 (by norm_num)).2.1 _ hx8
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 5 6 (h 10 (by norm_num)).2.2
  have hxr10 := (h 10 (by norm_num)).2.1 _ hx10
  have c1 : x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 := by omega
  rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have c2 : x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 ∨ x7 = 10 := by omega
    rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK))))))))))) [7, 0, 0, 9, 0, 0, 0, 3, 0, 5, 0] [0, 2, 4, 0, 10, 0, 1, 0, 2, 0, 6] [0, 3, 5, 7, 9] [1, 2, 4, 6, 8, 10] (by decide +kernel)
    · have c3 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
      rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 4, 10, 0, 1, 0, 3, 0, 6] [0, 2, 5, 7] [1, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK hx2 (consK a1_2 nilK))))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0] [0, 4, 5, 7] [1, 2, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 5, 0, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 4, 10, 0, 1, 0, 3, 0, 6] [0, 2, 5, 7] [1, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK hx2 (consK a6_1 (consK a1_2 nilK)))))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 2, 6, 0, 0, 0, 1, 0, 2, 0, 0] [0, 4, 5, 7] [1, 2, 6, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 7, 0, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 4, 10, 0, 1, 0, 3, 0, 6] [0, 2, 5, 7] [1, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK hx2 nilK)))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 4, 5, 7] [2, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 9, 0, 0, 0, 0, 2, 0, 5, 0] [0, 8, 0, 4, 10, 0, 1, 0, 3, 0, 6] [0, 2, 5, 7, 9] [1, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK hx2 (consK a10_6 (consK a6_1 (consK a1_2 nilK))))))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 2, 10, 0, 0, 0, 1, 0, 2, 0, 6] [0, 4, 5, 7] [1, 2, 6, 8, 10] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
    · exact finish M _ (consK hx5 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a0_7 (consK hx7 (consK a6_0 nilK)))))))))) [0, 2, 4, 0, 5, 1, 0, 0, 0, 0, 0] [7, 0, 0, 9, 0, 0, 0, 6, 3, 0, 0] [1, 2, 4, 5] [0, 3, 6, 7, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a0_7 (consK hx7 nilK)))))))))) [0, 2, 4, 0, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 9, 0, 0, 0, 8, 3, 0, 0] [1, 2, 4, 5, 6] [0, 3, 7, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK))))))))))) [7, 0, 0, 0, 0, 0, 0, 9, 0, 5, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7, 9] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
    · exact finish M _ (consK hx5 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a0_7 (consK hx7 (consK a10_6 (consK a6_0 nilK))))))))))) [0, 2, 4, 0, 5, 1, 0, 0, 0, 0, 0] [7, 0, 0, 9, 0, 0, 0, 10, 3, 0, 6] [1, 2, 4, 5] [0, 3, 6, 7, 8, 9, 10] (by decide +kernel)
  · exact finish M _ (consK hx5 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a0_1 (consK a1_8 nilK)))))))) [0, 0, 4, 0, 5, 2, 0, 0, 0, 0, 0] [1, 8, 0, 9, 0, 0, 0, 0, 3, 0, 0] [2, 4, 5] [0, 1, 3, 8, 9] (by decide +kernel)
  · exact finish M _ (consK hx5 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK a0_1 (consK a1_2 nilK)))))))))) [0, 0, 0, 9, 0, 3, 0, 0, 0, 5, 0] [1, 2, 4, 0, 10, 0, 0, 0, 2, 0, 6] [3, 5, 9] [0, 1, 2, 4, 6, 8, 10] (by decide +kernel)
  · exact finish M _ (consK hx5 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 5, 4, 0, 0, 0, 0, 0] [1, 2, 3, 9, 0, 0, 0, 0, 2, 0, 0] [4, 5] [0, 1, 2, 3, 8, 9] (by decide +kernel)
  · exact finish M _ (consK hx5 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a0_1 (consK a1_8 nilK))))))))) [0, 0, 4, 0, 5, 7, 0, 2, 0, 0, 0] [1, 8, 0, 9, 0, 0, 0, 0, 3, 0, 0] [2, 4, 5, 7] [0, 1, 3, 8, 9] (by decide +kernel)
  · have c4 : x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 := by omega
    rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finish M _ (consK a5_6 (consK hx6 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a0_1 (consK a1_8 nilK))))))))) [0, 0, 4, 0, 5, 6, 2, 0, 0, 0, 0] [1, 8, 0, 9, 0, 0, 0, 0, 3, 0, 0] [2, 4, 5, 6] [0, 1, 3, 8, 9] (by decide +kernel)
    · have c5 : x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 7 ∨ x1 = 9 ∨ x1 = 10 := by omega
      rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 3, 0, 2, 0, 6] [0, 1, 5] [2, 3, 4, 6, 8, 10] (by decide +kernel)
      · have c6 : x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 := by omega
        rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact finish M _ (consK a5_6 (consK hx6 (consK a3_4 (consK a4_5 (consK hx8 (consK a0_1 (consK a1_8 nilK))))))) [0, 0, 0, 4, 5, 6, 3, 0, 0, 0, 0] [1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6] [0, 1, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a1_8 nilK)))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0] [0, 2, 3, 4, 5, 7] [1, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_9 (consK a9_5 (consK hx8 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 3, 9, 0, 0, 0, 2, 0, 5, 0] [0, 8, 0, 0, 10, 0, 1, 0, 4, 0, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 10] (by decide +kernel)
        · have c7 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
          rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
          · have c8 : x10 = 0 ∨ x10 = 1 ∨ x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 := by omega
            rcases c8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 (consK a0_7 (consK a7_2 nilK))))))))))) [0, 3, 0, 9, 0, 6, 1, 0, 0, 5, 0] [7, 0, 4, 0, 10, 0, 0, 2, 2, 0, 0] [1, 3, 5, 6, 9] [0, 2, 4, 7, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a1_8 nilK)))))))))) [7, 0, 6, 0, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 4, 10, 0, 0, 0, 3, 0, 1] [0, 2, 5, 6, 7] [1, 3, 4, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 0, 2] [0, 1, 3, 5, 9] [2, 4, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 3] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 4] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 (consK a7_2 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 2, 2, 0, 7] [0, 1, 3, 5, 9] [2, 4, 7, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 8] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a9_4 nilK)))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 4, 9] [0, 1, 2, 5, 6] [3, 4, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 3, 0, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 3, 4, 5] [2, 8] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 9, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 9] [3, 4, 6, 8, 10] (by decide +kernel)
          · have c9 : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 := by omega
            rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK hx4 (consK a0_7 (consK a7_2 nilK)))))))))) [0, 3, 0, 9, 0, 6, 1, 0, 0, 5, 0] [7, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0] [1, 3, 5, 6, 9] [0, 2, 4, 7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a1_8 nilK))))))))) [7, 0, 10, 0, 0, 0, 0, 2, 0, 0, 5] [0, 8, 0, 4, 1, 0, 0, 0, 3, 0, 0] [0, 2, 5, 7, 10] [1, 3, 4, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK hx4 nilK)))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 2, 0, 0, 0, 2, 0, 0] [0, 1, 3, 5, 9] [2, 4, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 3, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx6 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 6, 0, 3, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 6, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK hx4 (consK a7_2 nilK))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 7, 0, 0, 2, 2, 0, 0] [0, 1, 3, 5, 9] [2, 4, 7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 8, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a9_4 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 9, 0, 0, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 8, 9] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 1, 0, 6, 0, 0] [0, 2, 3, 4, 5, 7] [1, 6, 8] (by decide +kernel)
        · exact finish M _ (consK a5_6 (consK hx6 (consK a3_4 (consK a4_5 (consK hx8 (consK a7_1 (consK a1_8 nilK))))))) [0, 0, 0, 4, 5, 6, 3, 0, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 1, 7, 0, 0] [3, 4, 5, 6] [1, 7, 8] (by decide +kernel)
        · exact finish M _ (consK a5_6 (consK hx6 (consK a3_4 (consK a4_5 (consK hx8 (consK hx9 (consK a0_1 (consK a1_8 nilK)))))))) [0, 0, 0, 4, 5, 6, 3, 0, 0, 0, 0] [1, 8, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6] [0, 1, 8, 9] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 1, 0, 10, 0, 6] [0, 2, 3, 4, 5, 7] [1, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_7 (consK a7_2 nilK)))))))))) [0, 4, 0, 0, 5, 6, 1, 0, 0, 0, 0] [7, 0, 3, 9, 0, 0, 0, 2, 2, 0, 0] [1, 4, 5, 6] [0, 2, 3, 7, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 3, 0, 2, 0, 6] [0, 1, 5] [2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_7 (consK a7_2 nilK))))))))) [0, 6, 0, 0, 0, 6, 1, 0, 0, 0, 0] [7, 0, 3, 9, 0, 0, 0, 2, 2, 0, 0] [1, 5, 6] [0, 2, 3, 7, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 4, 10, 0, 3, 0, 2, 0, 6] [0, 1, 5, 7] [2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 3, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_7 (consK a7_2 nilK)))))))))) [0, 10, 0, 0, 0, 6, 1, 0, 0, 0, 5] [7, 0, 3, 9, 0, 0, 0, 2, 2, 0, 0] [1, 5, 6, 10] [0, 2, 3, 7, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_6 (consK hx6 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_1 (consK a1_2 nilK))))))))) [0, 0, 0, 0, 5, 6, 4, 0, 0, 0, 0] [1, 2, 3, 9, 0, 0, 0, 0, 2, 0, 0] [4, 5, 6] [0, 1, 2, 3, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_6 (consK hx6 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0] [1, 2, 3, 9, 0, 0, 0, 0, 2, 0, 0] [5, 6] [0, 1, 2, 3, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_6 (consK hx6 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a0_1 (consK a1_8 nilK)))))))))) [0, 0, 4, 0, 5, 6, 7, 2, 0, 0, 0] [1, 8, 0, 9, 0, 0, 0, 0, 3, 0, 0] [2, 4, 5, 6, 7] [0, 1, 3, 8, 9] (by decide +kernel)
    · have c10 : x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 7 ∨ x1 = 9 ∨ x1 = 10 := by omega
      rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 8, 0, 2, 0, 6] [0, 1, 5] [2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 8, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_7 (consK a7_2 nilK)))))))))) [0, 4, 0, 0, 5, 6, 1, 0, 0, 0, 0] [7, 0, 3, 9, 0, 0, 0, 2, 2, 0, 0] [1, 4, 5, 6] [0, 2, 3, 7, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 8, 0, 2, 0, 6] [0, 1, 5] [2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_7 (consK a7_2 nilK))))))))) [0, 6, 0, 0, 0, 6, 1, 0, 0, 0, 0] [7, 0, 3, 9, 0, 0, 0, 2, 2, 0, 0] [1, 5, 6] [0, 2, 3, 7, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 4, 10, 0, 8, 0, 2, 0, 6] [0, 1, 5, 7] [2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 8, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_7 (consK a7_2 nilK)))))))))) [0, 10, 0, 0, 0, 6, 1, 0, 0, 0, 5] [7, 0, 3, 9, 0, 0, 0, 2, 2, 0, 0] [1, 5, 6, 10] [0, 2, 3, 7, 8, 9] (by decide +kernel)
    · have c11 : x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 10 := by omega
      rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish M _ (consK a5_6 (consK hx6 (consK a9_4 (consK a4_5 (consK a8_2 (consK a2_3 (consK hx3 (consK a0_1 (consK a1_2 nilK))))))))) [0, 0, 0, 0, 5, 6, 9, 0, 0, 4, 0] [1, 2, 3, 0, 0, 0, 0, 0, 2, 0, 0] [4, 5, 6, 9] [0, 1, 2, 3, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a1_8 nilK)))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 1, 0, 0, 0, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 8] (by decide +kernel)
      · exact finish M _ (consK a5_6 (consK hx6 (consK a9_4 (consK a4_5 (consK a8_2 (consK a2_3 (consK hx3 nilK))))))) [0, 0, 0, 0, 5, 6, 9, 0, 0, 4, 0] [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0] [4, 5, 6, 9] [2, 3, 8] (by decide +kernel)
      · have c12 : x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 7 ∨ x1 = 9 ∨ x1 = 10 := by omega
        rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 9, 0, 2, 4, 6] [0, 1, 5] [2, 3, 4, 6, 8, 9, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK hx3 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 10, 0, 9, 0, 2, 4, 6] [0, 1, 3, 5] [2, 4, 6, 8, 9, 10] (by decide +kernel)
        · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_7 (consK a7_2 nilK)))))))))) [0, 4, 0, 0, 5, 6, 1, 0, 0, 0, 0] [7, 0, 3, 9, 0, 0, 0, 2, 2, 0, 0] [1, 4, 5, 6] [0, 2, 3, 7, 8, 9] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 9, 0, 2, 4, 6] [0, 1, 5] [2, 3, 4, 6, 8, 9, 10] (by decide +kernel)
        · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_7 (consK a7_2 nilK))))))))) [0, 6, 0, 0, 0, 6, 1, 0, 0, 0, 0] [7, 0, 3, 9, 0, 0, 0, 2, 2, 0, 0] [1, 5, 6] [0, 2, 3, 7, 8, 9] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK))))))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 4, 10, 0, 9, 0, 2, 4, 6] [0, 1, 5, 7] [2, 3, 4, 6, 8, 9, 10] (by decide +kernel)
        · have c13 : x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 := by omega
          rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_6 (consK hx6 (consK a9_4 (consK a4_5 (consK hx8 (consK a0_1 (consK a1_8 nilK))))))) [0, 0, 0, 0, 5, 6, 9, 0, 0, 4, 0] [1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 9] [0, 1, 8] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a1_8 nilK)))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0] [0, 2, 3, 4, 5, 7] [1, 8] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 4, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
          · have c14 : x10 = 0 ∨ x10 = 1 ∨ x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 := by omega
            rcases c14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a0_7 (consK a7_2 nilK))))))))))) [0, 9, 0, 0, 0, 6, 1, 0, 0, 5, 0] [7, 0, 3, 4, 10, 0, 0, 2, 2, 0, 0] [1, 5, 6, 9] [0, 2, 3, 4, 7, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_6 (consK hx6 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a1_2 nilK))))))))) [0, 0, 0, 0, 0, 6, 9, 0, 0, 5, 0] [0, 2, 3, 4, 10, 0, 0, 0, 2, 0, 1] [5, 6, 9] [1, 2, 3, 4, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 2] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 3] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 4] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a7_2 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 2, 2, 0, 7] [0, 1, 5, 9] [2, 3, 4, 7, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 8] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
            · have c15 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
              rcases c15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a9_4 nilK)))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 4, 9] [0, 1, 2, 5, 6] [3, 4, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK))))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 9, 0, 0, 5, 0, 0, 0, 0, 4, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 4, 5, 9] [2, 8] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 9, 0, 0, 0, 0, 2, 0, 5, 0] [0, 8, 0, 4, 10, 0, 1, 0, 3, 0, 6] [0, 2, 5, 7, 9] [1, 3, 4, 6, 8, 10] (by decide +kernel)
              · have c16 : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 := by omega
                rcases c16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK hx4 (consK a0_7 (consK a7_2 nilK)))))))))) [0, 9, 0, 0, 0, 6, 1, 0, 0, 5, 0] [7, 0, 3, 4, 0, 0, 0, 2, 2, 0, 0] [1, 5, 6, 9] [0, 2, 3, 4, 7, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a1_8 nilK))))))))) [7, 0, 10, 0, 0, 0, 0, 2, 0, 0, 5] [0, 8, 0, 4, 1, 0, 0, 0, 3, 0, 0] [0, 2, 5, 7, 10] [1, 3, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 2, 0, 0, 0, 2, 0, 0] [0, 1, 5, 9] [2, 3, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 3, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 6, 0, 9, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 6, 8, 9] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK hx4 (consK a7_2 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 7, 0, 0, 2, 2, 0, 0] [0, 1, 5, 9] [2, 3, 4, 7, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 8, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a9_4 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 9, 0, 0, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK hx6 (consK a9_4 (consK a4_10 (consK a10_6 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 6, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_6 (consK hx6 (consK a9_4 (consK a4_5 (consK hx8 (consK a7_1 (consK a1_8 nilK))))))) [0, 0, 0, 0, 5, 6, 9, 0, 0, 4, 0] [0, 8, 0, 0, 0, 0, 0, 1, 7, 0, 0] [4, 5, 6, 9] [1, 7, 8] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK a9_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 9, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK a10_6 (consK hx6 (consK a9_4 (consK a4_10 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 10, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
        · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_7 (consK a7_2 nilK)))))))))) [0, 10, 0, 0, 0, 6, 1, 0, 0, 0, 5] [7, 0, 3, 9, 0, 0, 0, 2, 2, 0, 0] [1, 5, 6, 10] [0, 2, 3, 7, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 6, 0, 0, 1, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 6, 8] (by decide +kernel)
      · exact finish M _ (consK a5_6 (consK hx6 (consK a9_4 (consK a4_5 (consK a8_2 (consK a2_3 (consK hx3 (consK a7_1 (consK a1_2 nilK))))))))) [0, 0, 0, 0, 5, 6, 9, 0, 0, 4, 0] [0, 2, 3, 7, 0, 0, 0, 1, 2, 0, 0] [4, 5, 6, 9] [1, 2, 3, 7, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 nilK))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 8, 0, 0, 0, 0, 3, 0, 0] [0, 1, 2, 4, 5] [3, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 10, 0, 0, 1, 0, 3, 0, 6] [0, 2, 4, 5, 7] [1, 3, 6, 8, 10] (by decide +kernel)
    · exact finish M _ (consK a5_6 (consK hx6 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_1 (consK a1_2 nilK))))))))) [0, 0, 0, 0, 0, 6, 10, 0, 0, 0, 5] [1, 2, 3, 9, 0, 0, 0, 0, 2, 0, 0] [5, 6, 10] [0, 1, 2, 3, 8, 9] (by decide +kernel)
  · exact finish M _ (consK hx5 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK a0_1 (consK a1_2 nilK)))))))))) [0, 0, 0, 0, 0, 9, 0, 0, 0, 5, 0] [1, 2, 3, 4, 10, 0, 0, 0, 2, 0, 6] [5, 9] [0, 1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
  · exact finish M _ (consK hx5 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a0_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 5] [1, 2, 3, 9, 0, 0, 0, 0, 2, 0, 0] [5, 10] [0, 1, 2, 3, 8, 9] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem br1 (M : List (List ℕ)) (h : ∀ v : ℕ, v < 11 → (∀ w ∈ ([[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (hx9 : 1 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have a0_1 := (h 0 (by norm_num)).1 1 (by decide)
  have a0_7 := (h 0 (by norm_num)).1 7 (by decide)
  have a1_2 := (h 1 (by norm_num)).1 2 (by decide)
  have a1_8 := (h 1 (by norm_num)).1 8 (by decide)
  have a2_3 := (h 2 (by norm_num)).1 3 (by decide)
  have a2_4 := (h 2 (by norm_num)).1 4 (by decide)
  have a3_4 := (h 3 (by norm_num)).1 4 (by decide)
  have a3_9 := (h 3 (by norm_num)).1 9 (by decide)
  have a4_5 := (h 4 (by norm_num)).1 5 (by decide)
  have a4_10 := (h 4 (by norm_num)).1 10 (by decide)
  have a5_0 := (h 5 (by norm_num)).1 0 (by decide)
  have a5_6 := (h 5 (by norm_num)).1 6 (by decide)
  have a6_0 := (h 6 (by norm_num)).1 0 (by decide)
  have a6_1 := (h 6 (by norm_num)).1 1 (by decide)
  have a7_1 := (h 7 (by norm_num)).1 1 (by decide)
  have a7_2 := (h 7 (by norm_num)).1 2 (by decide)
  have a8_2 := (h 8 (by norm_num)).1 2 (by decide)
  have a8_3 := (h 8 (by norm_num)).1 3 (by decide)
  have a9_4 := (h 9 (by norm_num)).1 4 (by decide)
  have a9_5 := (h 9 (by norm_num)).1 5 (by decide)
  have a10_5 := (h 10 (by norm_num)).1 5 (by decide)
  have a10_6 := (h 10 (by norm_num)).1 6 (by decide)
  exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a1_8 nilK))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 9, 0, 0, 0, 0, 3, 1, 0] [0, 2, 4, 5, 7] [1, 3, 8, 9] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem br2 (M : List (List ℕ)) (h : ∀ v : ℕ, v < 11 → (∀ w ∈ ([[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (hx9 : 2 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have a0_1 := (h 0 (by norm_num)).1 1 (by decide)
  have a0_7 := (h 0 (by norm_num)).1 7 (by decide)
  have a1_2 := (h 1 (by norm_num)).1 2 (by decide)
  have a1_8 := (h 1 (by norm_num)).1 8 (by decide)
  have a2_3 := (h 2 (by norm_num)).1 3 (by decide)
  have a2_4 := (h 2 (by norm_num)).1 4 (by decide)
  have a3_4 := (h 3 (by norm_num)).1 4 (by decide)
  have a3_9 := (h 3 (by norm_num)).1 9 (by decide)
  have a4_5 := (h 4 (by norm_num)).1 5 (by decide)
  have a4_10 := (h 4 (by norm_num)).1 10 (by decide)
  have a5_0 := (h 5 (by norm_num)).1 0 (by decide)
  have a5_6 := (h 5 (by norm_num)).1 6 (by decide)
  have a6_0 := (h 6 (by norm_num)).1 0 (by decide)
  have a6_1 := (h 6 (by norm_num)).1 1 (by decide)
  have a7_1 := (h 7 (by norm_num)).1 1 (by decide)
  have a7_2 := (h 7 (by norm_num)).1 2 (by decide)
  have a8_2 := (h 8 (by norm_num)).1 2 (by decide)
  have a8_3 := (h 8 (by norm_num)).1 3 (by decide)
  have a9_4 := (h 9 (by norm_num)).1 4 (by decide)
  have a9_5 := (h 9 (by norm_num)).1 5 (by decide)
  have a10_5 := (h 10 (by norm_num)).1 5 (by decide)
  have a10_6 := (h 10 (by norm_num)).1 6 (by decide)
  obtain ⟨x0, hx0, hxa0, hxb0⟩ := extra _ 1 7 (h 0 (by norm_num)).2.2
  have hxr0 := (h 0 (by norm_num)).2.1 _ hx0
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 8 (h 1 (by norm_num)).2.2
  have hxr1 := (h 1 (by norm_num)).2.1 _ hx1
  obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (h 2 (by norm_num)).2.2
  have hxr2 := (h 2 (by norm_num)).2.1 _ hx2
  obtain ⟨x3, hx3, hxa3, hxb3⟩ := extra _ 4 9 (h 3 (by norm_num)).2.2
  have hxr3 := (h 3 (by norm_num)).2.1 _ hx3
  obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 5 10 (h 4 (by norm_num)).2.2
  have hxr4 := (h 4 (by norm_num)).2.1 _ hx4
  obtain ⟨x6, hx6, hxa6, hxb6⟩ := extra _ 0 1 (h 6 (by norm_num)).2.2
  have hxr6 := (h 6 (by norm_num)).2.1 _ hx6
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 1 2 (h 7 (by norm_num)).2.2
  have hxr7 := (h 7 (by norm_num)).2.1 _ hx7
  obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (h 8 (by norm_num)).2.2
  have hxr8 := (h 8 (by norm_num)).2.1 _ hx8
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 5 6 (h 10 (by norm_num)).2.2
  have hxr10 := (h 10 (by norm_num)).2.1 _ hx10
  have c17 : x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 ∨ x7 = 10 := by omega
  rcases c17 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK))))))))))) [7, 0, 0, 9, 0, 0, 0, 3, 0, 5, 0] [0, 2, 4, 0, 10, 0, 1, 0, 2, 0, 6] [0, 3, 5, 7, 9] [1, 2, 4, 6, 8, 10] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 4, 5, 7] [2, 3, 8, 9] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a6_0 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [7, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 5, 6, 7] [2, 3, 8, 9] (by decide +kernel)
  · have c18 : x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 ∨ x0 = 10 := by omega
    rcases c18 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have c19 : x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 7 ∨ x1 = 9 ∨ x1 = 10 := by omega
      rcases c19 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK))))))) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 5] [2, 3, 8, 9] (by decide +kernel)
      · have c20 : x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 10 := by omega
        rcases c20 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a0_7 (consK hx7 nilK))))))))) [0, 2, 4, 0, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 0, 0, 0, 0, 8, 3, 0, 0] [1, 2, 4, 5, 6] [0, 3, 7, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a1_8 nilK)))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 1, 0, 0, 0, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 8] (by decide +kernel)
        · have c21 : x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 := by omega
          rcases c21 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 2, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · have c22 : x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 := by omega
            rcases c22 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a0_7 (consK hx7 nilK))))))))) [0, 2, 3, 4, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0] [1, 2, 3, 4, 5, 6] [0, 7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a1_8 nilK)))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0] [0, 2, 3, 4, 5, 7] [1, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_9 (consK a9_5 (consK hx8 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 3, 9, 0, 0, 0, 2, 0, 5, 0] [0, 8, 0, 0, 10, 0, 1, 0, 4, 0, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 10] (by decide +kernel)
            · have c23 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
              rcases c23 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
              · have c24 : x10 = 0 ∨ x10 = 1 ∨ x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 := by omega
                rcases c24 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a0_7 (consK hx7 nilK)))))))))) [0, 2, 6, 0, 0, 6, 1, 0, 0, 0, 0] [7, 0, 0, 4, 10, 0, 0, 8, 3, 0, 0] [1, 2, 5, 6] [0, 3, 4, 7, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a1_8 nilK)))))))))) [7, 0, 6, 0, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 4, 10, 0, 0, 0, 3, 0, 1] [0, 2, 5, 6, 7] [1, 3, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 0, 2] [0, 1, 3, 5, 9] [2, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 3] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 4] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK hx7 nilK)))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 8, 3, 0, 7] [0, 1, 2, 5, 6] [3, 4, 7, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 8] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a9_4 nilK)))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 4, 9] [0, 1, 2, 5, 6] [3, 4, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 3, 0, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 3, 4, 5] [2, 8] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 9, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 9] [3, 4, 6, 8, 10] (by decide +kernel)
              · have c25 : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 := by omega
                rcases c25 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a0_7 (consK hx7 nilK)))))))))) [0, 2, 10, 0, 0, 6, 1, 0, 0, 0, 5] [7, 0, 0, 4, 0, 0, 0, 8, 3, 0, 0] [1, 2, 5, 6, 10] [0, 3, 4, 7, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a1_8 nilK))))))))) [7, 0, 10, 0, 0, 0, 0, 2, 0, 0, 5] [0, 8, 0, 4, 1, 0, 0, 0, 3, 0, 0] [0, 2, 5, 7, 10] [1, 3, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK hx4 nilK)))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 2, 0, 0, 0, 2, 0, 0] [0, 1, 3, 5, 9] [2, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 3, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx6 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 6, 0, 3, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 6, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx7 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 7, 0, 0, 8, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 7, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 8, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a9_4 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 9, 0, 0, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 8, 9] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 1, 0, 6, 0, 0] [0, 2, 3, 4, 5, 7] [1, 6, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK hx7 nilK)))))))) [1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 7, 0, 0] [0, 1, 2, 3, 4, 5] [7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK hx3 (consK hx8 (consK a9_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 10, 0, 1, 0, 9, 4, 6] [0, 2, 3, 5, 7] [1, 4, 6, 8, 9, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 1, 0, 10, 0, 6] [0, 2, 3, 4, 5, 7] [1, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 4, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_6 (consK hx6 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))) [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [5, 6] [2, 3, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a7_2 nilK))))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 7, 2, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 7, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 8, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_6 (consK hx6 (consK a9_4 (consK a4_5 (consK a8_2 (consK a2_3 (consK hx3 nilK))))))) [0, 0, 0, 0, 5, 6, 9, 0, 0, 4, 0] [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0] [4, 5, 6, 9] [2, 3, 8] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 10, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
        · have c26 : x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 := by omega
          rcases c26 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 2, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · have c27 : x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 := by omega
            rcases c27 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a0_7 (consK hx7 nilK))))))))) [0, 2, 3, 4, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0] [1, 2, 3, 4, 5, 6] [0, 7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a1_8 nilK)))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0] [0, 2, 3, 4, 5, 7] [1, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_9 (consK a9_5 (consK hx8 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 3, 9, 0, 0, 0, 2, 0, 5, 0] [0, 8, 0, 0, 10, 0, 1, 0, 4, 0, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 10] (by decide +kernel)
            · have c28 : x10 = 0 ∨ x10 = 1 ∨ x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 := by omega
              rcases c28 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 (consK a0_7 (consK a7_2 nilK))))))))))) [0, 3, 0, 9, 0, 6, 1, 0, 0, 5, 0] [7, 0, 4, 0, 10, 0, 0, 2, 2, 0, 0] [1, 3, 5, 6, 9] [0, 2, 4, 7, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_6 (consK hx6 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 (consK a1_2 nilK))))))))) [0, 0, 0, 9, 0, 6, 3, 0, 0, 5, 0] [0, 2, 4, 0, 10, 0, 0, 0, 2, 0, 1] [3, 5, 6, 9] [1, 2, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 0, 2] [0, 1, 3, 5, 9] [2, 4, 8, 10] (by decide +kernel)
              · have c29 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
                rcases c29 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 3] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 3, 0, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 3, 4, 5] [2, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 9, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 9] [3, 4, 6, 8, 10] (by decide +kernel)
                · have c30 : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 := by omega
                  rcases c30 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a0_7 (consK hx7 nilK)))))))))) [0, 2, 10, 0, 0, 6, 1, 0, 0, 0, 5] [7, 0, 0, 4, 0, 0, 0, 8, 3, 0, 0] [1, 2, 5, 6, 10] [0, 3, 4, 7, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a1_8 nilK))))))))) [7, 0, 10, 0, 0, 0, 0, 2, 0, 0, 5] [0, 8, 0, 4, 1, 0, 0, 0, 3, 0, 0] [0, 2, 5, 7, 10] [1, 3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK hx4 nilK)))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 2, 0, 0, 0, 2, 0, 0] [0, 1, 3, 5, 9] [2, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 3, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx6 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 6, 0, 3, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 6, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx7 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 7, 0, 0, 8, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 7, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 8, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a9_4 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 9, 0, 0, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 8, 9] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 0, 4] [0, 1, 3, 5, 9] [2, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 (consK a7_2 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 2, 2, 0, 7] [0, 1, 3, 5, 9] [2, 4, 7, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 0, 8] [0, 1, 3, 5, 9] [2, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK hx3 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 (consK a9_4 nilK))))))))) [1, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 4, 9] [0, 1, 3, 5] [2, 4, 8, 9, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 1, 0, 6, 0, 0] [0, 2, 3, 4, 5, 7] [1, 6, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK hx7 nilK)))))))) [1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 7, 0, 0] [0, 1, 2, 3, 4, 5] [7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK hx3 (consK hx8 (consK a9_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 3, 5, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 10, 0, 1, 0, 9, 4, 6] [0, 2, 3, 5, 7] [1, 4, 6, 8, 9, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 1, 0, 10, 0, 6] [0, 2, 3, 4, 5, 7] [1, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 4, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_6 (consK hx6 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))) [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [5, 6] [2, 3, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a7_2 nilK))))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 7, 2, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 7, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 8, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK hx3 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 10, 0, 9, 0, 2, 4, 6] [0, 1, 3, 5] [2, 4, 6, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 10, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 6, 0, 0, 1, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 6, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK hx7 nilK)))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 7, 0, 0, 0, 8, 3, 0, 0] [0, 1, 2, 4, 5] [3, 7, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 nilK))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 8, 0, 0, 0, 0, 3, 0, 0] [0, 1, 2, 4, 5] [3, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 10, 0, 0, 1, 0, 3, 0, 6] [0, 2, 4, 5, 7] [1, 3, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [1, 4, 0, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 4, 5] [2, 3, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK))))))) [1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 5] [2, 3, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a6_0 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 5, 6] [2, 3, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 5, 7] [2, 3, 8, 9] (by decide +kernel)
      · have c31 : x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 10 := by omega
        rcases c31 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a0_7 (consK hx7 nilK))))))))) [0, 2, 4, 0, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 0, 0, 0, 0, 8, 3, 0, 0] [1, 2, 4, 5, 6] [0, 3, 7, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a1_8 nilK)))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 1, 0, 0, 0, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_4 (consK a4_5 (consK a8_2 (consK a2_3 (consK hx3 nilK)))))))) [1, 9, 0, 0, 5, 0, 0, 0, 0, 4, 0] [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0] [0, 1, 4, 5, 9] [2, 3, 8] (by decide +kernel)
        · have c32 : x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 := by omega
          rcases c32 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 2, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 3, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 4, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_6 (consK hx6 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))) [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [5, 6] [2, 3, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a7_2 nilK))))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 7, 2, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 7, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 8, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · have c33 : x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 := by omega
            rcases c33 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a0_7 (consK hx7 nilK))))))))) [0, 2, 3, 4, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0] [1, 2, 3, 4, 5, 6] [0, 7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a1_8 nilK)))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0] [0, 2, 3, 4, 5, 7] [1, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 4, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
            · have c34 : x10 = 0 ∨ x10 = 1 ∨ x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 := by omega
              rcases c34 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a0_7 (consK a7_2 nilK))))))))))) [0, 9, 0, 0, 0, 6, 1, 0, 0, 5, 0] [7, 0, 3, 4, 10, 0, 0, 2, 2, 0, 0] [1, 5, 6, 9] [0, 2, 3, 4, 7, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_6 (consK hx6 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a1_2 nilK))))))))) [0, 0, 0, 0, 0, 6, 9, 0, 0, 5, 0] [0, 2, 3, 4, 10, 0, 0, 0, 2, 0, 1] [5, 6, 9] [1, 2, 3, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 2] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 3] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 4] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a7_2 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 2, 2, 0, 7] [0, 1, 5, 9] [2, 3, 4, 7, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 8] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
              · have c35 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
                rcases c35 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a9_4 nilK)))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 4, 9] [0, 1, 2, 5, 6] [3, 4, 8, 9, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK))))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 9, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 9, 0, 0, 5, 0, 0, 0, 0, 4, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 4, 5, 9] [2, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 9, 0, 0, 0, 0, 2, 0, 5, 0] [0, 8, 0, 4, 10, 0, 1, 0, 3, 0, 6] [0, 2, 5, 7, 9] [1, 3, 4, 6, 8, 10] (by decide +kernel)
                · have c36 : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 := by omega
                  rcases c36 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a0_7 (consK hx7 nilK)))))))))) [0, 2, 10, 0, 0, 6, 1, 0, 0, 0, 5] [7, 0, 0, 4, 0, 0, 0, 8, 3, 0, 0] [1, 2, 5, 6, 10] [0, 3, 4, 7, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a1_8 nilK))))))))) [7, 0, 10, 0, 0, 0, 0, 2, 0, 0, 5] [0, 8, 0, 4, 1, 0, 0, 0, 3, 0, 0] [0, 2, 5, 7, 10] [1, 3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 2, 0, 0, 0, 2, 0, 0] [0, 1, 5, 9] [2, 3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 3, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 6, 0, 9, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 6, 8, 9] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx7 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 7, 0, 0, 8, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 7, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 8, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a9_4 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 9, 0, 0, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 8, 9] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK hx6 (consK a9_4 (consK a4_10 (consK a10_6 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 6, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK hx7 nilK)))))))) [1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 7, 0, 0] [0, 1, 2, 3, 4, 5] [7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK a9_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 9, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK a10_6 (consK hx6 (consK a9_4 (consK a4_10 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 10, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 10, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 6, 0, 0, 1, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 6, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK hx7 nilK)))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 7, 0, 0, 0, 8, 3, 0, 0] [0, 1, 2, 4, 5] [3, 7, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 nilK))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 8, 0, 0, 0, 0, 3, 0, 0] [0, 1, 2, 4, 5] [3, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 10, 0, 0, 1, 0, 3, 0, 6] [0, 2, 4, 5, 7] [1, 3, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 5, 10] [2, 3, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK hx0 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [3, 0, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 2, 4, 0, 10, 0, 1, 0, 2, 0, 6] [0, 3, 5, 9] [1, 2, 4, 6, 8, 10] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK hx0 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK))))))) [4, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 4, 5] [2, 3, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK hx0 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK))))))))) [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK hx0 (consK a6_0 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK))))))) [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 5, 6] [2, 3, 8, 9] (by decide +kernel)
    · have c37 : x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 7 ∨ x1 = 9 ∨ x1 = 10 := by omega
      rcases c37 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK))))))) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 5] [2, 3, 8, 9] (by decide +kernel)
      · have c38 : x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 10 := by omega
        rcases c38 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a0_7 (consK hx7 nilK))))))))) [0, 2, 4, 0, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 0, 0, 0, 0, 8, 3, 0, 0] [1, 2, 4, 5, 6] [0, 3, 7, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a1_8 nilK)))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 1, 0, 0, 0, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 8] (by decide +kernel)
        · have c39 : x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 := by omega
          rcases c39 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 2, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · have c40 : x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 := by omega
            rcases c40 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a0_7 (consK hx7 nilK))))))))) [0, 2, 3, 4, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0] [1, 2, 3, 4, 5, 6] [0, 7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a1_8 nilK)))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0] [0, 2, 3, 4, 5, 7] [1, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_9 (consK a9_5 (consK hx8 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 3, 9, 0, 0, 0, 2, 0, 5, 0] [0, 8, 0, 0, 10, 0, 1, 0, 4, 0, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 10] (by decide +kernel)
            · have c41 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
              rcases c41 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
              · have c42 : x10 = 0 ∨ x10 = 1 ∨ x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 := by omega
                rcases c42 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a0_7 (consK hx7 nilK)))))))))) [0, 2, 6, 0, 0, 6, 1, 0, 0, 0, 0] [7, 0, 0, 4, 10, 0, 0, 8, 3, 0, 0] [1, 2, 5, 6] [0, 3, 4, 7, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a1_8 nilK)))))))))) [7, 0, 6, 0, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 4, 10, 0, 0, 0, 3, 0, 1] [0, 2, 5, 6, 7] [1, 3, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 0, 2] [0, 1, 3, 5, 9] [2, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 3] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 4] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK hx7 nilK)))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 8, 3, 0, 7] [0, 1, 2, 5, 6] [3, 4, 7, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 8] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a9_4 nilK)))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 4, 9] [0, 1, 2, 5, 6] [3, 4, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 3, 0, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 3, 4, 5] [2, 8] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 9, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 9] [3, 4, 6, 8, 10] (by decide +kernel)
              · have c43 : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 := by omega
                rcases c43 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a0_7 (consK hx7 nilK)))))))))) [0, 2, 10, 0, 0, 6, 1, 0, 0, 0, 5] [7, 0, 0, 4, 0, 0, 0, 8, 3, 0, 0] [1, 2, 5, 6, 10] [0, 3, 4, 7, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a1_8 nilK))))))))) [7, 0, 10, 0, 0, 0, 0, 2, 0, 0, 5] [0, 8, 0, 4, 1, 0, 0, 0, 3, 0, 0] [0, 2, 5, 7, 10] [1, 3, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK hx4 nilK)))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 2, 0, 0, 0, 2, 0, 0] [0, 1, 3, 5, 9] [2, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 3, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx6 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 6, 0, 3, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 6, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx7 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 7, 0, 0, 8, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 7, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 8, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a9_4 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 9, 0, 0, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 8, 9] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 1, 0, 6, 0, 0] [0, 2, 3, 4, 5, 7] [1, 6, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK hx7 nilK)))))))) [1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 7, 0, 0] [0, 1, 2, 3, 4, 5] [7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK hx3 (consK hx8 (consK a9_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 10, 0, 1, 0, 9, 4, 6] [0, 2, 3, 5, 7] [1, 4, 6, 8, 9, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 1, 0, 10, 0, 6] [0, 2, 3, 4, 5, 7] [1, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 4, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_6 (consK hx6 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))) [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [5, 6] [2, 3, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a7_2 nilK))))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 7, 2, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 7, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 8, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_6 (consK hx6 (consK a9_4 (consK a4_5 (consK a8_2 (consK a2_3 (consK hx3 nilK))))))) [0, 0, 0, 0, 5, 6, 9, 0, 0, 4, 0] [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0] [4, 5, 6, 9] [2, 3, 8] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 10, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
        · have c44 : x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 := by omega
          rcases c44 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 2, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · have c45 : x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 := by omega
            rcases c45 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a0_7 (consK hx7 nilK))))))))) [0, 2, 3, 4, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0] [1, 2, 3, 4, 5, 6] [0, 7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a1_8 nilK)))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0] [0, 2, 3, 4, 5, 7] [1, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_9 (consK a9_5 (consK hx8 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 3, 9, 0, 0, 0, 2, 0, 5, 0] [0, 8, 0, 0, 10, 0, 1, 0, 4, 0, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 10] (by decide +kernel)
            · have c46 : x10 = 0 ∨ x10 = 1 ∨ x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 := by omega
              rcases c46 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 (consK a0_7 (consK a7_2 nilK))))))))))) [0, 3, 0, 9, 0, 6, 1, 0, 0, 5, 0] [7, 0, 4, 0, 10, 0, 0, 2, 2, 0, 0] [1, 3, 5, 6, 9] [0, 2, 4, 7, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_6 (consK hx6 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 (consK a1_2 nilK))))))))) [0, 0, 0, 9, 0, 6, 3, 0, 0, 5, 0] [0, 2, 4, 0, 10, 0, 0, 0, 2, 0, 1] [3, 5, 6, 9] [1, 2, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 0, 2] [0, 1, 3, 5, 9] [2, 4, 8, 10] (by decide +kernel)
              · have c47 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
                rcases c47 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 0, 3] [0, 1, 2, 5, 6] [3, 4, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 3, 0, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 3, 4, 5] [2, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 9, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 9] [3, 4, 6, 8, 10] (by decide +kernel)
                · have c48 : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 := by omega
                  rcases c48 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a0_7 (consK hx7 nilK)))))))))) [0, 2, 10, 0, 0, 6, 1, 0, 0, 0, 5] [7, 0, 0, 4, 0, 0, 0, 8, 3, 0, 0] [1, 2, 5, 6, 10] [0, 3, 4, 7, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a1_8 nilK))))))))) [7, 0, 10, 0, 0, 0, 0, 2, 0, 0, 5] [0, 8, 0, 4, 1, 0, 0, 0, 3, 0, 0] [0, 2, 5, 7, 10] [1, 3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK hx4 nilK)))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 2, 0, 0, 0, 2, 0, 0] [0, 1, 3, 5, 9] [2, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 3, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx6 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 6, 0, 3, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 6, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx7 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 7, 0, 0, 8, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 7, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 8, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a9_4 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 9, 0, 0, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 8, 9] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 0, 4] [0, 1, 3, 5, 9] [2, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 (consK a7_2 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 2, 2, 0, 7] [0, 1, 3, 5, 9] [2, 4, 7, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 0, 8] [0, 1, 3, 5, 9] [2, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK hx3 (consK a8_2 (consK a2_4 (consK a4_10 (consK hx10 (consK a9_4 nilK))))))))) [1, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 10, 0, 0, 0, 2, 4, 9] [0, 1, 3, 5] [2, 4, 8, 9, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 1, 0, 6, 0, 0] [0, 2, 3, 4, 5, 7] [1, 6, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK hx7 nilK)))))))) [1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 7, 0, 0] [0, 1, 2, 3, 4, 5] [7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK hx3 (consK hx8 (consK a9_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 3, 5, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 10, 0, 1, 0, 9, 4, 6] [0, 2, 3, 5, 7] [1, 4, 6, 8, 9, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 1, 0, 10, 0, 6] [0, 2, 3, 4, 5, 7] [1, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 4, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_6 (consK hx6 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))) [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [5, 6] [2, 3, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a7_2 nilK))))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 7, 2, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 7, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 8, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK hx3 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 10, 0, 9, 0, 2, 4, 6] [0, 1, 3, 5] [2, 4, 6, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 10, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 6, 0, 0, 1, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 6, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK hx7 nilK)))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 7, 0, 0, 0, 8, 3, 0, 0] [0, 1, 2, 4, 5] [3, 7, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 nilK))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 8, 0, 0, 0, 0, 3, 0, 0] [0, 1, 2, 4, 5] [3, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 10, 0, 0, 1, 0, 3, 0, 6] [0, 2, 4, 5, 7] [1, 3, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [1, 4, 0, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 4, 5] [2, 3, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK))))))) [1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 5] [2, 3, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a6_0 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 5, 6] [2, 3, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 5, 7] [2, 3, 8, 9] (by decide +kernel)
      · have c49 : x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 10 := by omega
        rcases c49 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a0_7 (consK hx7 nilK))))))))) [0, 2, 4, 0, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 0, 0, 0, 0, 8, 3, 0, 0] [1, 2, 4, 5, 6] [0, 3, 7, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a1_8 nilK)))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 1, 0, 0, 0, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_4 (consK a4_5 (consK a8_2 (consK a2_3 (consK hx3 nilK)))))))) [1, 9, 0, 0, 5, 0, 0, 0, 0, 4, 0] [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0] [0, 1, 4, 5, 9] [2, 3, 8] (by decide +kernel)
        · have c50 : x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 := by omega
          rcases c50 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 2, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 3, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 4, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_6 (consK hx6 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))) [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [5, 6] [2, 3, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a7_2 nilK))))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 7, 2, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 7, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 8, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · have c51 : x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 := by omega
            rcases c51 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a0_7 (consK hx7 nilK))))))))) [0, 2, 3, 4, 5, 6, 1, 0, 0, 0, 0] [7, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0] [1, 2, 3, 4, 5, 6] [0, 7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK a1_8 nilK)))))))) [7, 0, 3, 4, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0] [0, 2, 3, 4, 5, 7] [1, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 4, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
            · have c52 : x10 = 0 ∨ x10 = 1 ∨ x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 := by omega
              rcases c52 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact finish M _ (consK a5_6 (consK a6_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a0_7 (consK a7_2 nilK))))))))))) [0, 9, 0, 0, 0, 6, 1, 0, 0, 5, 0] [7, 0, 3, 4, 10, 0, 0, 2, 2, 0, 0] [1, 5, 6, 9] [0, 2, 3, 4, 7, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_6 (consK hx6 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a1_2 nilK))))))))) [0, 0, 0, 0, 0, 6, 9, 0, 0, 5, 0] [0, 2, 3, 4, 10, 0, 0, 0, 2, 0, 1] [5, 6, 9] [1, 2, 3, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 2] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 3] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 4] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a7_2 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 2, 2, 0, 7] [0, 1, 5, 9] [2, 3, 4, 7, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK hx10 nilK))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 0, 0, 2, 0, 8] [0, 1, 5, 9] [2, 3, 4, 8, 10] (by decide +kernel)
              · have c53 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
                rcases c53 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a6_0 (consK a8_3 (consK a3_4 (consK a4_10 (consK hx10 (consK a9_4 nilK)))))))))) [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 0, 0, 3, 4, 9] [0, 1, 2, 5, 6] [3, 4, 8, 9, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK))))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 9, 10] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 9, 0, 0, 5, 0, 0, 0, 0, 4, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 4, 5, 9] [2, 8] (by decide +kernel)
                · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 9, 0, 0, 0, 0, 2, 0, 5, 0] [0, 8, 0, 4, 10, 0, 1, 0, 3, 0, 6] [0, 2, 5, 7, 9] [1, 3, 4, 6, 8, 10] (by decide +kernel)
                · have c54 : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 := by omega
                  rcases c54 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a0_7 (consK hx7 nilK)))))))))) [0, 2, 10, 0, 0, 6, 1, 0, 0, 0, 5] [7, 0, 0, 4, 0, 0, 0, 8, 3, 0, 0] [1, 2, 5, 6, 10] [0, 3, 4, 7, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a1_8 nilK))))))))) [7, 0, 10, 0, 0, 0, 0, 2, 0, 0, 5] [0, 8, 0, 4, 1, 0, 0, 0, 3, 0, 0] [0, 2, 5, 7, 10] [1, 3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 2, 0, 0, 0, 2, 0, 0] [0, 1, 5, 9] [2, 3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 3, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 6, 0, 9, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 6, 8, 9] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK hx7 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 7, 0, 0, 8, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 7, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 nilK)))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 8, 0, 0, 0, 3, 0, 0] [0, 1, 2, 5, 10] [3, 4, 8] (by decide +kernel)
                  · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a10_5 (consK a8_3 (consK a3_4 (consK hx4 (consK a9_4 nilK))))))))) [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 4, 9, 0, 0, 0, 3, 4, 0] [0, 1, 2, 5, 10] [3, 4, 8, 9] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK hx6 (consK a9_4 (consK a4_10 (consK a10_6 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 6, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK a3_4 (consK a4_5 (consK hx8 (consK hx7 nilK)))))))) [1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 7, 0, 0] [0, 1, 2, 3, 4, 5] [7, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK a9_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 9, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_3 (consK hx3 (consK hx8 (consK a10_6 (consK hx6 (consK a9_4 (consK a4_10 nilK)))))))))) [1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 10, 0, 9, 0, 10, 4, 6] [0, 1, 2, 3, 5] [4, 6, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 10, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 6, 0, 0, 1, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 6, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK hx7 nilK)))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 7, 0, 0, 0, 8, 3, 0, 0] [0, 1, 2, 4, 5] [3, 7, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 nilK))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 8, 0, 0, 0, 0, 3, 0, 0] [0, 1, 2, 4, 5] [3, 8] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 10, 0, 0, 1, 0, 3, 0, 6] [0, 2, 4, 5, 7] [1, 3, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 1, 5, 10] [2, 3, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK hx0 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [9, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 9] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK hx0 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK))))))) [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 5, 10] [2, 3, 8, 9] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK))))))))))) [7, 0, 0, 0, 0, 0, 0, 9, 0, 5, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7, 9] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 nilK)))))))) [7, 0, 0, 0, 0, 0, 0, 10, 0, 0, 5] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2, 0] [0, 5, 7, 10] [2, 3, 8, 9] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem br3 (M : List (List ℕ)) (h : ∀ v : ℕ, v < 11 → (∀ w ∈ ([[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (hx9 : 3 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have a0_1 := (h 0 (by norm_num)).1 1 (by decide)
  have a0_7 := (h 0 (by norm_num)).1 7 (by decide)
  have a1_2 := (h 1 (by norm_num)).1 2 (by decide)
  have a1_8 := (h 1 (by norm_num)).1 8 (by decide)
  have a2_3 := (h 2 (by norm_num)).1 3 (by decide)
  have a2_4 := (h 2 (by norm_num)).1 4 (by decide)
  have a3_4 := (h 3 (by norm_num)).1 4 (by decide)
  have a3_9 := (h 3 (by norm_num)).1 9 (by decide)
  have a4_5 := (h 4 (by norm_num)).1 5 (by decide)
  have a4_10 := (h 4 (by norm_num)).1 10 (by decide)
  have a5_0 := (h 5 (by norm_num)).1 0 (by decide)
  have a5_6 := (h 5 (by norm_num)).1 6 (by decide)
  have a6_0 := (h 6 (by norm_num)).1 0 (by decide)
  have a6_1 := (h 6 (by norm_num)).1 1 (by decide)
  have a7_1 := (h 7 (by norm_num)).1 1 (by decide)
  have a7_2 := (h 7 (by norm_num)).1 2 (by decide)
  have a8_2 := (h 8 (by norm_num)).1 2 (by decide)
  have a8_3 := (h 8 (by norm_num)).1 3 (by decide)
  have a9_4 := (h 9 (by norm_num)).1 4 (by decide)
  have a9_5 := (h 9 (by norm_num)).1 5 (by decide)
  have a10_5 := (h 10 (by norm_num)).1 5 (by decide)
  have a10_6 := (h 10 (by norm_num)).1 6 (by decide)
  exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 nilK)))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 0, 3, 3, 0] [0, 1, 2, 4, 5] [3, 8, 9] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem br4 (M : List (List ℕ)) (h : ∀ v : ℕ, v < 11 → (∀ w ∈ ([[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (hx9 : 6 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have a0_1 := (h 0 (by norm_num)).1 1 (by decide)
  have a0_7 := (h 0 (by norm_num)).1 7 (by decide)
  have a1_2 := (h 1 (by norm_num)).1 2 (by decide)
  have a1_8 := (h 1 (by norm_num)).1 8 (by decide)
  have a2_3 := (h 2 (by norm_num)).1 3 (by decide)
  have a2_4 := (h 2 (by norm_num)).1 4 (by decide)
  have a3_4 := (h 3 (by norm_num)).1 4 (by decide)
  have a3_9 := (h 3 (by norm_num)).1 9 (by decide)
  have a4_5 := (h 4 (by norm_num)).1 5 (by decide)
  have a4_10 := (h 4 (by norm_num)).1 10 (by decide)
  have a5_0 := (h 5 (by norm_num)).1 0 (by decide)
  have a5_6 := (h 5 (by norm_num)).1 6 (by decide)
  have a6_0 := (h 6 (by norm_num)).1 0 (by decide)
  have a6_1 := (h 6 (by norm_num)).1 1 (by decide)
  have a7_1 := (h 7 (by norm_num)).1 1 (by decide)
  have a7_2 := (h 7 (by norm_num)).1 2 (by decide)
  have a8_2 := (h 8 (by norm_num)).1 2 (by decide)
  have a8_3 := (h 8 (by norm_num)).1 3 (by decide)
  have a9_4 := (h 9 (by norm_num)).1 4 (by decide)
  have a9_5 := (h 9 (by norm_num)).1 5 (by decide)
  have a10_5 := (h 10 (by norm_num)).1 5 (by decide)
  have a10_6 := (h 10 (by norm_num)).1 6 (by decide)
  exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 9, 0, 0, 1, 0, 3, 6, 0] [0, 2, 4, 5, 7] [1, 3, 6, 8, 9] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem br5 (M : List (List ℕ)) (h : ∀ v : ℕ, v < 11 → (∀ w ∈ ([[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (hx9 : 7 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have a0_1 := (h 0 (by norm_num)).1 1 (by decide)
  have a0_7 := (h 0 (by norm_num)).1 7 (by decide)
  have a1_2 := (h 1 (by norm_num)).1 2 (by decide)
  have a1_8 := (h 1 (by norm_num)).1 8 (by decide)
  have a2_3 := (h 2 (by norm_num)).1 3 (by decide)
  have a2_4 := (h 2 (by norm_num)).1 4 (by decide)
  have a3_4 := (h 3 (by norm_num)).1 4 (by decide)
  have a3_9 := (h 3 (by norm_num)).1 9 (by decide)
  have a4_5 := (h 4 (by norm_num)).1 5 (by decide)
  have a4_10 := (h 4 (by norm_num)).1 10 (by decide)
  have a5_0 := (h 5 (by norm_num)).1 0 (by decide)
  have a5_6 := (h 5 (by norm_num)).1 6 (by decide)
  have a6_0 := (h 6 (by norm_num)).1 0 (by decide)
  have a6_1 := (h 6 (by norm_num)).1 1 (by decide)
  have a7_1 := (h 7 (by norm_num)).1 1 (by decide)
  have a7_2 := (h 7 (by norm_num)).1 2 (by decide)
  have a8_2 := (h 8 (by norm_num)).1 2 (by decide)
  have a8_3 := (h 8 (by norm_num)).1 3 (by decide)
  have a9_4 := (h 9 (by norm_num)).1 4 (by decide)
  have a9_5 := (h 9 (by norm_num)).1 5 (by decide)
  have a10_5 := (h 10 (by norm_num)).1 5 (by decide)
  have a10_6 := (h 10 (by norm_num)).1 6 (by decide)
  obtain ⟨x0, hx0, hxa0, hxb0⟩ := extra _ 1 7 (h 0 (by norm_num)).2.2
  have hxr0 := (h 0 (by norm_num)).2.1 _ hx0
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 8 (h 1 (by norm_num)).2.2
  have hxr1 := (h 1 (by norm_num)).2.1 _ hx1
  obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (h 2 (by norm_num)).2.2
  have hxr2 := (h 2 (by norm_num)).2.1 _ hx2
  obtain ⟨x3, hx3, hxa3, hxb3⟩ := extra _ 4 9 (h 3 (by norm_num)).2.2
  have hxr3 := (h 3 (by norm_num)).2.1 _ hx3
  obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 0 6 (h 5 (by norm_num)).2.2
  have hxr5 := (h 5 (by norm_num)).2.1 _ hx5
  obtain ⟨x6, hx6, hxa6, hxb6⟩ := extra _ 0 1 (h 6 (by norm_num)).2.2
  have hxr6 := (h 6 (by norm_num)).2.1 _ hx6
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 1 2 (h 7 (by norm_num)).2.2
  have hxr7 := (h 7 (by norm_num)).2.1 _ hx7
  have c55 : x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 ∨ x0 = 10 := by omega
  rcases c55 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finish M _ (consK a5_0 (consK hx0 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_8 nilK))))))))) [2, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 8, 0, 9, 0, 0, 0, 1, 3, 7, 0] [0, 2, 4, 5] [1, 3, 7, 8, 9] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK hx0 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [3, 0, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 2, 4, 0, 10, 0, 1, 0, 2, 0, 6] [0, 3, 5, 9] [1, 2, 4, 6, 8, 10] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK hx0 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK))))))))) [4, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [0, 4, 5] [1, 2, 3, 7, 8, 9] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK hx0 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK))))))))) [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK hx0 (consK a6_0 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK))))))))) [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [0, 5, 6] [1, 2, 3, 7, 8, 9] (by decide +kernel)
  · have c56 : x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 7 ∨ x1 = 9 ∨ x1 = 10 := by omega
    rcases c56 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_2 nilK)))))))) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 2, 7, 0] [0, 1, 5] [2, 3, 7, 8, 9] (by decide +kernel)
    · have c57 : x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 := by omega
      rcases c57 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish M _ (consK hx5 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK a0_7 (consK a7_2 nilK))))))))))) [0, 3, 0, 9, 0, 1, 0, 0, 0, 5, 0] [7, 0, 4, 0, 10, 0, 0, 2, 2, 0, 6] [1, 3, 5, 9] [0, 2, 4, 6, 7, 8, 10] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_8 nilK)))))))) [0, 0, 4, 0, 5, 2, 0, 0, 0, 0, 0] [0, 8, 0, 9, 0, 0, 0, 1, 3, 7, 0] [2, 4, 5] [1, 3, 7, 8, 9] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK a0_1 (consK a1_2 nilK)))))))))) [0, 0, 0, 9, 0, 3, 0, 0, 0, 5, 0] [1, 2, 4, 0, 10, 0, 0, 0, 2, 0, 6] [3, 5, 9] [0, 1, 2, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 5, 4, 0, 0, 0, 0, 0] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [4, 5] [1, 2, 3, 7, 8, 9] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a7_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK hx0 nilK))))))))))) [0, 3, 0, 9, 0, 7, 0, 1, 0, 5, 0] [8, 0, 4, 0, 10, 0, 0, 0, 2, 0, 6] [1, 3, 5, 7, 9] [0, 2, 4, 6, 8, 10] (by decide +kernel)
      · have c58 : x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 := by omega
        rcases c58 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 2, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
        · have c59 : x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 ∨ x7 = 10 := by omega
          rcases c59 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 nilK))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 3, 3, 7, 0] [0, 1, 2, 4, 5] [3, 7, 8, 9] (by decide +kernel)
          · have c60 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
            rcases c60 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK hx2 (consK a6_1 (consK a1_2 nilK)))))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 2, 6, 0, 0, 0, 1, 0, 2, 0, 0] [0, 4, 5, 7] [1, 2, 6, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 3, 0, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 3, 4, 5] [2, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 2, 9, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 0, 4, 10, 0, 3, 0, 3, 0, 6] [0, 1, 2, 5, 9] [3, 4, 6, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK hx2 (consK a10_6 (consK a6_1 (consK a1_2 nilK))))))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 2, 10, 0, 0, 0, 1, 0, 2, 0, 6] [0, 4, 5, 7] [1, 2, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 (consK hx6 nilK)))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 3, 6, 3, 7, 0] [0, 1, 2, 4, 5] [3, 6, 7, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 nilK))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 7, 0] [0, 1, 2, 4, 5] [3, 7, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 nilK))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 9, 3, 7, 0] [0, 1, 2, 4, 5] [3, 7, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 (consK a10_6 (consK hx6 nilK))))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 3, 10, 3, 7, 6] [0, 1, 2, 4, 5] [3, 6, 7, 8, 9, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 4, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK a5_6 (consK hx6 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [5, 6] [1, 2, 3, 7, 8, 9] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a7_2 nilK))))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 7, 2, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 7, 8, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 8, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
        · have c61 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
          rcases c61 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_4 (consK a4_5 (consK a8_2 (consK hx2 (consK hx6 (consK hx9 (consK a7_2 nilK)))))))))) [1, 3, 0, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 6, 0, 0, 0, 9, 2, 2, 7, 0] [0, 1, 3, 4, 5] [2, 6, 7, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK))))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 3, 0, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 3, 4, 5] [2, 8] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_4 (consK a4_5 (consK a8_2 (consK hx2 (consK hx9 (consK a7_2 nilK))))))))) [1, 3, 0, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 0, 0, 0, 2, 2, 7, 0] [0, 1, 3, 4, 5] [2, 7, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_4 (consK a4_5 (consK a8_2 (consK hx2 (consK a10_6 (consK hx6 (consK hx9 (consK a7_2 nilK))))))))))) [1, 3, 0, 4, 5, 0, 0, 0, 0, 0, 0] [0, 0, 10, 0, 0, 0, 9, 2, 2, 7, 6] [0, 1, 3, 4, 5] [2, 6, 7, 8, 9, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 3, 0, 9, 0, 0, 0, 0, 0, 5, 0] [0, 0, 4, 0, 10, 0, 10, 0, 2, 0, 6] [0, 1, 3, 5, 9] [2, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK a0_1 (consK a1_2 nilK)))))))))) [0, 0, 0, 0, 0, 9, 0, 0, 0, 5, 0] [1, 2, 3, 4, 10, 0, 0, 0, 2, 0, 6] [5, 9] [0, 1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 5] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [5, 10] [1, 2, 3, 7, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_2 nilK))))))))) [1, 4, 0, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 2, 7, 0] [0, 1, 4, 5] [2, 3, 7, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_2 nilK)))))))) [1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 2, 7, 0] [0, 1, 5] [2, 3, 7, 8, 9] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a6_0 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_2 nilK))))))))) [1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 2, 7, 0] [0, 1, 5, 6] [2, 3, 7, 8, 9] (by decide +kernel)
    · have c62 : x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 := by omega
      rcases c62 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish M _ (consK hx5 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK hx0 nilK)))))))))) [0, 7, 0, 0, 0, 1, 0, 1, 0, 0, 0] [8, 0, 3, 4, 10, 0, 0, 0, 2, 0, 6] [1, 5, 7] [0, 2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_8 nilK)))))))) [0, 0, 4, 0, 5, 2, 0, 0, 0, 0, 0] [0, 8, 0, 9, 0, 0, 0, 1, 3, 7, 0] [2, 4, 5] [1, 3, 7, 8, 9] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK a0_1 (consK a1_2 nilK)))))))))) [0, 0, 0, 9, 0, 3, 0, 0, 0, 5, 0] [1, 2, 4, 0, 10, 0, 0, 0, 2, 0, 6] [3, 5, 9] [0, 1, 2, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 5, 4, 0, 0, 0, 0, 0] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [4, 5] [1, 2, 3, 7, 8, 9] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a7_1 (consK hx1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK hx0 nilK)))))))))) [0, 7, 0, 0, 0, 7, 0, 1, 0, 0, 0] [8, 0, 3, 4, 10, 0, 0, 0, 2, 0, 6] [1, 5, 7] [0, 2, 3, 4, 6, 8, 10] (by decide +kernel)
      · have c63 : x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 := by omega
        rcases c63 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 4, 10, 0, 2, 0, 2, 0, 6] [0, 1, 5, 7] [2, 3, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 4, 10, 0, 3, 0, 2, 0, 6] [0, 1, 5, 7] [2, 3, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 4, 10, 0, 4, 0, 2, 0, 6] [0, 1, 5, 7] [2, 3, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK a5_6 (consK hx6 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [5, 6] [1, 2, 3, 7, 8, 9] (by decide +kernel)
        · have c64 : x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 ∨ x7 = 10 := by omega
          rcases c64 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 nilK))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 3, 3, 7, 0] [0, 1, 2, 4, 5] [3, 7, 8, 9] (by decide +kernel)
          · have c65 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
            rcases c65 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK hx7 nilK)))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 7, 4, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 7, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK hx7 nilK)))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 7, 4, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 7, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK hx7 nilK)))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 7, 4, 3, 0, 6] [0, 1, 2, 5] [3, 4, 6, 7, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK hx2 (consK a6_1 (consK a1_2 nilK)))))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 2, 6, 0, 0, 0, 1, 0, 2, 0, 0] [0, 4, 5, 7] [1, 2, 6, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 7, 0, 0, 0, 0, 2, 0, 0, 0] [0, 8, 0, 4, 10, 0, 1, 0, 3, 0, 6] [0, 2, 5, 7] [1, 3, 4, 6, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK hx2 nilK)))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 5, 7] [2, 8] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK hx7 nilK))))))))))) [1, 2, 9, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 0, 4, 10, 0, 7, 4, 3, 0, 6] [0, 1, 2, 5, 9] [3, 4, 6, 7, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK hx2 (consK a10_6 (consK a6_1 (consK a1_2 nilK))))))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 2, 10, 0, 0, 0, 1, 0, 2, 0, 6] [0, 4, 5, 7] [1, 2, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 (consK hx6 nilK)))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 7, 6, 3, 7, 0] [0, 1, 2, 4, 5] [3, 6, 7, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 nilK))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 7, 0] [0, 1, 2, 4, 5] [3, 7, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 nilK))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 9, 3, 7, 0] [0, 1, 2, 4, 5] [3, 7, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 (consK a10_6 (consK hx6 nilK))))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 7, 10, 3, 7, 6] [0, 1, 2, 4, 5] [3, 6, 7, 8, 9, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 4, 10, 0, 8, 0, 2, 0, 6] [0, 1, 5, 7] [2, 3, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK))))))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 4, 10, 0, 9, 0, 2, 4, 6] [0, 1, 5, 7] [2, 3, 4, 6, 8, 9, 10] (by decide +kernel)
        · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a7_1 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 3, 4, 10, 0, 10, 0, 2, 0, 6] [0, 1, 5, 7] [2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK a0_1 (consK a1_2 nilK)))))))))) [0, 0, 0, 0, 0, 9, 0, 0, 0, 5, 0] [1, 2, 3, 4, 10, 0, 0, 0, 2, 0, 6] [5, 9] [0, 1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
      · exact finish M _ (consK hx5 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 5] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [5, 10] [1, 2, 3, 7, 8, 9] (by decide +kernel)
    · have c66 : x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 10 := by omega
      rcases c66 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish M _ (consK a5_6 (consK a6_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK hx0 nilK)))))))) [0, 2, 4, 0, 5, 6, 1, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0] [1, 2, 4, 5, 6] [0, 3, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a1_8 nilK)))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 1, 0, 0, 0, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_4 (consK a4_5 (consK a8_2 (consK a2_3 (consK hx3 nilK)))))))) [1, 9, 0, 0, 5, 0, 0, 0, 0, 4, 0] [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0] [0, 1, 4, 5, 9] [2, 3, 8] (by decide +kernel)
      · have c67 : x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 := by omega
        rcases c67 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact finish M _ (consK hx5 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK a0_7 (consK a7_2 nilK))))))))))) [0, 9, 0, 0, 0, 1, 0, 0, 0, 5, 0] [7, 0, 3, 4, 10, 0, 0, 2, 2, 0, 6] [1, 5, 9] [0, 2, 3, 4, 6, 7, 8, 10] (by decide +kernel)
        · exact finish M _ (consK hx5 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_8 nilK)))))))) [0, 0, 4, 0, 5, 2, 0, 0, 0, 0, 0] [0, 8, 0, 9, 0, 0, 0, 1, 3, 7, 0] [2, 4, 5] [1, 3, 7, 8, 9] (by decide +kernel)
        · exact finish M _ (consK hx5 (consK a3_9 (consK a9_5 (consK a8_2 (consK a2_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK a0_1 (consK a1_2 nilK)))))))))) [0, 0, 0, 9, 0, 3, 0, 0, 0, 5, 0] [1, 2, 4, 0, 10, 0, 0, 0, 2, 0, 6] [3, 5, 9] [0, 1, 2, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK hx5 (consK a4_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 5, 4, 0, 0, 0, 0, 0] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [4, 5] [1, 2, 3, 7, 8, 9] (by decide +kernel)
        · exact finish M _ (consK hx5 (consK a7_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK hx0 nilK))))))))))) [0, 9, 0, 0, 0, 7, 0, 1, 0, 5, 0] [8, 0, 3, 4, 10, 0, 0, 0, 2, 0, 6] [1, 5, 7, 9] [0, 2, 3, 4, 6, 8, 10] (by decide +kernel)
        · have c68 : x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 := by omega
          rcases c68 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 2, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 3, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 4, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_6 (consK hx6 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [5, 6] [1, 2, 3, 7, 8, 9] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a7_2 nilK))))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 7, 2, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 7, 8, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 8, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
          · have c69 : x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 ∨ x7 = 10 := by omega
            rcases c69 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 nilK))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 3, 3, 7, 0] [0, 1, 2, 4, 5] [3, 7, 8, 9] (by decide +kernel)
            · have c70 : x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 := by omega
              rcases c70 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK)))))))))) [1, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5] [3, 4, 6, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK hx2 (consK a6_1 (consK a1_2 nilK)))))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 2, 6, 0, 0, 0, 1, 0, 2, 0, 0] [0, 4, 5, 7] [1, 2, 6, 8] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK hx2 (consK a7_1 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 (consK a9_4 nilK))))))))))) [1, 2, 7, 0, 0, 0, 0, 1, 0, 0, 0] [0, 0, 0, 4, 10, 0, 9, 0, 3, 4, 6] [0, 1, 2, 5, 7] [3, 4, 6, 8, 9, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_4 (consK a4_5 (consK a8_2 (consK hx2 nilK))))))) [1, 9, 0, 0, 5, 0, 0, 0, 0, 4, 0] [0, 0, 8, 0, 0, 0, 0, 0, 2, 0, 0] [0, 1, 4, 5, 9] [2, 8] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK hx2 (consK a9_5 (consK a8_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 9, 0, 0, 0, 0, 2, 0, 5, 0] [0, 8, 0, 4, 10, 0, 1, 0, 3, 0, 6] [0, 2, 5, 7, 9] [1, 3, 4, 6, 8, 10] (by decide +kernel)
              · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a4_5 (consK a8_2 (consK hx2 (consK a10_6 (consK a6_1 (consK a1_2 nilK))))))))) [7, 0, 0, 0, 5, 0, 0, 4, 0, 0, 0] [0, 2, 10, 0, 0, 0, 1, 0, 2, 0, 6] [0, 4, 5, 7] [1, 2, 6, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_7 (consK hx7 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [7, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 7] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 (consK hx6 nilK)))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 9, 6, 3, 7, 0] [0, 1, 2, 4, 5] [3, 6, 7, 8, 9] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 nilK))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 7, 0] [0, 1, 2, 4, 5] [3, 7, 8, 9] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 nilK))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 9, 3, 7, 0] [0, 1, 2, 4, 5] [3, 7, 8, 9] (by decide +kernel)
            · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK hx7 (consK a10_6 (consK hx6 nilK))))))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 9, 10, 3, 7, 6] [0, 1, 2, 4, 5] [3, 6, 7, 8, 9, 10] (by decide +kernel)
          · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK hx6 nilK)))))))))) [1, 9, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 0, 3, 4, 10, 0, 10, 0, 2, 0, 6] [0, 1, 5, 9] [2, 3, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK hx5 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_0 (consK a0_1 (consK a1_2 nilK)))))))))) [0, 0, 0, 0, 0, 9, 0, 0, 0, 5, 0] [1, 2, 3, 4, 10, 0, 0, 0, 2, 0, 6] [5, 9] [0, 1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
        · exact finish M _ (consK hx5 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK)))))))) [0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 5] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [5, 10] [1, 2, 3, 7, 8, 9] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a6_1 (consK a1_8 nilK))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 6, 0, 0, 1, 0, 3, 0, 0] [0, 2, 4, 5, 7] [1, 3, 6, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a9_4 (consK a4_5 (consK a8_2 (consK a2_3 (consK hx3 (consK a7_2 nilK))))))))) [1, 9, 0, 0, 5, 0, 0, 0, 0, 4, 0] [0, 0, 3, 7, 0, 0, 0, 2, 2, 0, 0] [0, 1, 4, 5, 9] [2, 3, 7, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 nilK))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 8, 0, 0, 0, 0, 3, 0, 0] [0, 1, 2, 4, 5] [3, 8] (by decide +kernel)
      · exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK hx3 (consK a10_6 (consK a6_1 (consK a1_8 nilK)))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 10, 0, 0, 1, 0, 3, 0, 6] [0, 2, 4, 5, 7] [1, 3, 6, 8, 10] (by decide +kernel)
    · exact finish M _ (consK a5_0 (consK a0_1 (consK hx1 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_2 nilK))))))))) [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 3, 9, 0, 0, 0, 2, 2, 7, 0] [0, 1, 5, 10] [2, 3, 7, 8, 9] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK hx0 (consK a9_5 (consK a8_2 (consK a2_3 (consK a3_4 (consK a4_10 (consK a10_6 (consK a6_1 (consK a1_2 nilK)))))))))) [9, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 2, 3, 4, 10, 0, 1, 0, 2, 0, 6] [0, 5, 9] [1, 2, 3, 4, 6, 8, 10] (by decide +kernel)
  · exact finish M _ (consK a5_0 (consK hx0 (consK a10_5 (consK a8_2 (consK a2_3 (consK a3_9 (consK hx9 (consK a7_1 (consK a1_2 nilK))))))))) [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 9, 0, 0, 0, 1, 2, 7, 0] [0, 5, 10] [1, 2, 3, 7, 8, 9] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem br6 (M : List (List ℕ)) (h : ∀ v : ℕ, v < 11 → (∀ w ∈ ([[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (hx9 : 8 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have a0_1 := (h 0 (by norm_num)).1 1 (by decide)
  have a0_7 := (h 0 (by norm_num)).1 7 (by decide)
  have a1_2 := (h 1 (by norm_num)).1 2 (by decide)
  have a1_8 := (h 1 (by norm_num)).1 8 (by decide)
  have a2_3 := (h 2 (by norm_num)).1 3 (by decide)
  have a2_4 := (h 2 (by norm_num)).1 4 (by decide)
  have a3_4 := (h 3 (by norm_num)).1 4 (by decide)
  have a3_9 := (h 3 (by norm_num)).1 9 (by decide)
  have a4_5 := (h 4 (by norm_num)).1 5 (by decide)
  have a4_10 := (h 4 (by norm_num)).1 10 (by decide)
  have a5_0 := (h 5 (by norm_num)).1 0 (by decide)
  have a5_6 := (h 5 (by norm_num)).1 6 (by decide)
  have a6_0 := (h 6 (by norm_num)).1 0 (by decide)
  have a6_1 := (h 6 (by norm_num)).1 1 (by decide)
  have a7_1 := (h 7 (by norm_num)).1 1 (by decide)
  have a7_2 := (h 7 (by norm_num)).1 2 (by decide)
  have a8_2 := (h 8 (by norm_num)).1 2 (by decide)
  have a8_3 := (h 8 (by norm_num)).1 3 (by decide)
  have a9_4 := (h 9 (by norm_num)).1 4 (by decide)
  have a9_5 := (h 9 (by norm_num)).1 5 (by decide)
  have a10_5 := (h 10 (by norm_num)).1 5 (by decide)
  have a10_6 := (h 10 (by norm_num)).1 6 (by decide)
  exact finish M _ (consK a5_0 (consK a0_1 (consK a1_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 nilK)))))))) [1, 2, 4, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 0, 3, 8, 0] [0, 1, 2, 4, 5] [3, 8, 9] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem br7 (M : List (List ℕ)) (h : ∀ v : ℕ, v < 11 → (∀ w ∈ ([[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (hx9 : 10 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have a0_1 := (h 0 (by norm_num)).1 1 (by decide)
  have a0_7 := (h 0 (by norm_num)).1 7 (by decide)
  have a1_2 := (h 1 (by norm_num)).1 2 (by decide)
  have a1_8 := (h 1 (by norm_num)).1 8 (by decide)
  have a2_3 := (h 2 (by norm_num)).1 3 (by decide)
  have a2_4 := (h 2 (by norm_num)).1 4 (by decide)
  have a3_4 := (h 3 (by norm_num)).1 4 (by decide)
  have a3_9 := (h 3 (by norm_num)).1 9 (by decide)
  have a4_5 := (h 4 (by norm_num)).1 5 (by decide)
  have a4_10 := (h 4 (by norm_num)).1 10 (by decide)
  have a5_0 := (h 5 (by norm_num)).1 0 (by decide)
  have a5_6 := (h 5 (by norm_num)).1 6 (by decide)
  have a6_0 := (h 6 (by norm_num)).1 0 (by decide)
  have a6_1 := (h 6 (by norm_num)).1 1 (by decide)
  have a7_1 := (h 7 (by norm_num)).1 1 (by decide)
  have a7_2 := (h 7 (by norm_num)).1 2 (by decide)
  have a8_2 := (h 8 (by norm_num)).1 2 (by decide)
  have a8_3 := (h 8 (by norm_num)).1 3 (by decide)
  have a9_4 := (h 9 (by norm_num)).1 4 (by decide)
  have a9_5 := (h 9 (by norm_num)).1 5 (by decide)
  have a10_5 := (h 10 (by norm_num)).1 5 (by decide)
  have a10_6 := (h 10 (by norm_num)).1 6 (by decide)
  exact finish M _ (consK a5_0 (consK a0_7 (consK a7_2 (consK a2_4 (consK a4_5 (consK a8_3 (consK a3_9 (consK hx9 (consK a10_6 (consK a6_1 (consK a1_8 nilK))))))))))) [7, 0, 4, 0, 5, 0, 0, 2, 0, 0, 0] [0, 8, 0, 9, 0, 0, 1, 0, 3, 10, 6] [0, 2, 4, 5, 7] [1, 3, 6, 8, 9, 10] (by decide +kernel)

end PEqualNP.Outside.L_lib_28738_aux

open PEqualNP.Outside.L_lib_28738_aux in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_lib_28738 : let N : List (List ℕ) := [[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ h
  obtain ⟨x9, hx9, hxa9, hxb9⟩ := extra _ 4 5 (h 9 (by norm_num)).2.2
  have hxr9 := (h 9 (by norm_num)).2.1 _ hx9
  have c0 : x9 = 0 ∨ x9 = 1 ∨ x9 = 2 ∨ x9 = 3 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 ∨ x9 = 10 := by omega
  rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact br0 M h hx9
  · exact br1 M h hx9
  · exact br2 M h hx9
  · exact br3 M h hx9
  · exact br4 M h hx9
  · exact br5 M h hx9
  · exact br6 M h hx9
  · exact br7 M h hx9
